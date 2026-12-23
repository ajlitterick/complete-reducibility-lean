import CompleteReducibility.GCR
import AlgGroups.Foundations.ReductiveGroup

/-!
# Relative complete reducibility (Definition 2.1 of Attenborough–Bate–Gruchot–Litterick–Röhrle)

Source: C. Attenborough, M. Bate, M. Gruchot, A. Litterick, G. Röhrle, *On relative complete
reducibility*, Q. J. Math. 71 (2020), 321–334, Definition 2.1:

> Let `H` and `K` be subgroups of `G` with `K` reductive. We say that `H` is *relatively
> `G`-completely reducible with respect to `K`* if, for every `λ ∈ Y(K)` such that `H` is
> contained in `P_λ`, there exists `μ ∈ Y(K)` such that `P_λ = P_μ` and `H` is contained in `L_μ`.
> [...] We say that `H` is *relatively `G`-irreducible with respect to `K`* if `H` is not
> contained in any subgroup `P_λ` with `λ ∈ Y(K)`.

Here `G` is a (possibly non-connected) reductive group over an algebraically closed field `k`,
and `P_λ`, `L_λ` are always the R-parabolic and R-Levi subgroups *of `G`*.

## Formalisation

* `G = Spec A` for a commutative Hopf algebra `A` over `R`; `K` is a
  `ClosedSubgroupScheme` of `G`; `Y(K)` is `Cocharacter R K.carrier`, mapped into `Y(G)` by
  `ClosedSubgroupScheme.cocharacter`; `H` is any subgroup of `G(R)`.
* `IsRelativelyGCompletelyReducible R A K H` is the displayed condition, word for word.
* `RelativeCRSetting` bundles the paper's standing hypotheses (`k` algebraically closed, `G` and
  `K` reductive), so that theorems of the paper can be stated as
  `theorem foo [RelativeCRSetting k A K] ...`.
* `IsRelativelyGIrreducible`: see the warning below.

## Results (all remarks made in the paper around Definition 2.1 that need no structure theory)

* `isRelativelyGCompletelyReducible_top_iff`: for `K = G` this is Serre's `G`-complete
  reducibility (the paper: "In the case when `K = G`, Definition 2.1 coincides with the usual
  definitions").
* `isRelativelyGCompletelyReducible_of_unipotent_conj`: the "if" direction of Lemma 2.6(ii):
  if for every `λ ∈ Y(K)` with `H ≤ P_λ` there is `u ∈ U_λ ∩ K` with `H ≤ L_{u·λ}`, then `H` is
  relatively `G`-cr with respect to `K`. (The converse needs conjugacy of R-Levi subgroups; see below.)
* `isRelativelyGCompletelyReducible_conj_iff`: invariance under conjugation by points of `K`.
* `LeviConjugacyImpliesUnipotentConjCondition`: the full statement of Lemma 2.6(ii) as a `Prop`, proved as
  `leviConjugacyImpliesUnipotentConjCondition_of_isReductive` in `CompleteReducibility.LeviConjugacyCR`.
* `LeviConjugacy`, `isRelativelyGCompletelyReducible_iff_unipotentConjCondition`: Lemma 2.6(ii)
  is proved assuming conjugacy of R-Levi subgroups (BMR Corollary 6.7 and BMRT Lemma 3.3(i)),
  which is a hypothesis in this file. It is proved for `G` reductive over an algebraically closed
  field in `AlgGroups.Structure.LeviConjugacy` (`leviConjugacy_of_isReductive`).
* In `CompleteReducibility.MathlibBridge`:
  `GL.isRelativelyGCompletelyReducible_top_iff_isSemisimpleRepresentation`: for `K = G = GL_n`
  the notion is semisimplicity of `K^n` as an `H`-representation, in Mathlib's sense.

## Warning: relative irreducibility

Read literally, the last sentence of Definition 2.1 is never satisfied: the trivial cocharacter
`λ = 0` lies in `Y(K)` and `P_0 = G` contains every `H`
(`not_forall_notLE_dynamicParabolic_cocharacter`). `IsRelativelyGIrreducible` therefore
formalises the intended condition: `H ≤ P_λ` with `λ ∈ Y(K)` forces `P_λ = G`. This reading was
confirmed by A. Litterick, one of the paper's authors, on 2026-12-13.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonoidalCategory MonObj Pointwise

universe u

namespace AlgebraicGeometry

namespace GroupScheme


/-! ### Definition 2.1 -/

section Definition

variable (R : Type u) [CommRing R] (A : Type u) [CommRing A] [HopfAlgebra R A]

/-- **Relative complete reducibility** (Attenborough–Bate–Gruchot–Litterick–Röhrle,
Definition 2.1). For a closed subgroup scheme `K` of `G = Spec A` and a subgroup `H ≤ G(R)`:
`H` is *relatively `G`-completely reducible with respect to `K`* if for every `λ ∈ Y(K)` such
that `H ≤ P_λ`, there exists `μ ∈ Y(K)` such that `P_λ = P_μ` and `H ≤ L_μ`. The R-parabolic
and R-Levi subgroups are those of `G`.

The paper assumes in addition that `R = k` is an algebraically closed field and that `G` and `K`
are reductive; see `RelativeCRSetting`. -/
def IsRelativelyGCompletelyReducible
    (K : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧R)))
    (H : Subgroup (Points ((Spec ↧A).asOver (Spec ↧R)) (baseSpec R))) : Prop :=
  ∀ c : Cocharacter R K.carrier, H ≤ dynamicParabolic R A (K.cocharacter R c) →
    ∃ ν : Cocharacter R K.carrier,
      dynamicParabolic R A (K.cocharacter R c) = dynamicParabolic R A (K.cocharacter R ν) ∧
      H ≤ dynamicLevi R A (K.cocharacter R ν)

/-- **Relative irreducibility** (the intended meaning of the last sentence of Definition 2.1,
confirmed by an author):
`H` is contained in no *proper* subgroup `P_λ` with `λ ∈ Y(K)`. See the module docstring for why
the literal wording cannot be used. -/
def IsRelativelyGIrreducible
    (K : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧R)))
    (H : Subgroup (Points ((Spec ↧A).asOver (Spec ↧R)) (baseSpec R))) : Prop :=
  ∀ c : Cocharacter R K.carrier, H ≤ dynamicParabolic R A (K.cocharacter R c) →
    dynamicParabolic R A (K.cocharacter R c) = ⊤

/-- The standing hypotheses of the paper (Sections 1–4): `k` is algebraically closed, and
`K ≤ G` are reductive groups (not necessarily connected). -/
class RelativeCRSetting (k : Type u) [Field k] (A : Type u) [CommRing A] [HopfAlgebra k A]
    (K : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k))) : Prop where
  /-- The ground field is algebraically closed. -/
  isAlgClosed : IsAlgClosed k
  /-- `G` is reductive. -/
  reductive : IsReductive k ((Spec ↧A).asOver (Spec ↧k))
  /-- `K` is reductive. -/
  reductive_subgroup : K.IsReductive k

variable {R A}
variable {K : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧R))}
  {H : Subgroup (Points ((Spec ↧A).asOver (Spec ↧R)) (baseSpec R))}

/-- The literal wording of relative irreducibility in Definition 2.1 ("`H` is not contained in
any subgroup `P_λ` with `λ ∈ Y(K)`") is never satisfied, because `λ = 0` gives `P_λ = G`. -/
theorem not_forall_notLE_dynamicParabolic_cocharacter :
    ¬ ∀ c : Cocharacter R K.carrier, ¬ H ≤ dynamicParabolic R A (K.cocharacter R c) := by
  intro h
  refine h (trivialCocharacter R K.carrier) ?_
  rw [K.cocharacter_trivial, dynamicParabolic_trivial]
  exact le_top

/-- A relatively `G`-irreducible subgroup is relatively `G`-completely reducible. -/
theorem IsRelativelyGIrreducible.isRelativelyGCompletelyReducible
    (h : IsRelativelyGIrreducible R A K H) : IsRelativelyGCompletelyReducible R A K H := by
  intro c hc
  refine ⟨trivialCocharacter R K.carrier, ?_, ?_⟩
  · rw [h c hc, K.cocharacter_trivial, dynamicParabolic_trivial]
  · rw [K.cocharacter_trivial, dynamicLevi_trivial]
    exact le_top

/-- Relative complete reducibility passes to subgroups of `H` only through the hypothesis; what
is formal is antitonicity in the parabolics: if `H' ≤ H` lie in the same subgroups `P_λ`,
`λ ∈ Y(K)`, and `H` is relatively `G`-cr with respect to `K`, then so is `H'`. -/
theorem IsRelativelyGCompletelyReducible.of_le
    {H' : Subgroup (Points ((Spec ↧A).asOver (Spec ↧R)) (baseSpec R))}
    (h : IsRelativelyGCompletelyReducible R A K H) (hle : H' ≤ H)
    (hP : ∀ c : Cocharacter R K.carrier, H' ≤ dynamicParabolic R A (K.cocharacter R c) →
      H ≤ dynamicParabolic R A (K.cocharacter R c)) :
    IsRelativelyGCompletelyReducible R A K H' := by
  intro c hc
  obtain ⟨ν, hPν, hL⟩ := h c (hP c hc)
  exact ⟨ν, hPν, hle.trans hL⟩

/-! ### The case `K = G` -/

private lemma dynamicParabolic_top_cocharacter (c : Cocharacter R ((Spec ↧A).asOver (Spec ↧R))) :
    dynamicParabolic R A ((ClosedSubgroupScheme.top _).cocharacter R c) =
      dynamicParabolic R A c :=
  congrArg (dynamicParabolic R A) (Cocharacter.ext R (Category.comp_id c.hom))

private lemma dynamicLevi_top_cocharacter (c : Cocharacter R ((Spec ↧A).asOver (Spec ↧R))) :
    dynamicLevi R A ((ClosedSubgroupScheme.top _).cocharacter R c) = dynamicLevi R A c :=
  congrArg (dynamicLevi R A) (Cocharacter.ext R (Category.comp_id c.hom))

/-- **`K = G`**: relative `G`-complete reducibility with respect to `G` is Serre's `G`-complete
reducibility. -/
theorem isRelativelyGCompletelyReducible_top_iff :
    IsRelativelyGCompletelyReducible R A (ClosedSubgroupScheme.top _) H ↔
      IsGCompletelyReducible R A H := by
  constructor
  · intro h c hc
    obtain ⟨ν, hP, hL⟩ := h c (hc.trans (dynamicParabolic_top_cocharacter c).ge)
    exact ⟨dynamicLevi R A ν,
      ⟨ν, (dynamicParabolic_top_cocharacter c).symm.trans
        (hP.trans (dynamicParabolic_top_cocharacter ν)), rfl⟩,
      hL.trans (dynamicLevi_top_cocharacter ν).le⟩
  · intro h c hc
    obtain ⟨L, ⟨ν, hP, rfl⟩, hL⟩ := h c (hc.trans (dynamicParabolic_top_cocharacter c).le)
    exact ⟨ν, (dynamicParabolic_top_cocharacter c).trans
        (hP.trans (dynamicParabolic_top_cocharacter ν).symm),
      hL.trans (dynamicLevi_top_cocharacter ν).ge⟩

/-- **`K = G`**: relative `G`-irreducibility with respect to `G` is `G`-irreducibility. -/
theorem isRelativelyGIrreducible_top_iff :
    IsRelativelyGIrreducible R A (ClosedSubgroupScheme.top _) H ↔ IsGIrreducible R A H := by
  constructor
  · intro h c hc
    exact (dynamicParabolic_top_cocharacter c).symm.trans
      (h c (hc.trans (dynamicParabolic_top_cocharacter c).ge))
  · intro h c hc
    exact (dynamicParabolic_top_cocharacter c).trans
      (h c (hc.trans (dynamicParabolic_top_cocharacter c).le))

/-! ### Lemma 2.6(ii), the formal direction -/

/-- Conjugating `λ ∈ Y(K)` by a point `x ∈ K(R)` and then mapping to `Y(G)` is conjugating the
image of `λ` by the image of `x`, in the form used by `dynamicParabolic` and `dynamicLevi`. -/
lemma cocharacter_conj_point (K : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧R)))
    (x : Points K.carrier (baseSpec R)) (c : Cocharacter R K.carrier) :
    K.cocharacter R (Cocharacter.conj R ((baseSpecIsoUnit R).inv ≫ x) c) =
      Cocharacter.conj R ((baseSpecIsoUnit R).inv ≫ (x ≫ K.incl)) (K.cocharacter R c) := by
  rw [K.cocharacter_conj, Category.assoc]

/-- **Lemma 2.6(ii), "if" direction.** If for every `λ ∈ Y(K)` with `H ≤ P_λ` there is a point
`u` of `K` lying in `U_λ = R_u(P_λ)` with `H ≤ L_{u·λ}`, then `H` is relatively `G`-completely
reducible with respect to `K`. The hypothesis is the predicate
`UnipotentConjCondition` evaluated at the cocharacters and points of `K`. -/
theorem isRelativelyGCompletelyReducible_of_unipotent_conj
    (h : UnipotentConjCondition R A (Set.range (K.cocharacter R))
      (K.pointsSubgroup (baseSpec R)) H) :
    IsRelativelyGCompletelyReducible R A K H := by
  intro c hc
  obtain ⟨u, ⟨huU, ⟨x, rfl⟩⟩, hH⟩ := h _ ⟨c, rfl⟩ hc
  have hx : (K.pointsHom (baseSpec R)) x = x ≫ K.incl := rfl
  rw [hx] at huU hH
  refine ⟨Cocharacter.conj R ((baseSpecIsoUnit R).inv ≫ x) c, ?_, ?_⟩
  · rw [cocharacter_conj_point]
    exact (dynamicParabolic_conj_of_mem R A _
      (dynamicUnipotent_le_dynamicParabolic R A _ huU)).symm
  · rw [cocharacter_conj_point]
    exact hH

/-- **Lemma 2.6(ii), full statement** (Attenborough–Bate–Gruchot–Litterick–Röhrle; proved as `leviConjugacyImpliesUnipotentConjCondition_of_isReductive` in
`CompleteReducibility.LeviConjugacyCR`): under the standing
hypotheses, `H` is relatively `G`-completely reducible with respect to `K` if and only if for
every `λ ∈ Y(K)` with `H ≤ P_λ` there is `u ∈ R_u(P_λ(K))` with `H ≤ L_{u·λ}`.

`R_u(P_λ(K))` is rendered as `U_λ ∩ K(k)`, the points of `K` in the dynamic unipotent subgroup of
`G`. For reductive `K` the two are equal (`dynamicUnipotent_inf_pointsSubgroup_eq_unipotentRadicalOfPoints`
in `AlgGroups.Structure.UnipotentRadicalRelative`), and the statement with `R_u(P_λ(K))` is
`isRelativelyGCompletelyReducible_iff_exists_mem_unipotentRadical` in `CompleteReducibility.UnipotentRadicalCR`. The "if" direction is `isRelativelyGCompletelyReducible_of_unipotent_conj` and needs no
hypotheses. -/
def LeviConjugacyImpliesUnipotentConjCondition (k : Type u) [Field k] (A : Type u) [CommRing A] [HopfAlgebra k A]
    (K : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k))) : Prop :=
  RelativeCRSetting k A K →
    ∀ H : Subgroup (Points ((Spec ↧A).asOver (Spec ↧k)) (baseSpec k)),
      IsRelativelyGCompletelyReducible k A K H ↔
        UnipotentConjCondition k A (Set.range (K.cocharacter k))
          (K.pointsSubgroup (baseSpec k)) H

/-- **Lemma 2.6(ii), "only if" direction, assuming conjugacy of R-Levi subgroups.** -/
theorem IsRelativelyGCompletelyReducible.unipotentConjCondition (hK : LeviConjugacy R A K)
    (h : IsRelativelyGCompletelyReducible R A K H) :
    UnipotentConjCondition R A (Set.range (K.cocharacter R))
      (K.pointsSubgroup (baseSpec R)) H := by
  rintro _ ⟨c, rfl⟩ hc
  obtain ⟨ν, hP, hL⟩ := h c hc
  obtain ⟨x, hxU, hxL⟩ := hK c ν hP
  exact ⟨x ≫ K.incl, ⟨hxU, ⟨x, rfl⟩⟩, hxL ▸ hL⟩

/-- **Lemma 2.6(ii)** of Attenborough–Bate–Gruchot–Litterick–Röhrle, assuming conjugacy of
R-Levi subgroups (`LeviConjugacy`): `H` is relatively `G`-completely reducible with respect to
`K` if and only if for every `λ ∈ Y(K)` with `H ≤ P_λ` there is `u ∈ U_λ ∩ K` with
`H ≤ L_{u·λ}`. -/
theorem isRelativelyGCompletelyReducible_iff_unipotentConjCondition (hK : LeviConjugacy R A K) :
    IsRelativelyGCompletelyReducible R A K H ↔
      UnipotentConjCondition R A (Set.range (K.cocharacter R))
        (K.pointsSubgroup (baseSpec R)) H :=
  ⟨fun h => h.unipotentConjCondition hK, isRelativelyGCompletelyReducible_of_unipotent_conj⟩

/-- `LeviConjugacyImpliesUnipotentConjCondition` follows from `LeviConjugacy`. -/
theorem leviConjugacyImpliesUnipotentConjCondition_of_leviConjugacy {k : Type u} [Field k] {A : Type u} [CommRing A]
    [HopfAlgebra k A] {K : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k))}
    (hK : LeviConjugacy k A K) : LeviConjugacyImpliesUnipotentConjCondition k A K :=
  fun _ _ => isRelativelyGCompletelyReducible_iff_unipotentConjCondition hK

/-! ### Conjugation by points of `K` -/

private lemma isRelativelyGCompletelyReducible_conj_aux
    (K : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧R)))
    (x : Points K.carrier (baseSpec R))
    (H : Subgroup (Points ((Spec ↧A).asOver (Spec ↧R)) (baseSpec R)))
    (h : IsRelativelyGCompletelyReducible R A K H) :
    IsRelativelyGCompletelyReducible R A K (conjSubgroup (x ≫ K.incl) H) := by
  intro c hc
  have hinv : x⁻¹ ≫ K.incl = (x ≫ K.incl)⁻¹ := map_inv (K.pointsHom (baseSpec R)) x
  -- `c' = x⁻¹ · c ∈ Y(K)`, with `P_{c'} = g⁻¹ P_c g` for `g` the image of `x`.
  have hP' : dynamicParabolic R A
      (K.cocharacter R (Cocharacter.conj R ((baseSpecIsoUnit R).inv ≫ x⁻¹) c)) =
      conjSubgroup (x ≫ K.incl)⁻¹ (dynamicParabolic R A (K.cocharacter R c)) := by
    rw [cocharacter_conj_point, hinv, conjSubgroup_dynamicParabolic]
  have hH : H ≤ dynamicParabolic R A
      (K.cocharacter R (Cocharacter.conj R ((baseSpecIsoUnit R).inv ≫ x⁻¹) c)) := by
    rw [hP', ← conjSubgroup_inv_conjSubgroup (x ≫ K.incl) H]
    exact conjSubgroup_mono _ hc
  obtain ⟨ν, hPν, hLν⟩ := h _ hH
  refine ⟨Cocharacter.conj R ((baseSpecIsoUnit R).inv ≫ x) ν, ?_, ?_⟩
  · rw [cocharacter_conj_point, ← conjSubgroup_dynamicParabolic, ← hPν, hP',
      conjSubgroup_conjSubgroup_inv]
  · rw [cocharacter_conj_point, ← conjSubgroup_dynamicLevi]
    exact conjSubgroup_mono _ hLν

/-- Relative complete reducibility with respect to `K` is invariant under conjugation by points
of `K`. The conjugate is Mathlib's pointwise action `MulAut.conj g • H`. -/
theorem isRelativelyGCompletelyReducible_conj_iff
    (K : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧R)))
    (x : Points K.carrier (baseSpec R))
    (H : Subgroup (Points ((Spec ↧A).asOver (Spec ↧R)) (baseSpec R))) :
    IsRelativelyGCompletelyReducible R A K (MulAut.conj (x ≫ K.incl) • H) ↔
      IsRelativelyGCompletelyReducible R A K H := by
  rw [← conjSubgroup_eq_smul]
  constructor
  · intro h
    have h' := isRelativelyGCompletelyReducible_conj_aux K x⁻¹ _ h
    have hinv : x⁻¹ ≫ K.incl = (x ≫ K.incl)⁻¹ := map_inv (K.pointsHom (baseSpec R)) x
    rwa [hinv, conjSubgroup_inv_conjSubgroup] at h'
  · exact isRelativelyGCompletelyReducible_conj_aux K x H

end Definition

end GroupScheme

end AlgebraicGeometry
