import AlgGroups.Structure.LeviConjugacy
import AlgGroups.Structure.Dynamic.ParabolicLeviStatements

/-!
# Lemma 6.2 of Bate–Martin–Röhrle, parts (i) and (iii), and half of (ii)

Let `G = Spec A` be an affine algebraic group over an algebraically closed field `k`, not
necessarily connected, and write `P_c`, `L_c`, `U_c` for the dynamic subgroups of a cocharacter
`c` (`dynamicParabolic`, `dynamicLevi`, `dynamicUnipotent`).  This file proves the statements of
Bate–Martin–Röhrle, *A geometric approach to complete reducibility*, Invent. Math. 161 (2005),
Lemma 6.2, that are recorded as propositions in `AlgGroups.Structure.Dynamic.ParabolicLeviStatements`.

## Main results

* `parabolicIntersection_decomposition`: `BMR.ParabolicIntersectionDecomposition k A`, for `G` of finite type (neither reductive nor reduced is
  needed).
* `exists_decomp_of_commute`: the core of (iii) on `k`-points.  If `c(s)` and `d(t)` commute for
  all `s, t`, every `g ∈ P_c ∩ P_d` is `l a b v` with `l ∈ L_c ∩ L_d`, `a ∈ L_c ∩ U_d`,
  `b ∈ U_c ∩ L_d`, `v ∈ U_c ∩ U_d`.
* `mem_dynamicUnipotent_inf_iff`: if `c, d` commute (as cocharacters, `CocharsCommute`) and
  `σ(t) = c(t) d(t)` for `t ∈ kˣ`, then `U_σ ∩ P_c ∩ P_d = (L_c ∩ U_d)(U_c ∩ L_d)(U_c ∩ U_d)`.
* `maximalToriConjugateInParabolics`: `BMR.MaximalToriConjugateInParabolics k A`, for `G` of finite
  type.
* `exists_commutative_subgroup_of_cocharEval_commute`, `exists_dynamicParabolic_nsmul_add_eq_of_commute`: Lemma 6.2(i) in its
  literal form.  If `λ(s)` and `μ(t)` commute for all `s, t ∈ kˣ` then `λ, μ` factor through the
  Zariski closure `T` of the group they generate, which is a commutative closed subgroup scheme,
  and the library's proof of (i) for commutative `T` applies.
* `exists_cocharacter_mem_dynamicUnipotent_inf_iff`: for such `λ, μ` there is `σ` with
  `σ(t) = λ(t) μ(t)`, and `U_σ ∩ P_λ ∩ P_μ = (L_λ ∩ U_μ)(U_λ ∩ L_μ)(U_λ ∩ U_μ)`.
* `isRParabolic_of_exists_cocharacter_levi`: the easy direction of (ii).  For `μ ∈ Y(L_λ)`, the
  group `P_μ(L_λ) ⋉ R_u(P_λ)` is R-parabolic and contained in `P_λ`.  The other direction of
  (ii), and `ParabolicsInParabolicDescription` itself, are in `AlgGroups.Structure.Dynamic.ParabolicsInParabolic`.

## Proof outline

* **(iii), step 1** (`exists_limit`, `killsIdeal_limit_of_conj`, `exists_limit_mem`).  For
  `g ∈ P_c(k)` the limit `ℓ` along `c` has coordinates `ℓ(a) = g(γ₀ a)`, `ℓ ∈ L_c`, `ℓ⁻¹ g ∈ U_c`.
  If every conjugate `c(t) g c(t)⁻¹` lies in a closed subgroup `Spec (A ⧸ J)`, then so does `ℓ`:
  the Laurent polynomial `t ↦ (c(t) g c(t)⁻¹)(a)` vanishes on `kˣ` for `a ∈ J`, so all its
  coefficients vanish.
* **(iii), step 2** (`exists_decomp_of_commute`).  If `c(kˣ)` and `d(kˣ)` commute then `c(t) ∈ L_d`
  and `d(t) ∈ L_c`.  Taking the limit along `c`, then along `d`, then along `d` again, using
  `P_d`, `L_c`, `U_c` respectively as the closed subgroup, gives `g = ℓ₁ w`, `ℓ₁ = ℓ₂ a`,
  `w = b v` with the required memberships.
* **(iii), step 3** (`cocharFactorsThrough_of_dynamicLeviIdeal_le_of_commute`, `parabolicIntersection_decomposition`).  If a maximal
  torus `T` lies in `L_c` then `c` factors through `T`: pass to the identity component, which is
  connected, and use the corresponding statement for connected groups.  Then `c(s), d(t)` lie in
  the torus `T`, so commute.
* **The form with `σ = c + d`** (`killsIdeal_parabolic_sigma`, `mem_dynamicUnipotent_inf_iff`).
  From `dynCoeff_eq_sum` with `m = 1`, `P_c ∩ P_d ≤ P_σ` and the limit along `σ` of `g ∈ P_c ∩ P_d`
  is the limit along `c` of the limit along `d`.  Hence `U_d ∩ P_c` and `U_c ∩ P_d` lie in `U_σ`;
  with step 2 this gives the equality, since `L_σ ∩ U_σ = 1`.
* **(i) and the easy half of (ii)** (`isCocomm_quotient_vanishingIdeal`).  The quotient of `A` by
  the vanishing ideal of a commutative subgroup `Γ ≤ G(k)` is cocommutative: an element of
  `(A ⧸ I) ⊗ (A ⧸ I)` is zero as soon as it vanishes at all pairs of points of `Γ`.  So `Spec` of
  it is a commutative group scheme.  A cocharacter of `G` with `c(kˣ) ⊆ Γ` factors through it
  (`exists_cocharacter_of_cocharFactorsThrough`).  For (ii), `μ(t) ∈ L_λ` commutes with `λ(s)`.
* **Conjugacy of maximal tori in `P_c`** (`exists_conj_of_isMaxTorusIdeal`,
  `maximalToriConjugateInParabolics`).  A maximal torus of `G` in `P_c` is connected, so lies in
  the identity component `P_c°` (`le_identityComponent_of_connected`), where it is a maximal
  torus.  Two of them are conjugate by a point of `P_c°(k) ≤ P_c(k)`
  (`maximalTori_conjugate` in the connected group `P_c°`).

## Differences from the paper

No root subgroups, no root systems and no Borel subgroups of `G` are used in (iii): the proof is
by limits along cocharacters (the dynamic method) and the conjugacy of maximal tori in connected
groups.  The paper's (iii) uses `L ∩ M` and root subgroups; here the commutation of `c(kˣ)` and
`d(kˣ)` replaces the hypothesis that `L ∩ M` contains a maximal torus.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme
namespace BMR

section Limits

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- The limit of a `k`-point `g ∈ P_c(k)` along `c`: a point `ℓ ∈ L_c(k)` with `ℓ⁻¹ g ∈ U_c(k)`
whose coordinates are `ℓ(a) = g(γ₀ a)`. -/
lemma exists_limit (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    {g : WithConv (A →ₐ[k] k)} (hg : KillsIdeal k A (dynamicParabolicIdeal k A c) g) :
    ∃ ℓ : WithConv (A →ₐ[k] k), (∀ a, ℓ.ofConv a = g.ofConv (dynCoeff k c 0 a)) ∧
      KillsIdeal k A (dynamicLeviIdeal k A c) ℓ ∧
      KillsIdeal k A (dynamicUnipotentIdeal k A c) (ℓ⁻¹ * g) := by
  let e := Spec.mapMulEquiv (R := k) (S := A) (T := k)
  have hg' : g ∈ parSubgroup k k c := by rwa [killsIdeal_parabolic_iff] at hg
  have hgP : e g ∈ dynamicParabolic k A c := (mem_dynamicParabolic_mapMulEquiv_iff k A c g).mpr hg'
  obtain ⟨ℓ, hℓ, hlim⟩ := CommutingCocharacters.limitMap_mapMulEquiv k A c g hg'
  have hlimL : e ℓ ∈ dynamicLevi k A c := by
    rw [← hlim]; exact limitMap_mem_dynamicLevi k A c _
  have hlP : e ℓ ∈ dynamicParabolic k A c := dynamicLevi_le_dynamicParabolic k A c hlimL
  refine ⟨ℓ, hℓ, ?_, ?_⟩
  · rw [killsIdeal_levi_iff, ← mem_dynamicLevi_mapMulEquiv_iff]; exact hlimL
  · rw [killsIdeal_unipotent_iff, ← mem_dynamicUnipotent_mapMulEquiv_iff, map_mul, map_inv,
      mem_dynamicUnipotent_iff]
    refine ⟨mul_mem (inv_mem hlP) hgP, ?_⟩
    have h1 : (⟨(e ℓ)⁻¹ * e g, mul_mem (inv_mem hlP) hgP⟩ : dynamicParabolic k A c) =
        (⟨e ℓ, hlP⟩ : dynamicParabolic k A c)⁻¹ * ⟨e g, hgP⟩ := rfl
    rw [h1, map_mul, map_inv]
    have h2 := congrArg Subtype.val (limitRetract_of_mem_levi k A c ⟨e ℓ, hlimL⟩)
    change limitMap k A c ⟨e ℓ, _⟩ = e ℓ at h2
    rw [h2, hlim, inv_mul_cancel]

end Limits

section Decomposition

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- If the conjugates `c(t) g c(t)⁻¹` of `g` lie in a closed subscheme `Spec (A ⧸ J)` then so does
the limit `ℓ` of `g` along `c`. -/
lemma killsIdeal_limit_of_conj (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (J : Ideal A)
    {g ℓ : WithConv (A →ₐ[k] k)} (hℓ : ∀ a, ℓ.ofConv a = g.ofConv (dynCoeff k c 0 a))
    (hJ : ∀ lam : kˣ, KillsIdeal k A J
      (cocharEval (k := k) c lam * g * (cocharEval (k := k) c lam)⁻¹)) :
    KillsIdeal k A J ℓ := by
  intro a ha
  have hf : (orbitHom k k c g).ofConv a = 0 := by
    apply eq_zero_of_forall_laurentEvalT_eq_zero
    intro lam
    have h := congrArg (fun w => w.ofConv a) (convPost_laurentEvalT_orbitHom c lam g)
    simp only [convPost_ofConv_apply] at h
    rw [h]
    exact hJ lam a ha
  have h0 := orbitHom_coeff (R := k) (T := k) c g a 0
  rw [hf] at h0
  rw [hℓ, ← h0]
  rfl

/-- The limit of `g ∈ P_c(k)` along `c` lies in a closed subgroup `Spec (A ⧸ J)` as soon as the
conjugates `c(t) g c(t)⁻¹` do: then `g = ℓ (ℓ⁻¹ g)` with `ℓ ∈ L_c ∩ J` and `ℓ⁻¹ g ∈ U_c`. -/
lemma exists_limit_mem (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (J : Ideal A)
    {g : WithConv (A →ₐ[k] k)} (hg : KillsIdeal k A (dynamicParabolicIdeal k A c) g)
    (hJ : ∀ lam : kˣ, KillsIdeal k A J
      (cocharEval (k := k) c lam * g * (cocharEval (k := k) c lam)⁻¹)) :
    ∃ ℓ : WithConv (A →ₐ[k] k), KillsIdeal k A (dynamicLeviIdeal k A c) ℓ ∧ KillsIdeal k A J ℓ ∧
      KillsIdeal k A (dynamicUnipotentIdeal k A c) (ℓ⁻¹ * g) := by
  obtain ⟨ℓ, hℓ, hL, hU⟩ := exists_limit c hg
  exact ⟨ℓ, hL, killsIdeal_limit_of_conj c J hℓ hJ, hU⟩


/-- `c(t)` lies in `L_d` if it commutes with `d(s)` for all `s`. -/
lemma killsIdeal_levi_cocharEval_of_commute (c d : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hcd : ∀ s t : kˣ, cocharEval (k := k) c s * cocharEval (k := k) d t =
      cocharEval (k := k) d t * cocharEval (k := k) c s) (s : kˣ) :
    KillsIdeal k A (dynamicLeviIdeal k A d) (cocharEval (k := k) c s) :=
  (killsIdeal_dynamicLeviIdeal_iff_commute d _).mpr fun t => (hcd s t).symm

/-- **Equation (6.3) of Bate–Martin–Röhrle, on `k`-points, for commuting cocharacters.**  If
`c(s)` and `d(t)` commute for all `s, t`, then every `g ∈ P_c ∩ P_d` is a product
`l a b v` with `l ∈ L_c ∩ L_d`, `a ∈ L_c ∩ U_d`, `b ∈ U_c ∩ L_d`, `v ∈ U_c ∩ U_d`. -/
theorem exists_decomp_of_commute (c d : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hcd : ∀ s t : kˣ, cocharEval (k := k) c s * cocharEval (k := k) d t =
      cocharEval (k := k) d t * cocharEval (k := k) c s)
    {g : WithConv (A →ₐ[k] k)} (hgc : KillsIdeal k A (dynamicParabolicIdeal k A c) g)
    (hgd : KillsIdeal k A (dynamicParabolicIdeal k A d) g) :
    ∃ l a b v : WithConv (A →ₐ[k] k),
      (KillsIdeal k A (dynamicLeviIdeal k A c) l ∧ KillsIdeal k A (dynamicLeviIdeal k A d) l) ∧
      (KillsIdeal k A (dynamicLeviIdeal k A c) a ∧ KillsIdeal k A (dynamicUnipotentIdeal k A d) a) ∧
      (KillsIdeal k A (dynamicUnipotentIdeal k A c) b ∧ KillsIdeal k A (dynamicLeviIdeal k A d) b) ∧
      (KillsIdeal k A (dynamicUnipotentIdeal k A c) v ∧ KillsIdeal k A (dynamicUnipotentIdeal k A d) v) ∧
      g = l * a * b * v := by
  have hdc : ∀ s t : kˣ, cocharEval (k := k) d s * cocharEval (k := k) c t =
      cocharEval (k := k) c t * cocharEval (k := k) d s := fun s t => (hcd t s).symm
  have hcL : ∀ s, KillsIdeal k A (dynamicLeviIdeal k A d) (cocharEval (k := k) c s) :=
    killsIdeal_levi_cocharEval_of_commute c d hcd
  have hdL : ∀ s, KillsIdeal k A (dynamicLeviIdeal k A c) (cocharEval (k := k) d s) :=
    killsIdeal_levi_cocharEval_of_commute d c hdc
  have mem : ∀ (I : Ideal A) [I.IsHopfIdeal k] (x : WithConv (A →ₐ[k] k)),
      x ∈ killSubgroup (k := k) I ↔ KillsIdeal k A I x := fun I _ x => mem_killSubgroup_iff I x
  -- Step 1: the limit along `c`.
  obtain ⟨l₁, hl₁c, hl₁d, hw⟩ := exists_limit_mem c (dynamicParabolicIdeal k A d) hgc (fun s => by
    have h1 := (mem _ _).mpr (killsIdeal_parabolic_of_levi d (hcL s))
    have h2 := (mem _ _).mpr hgd
    exact (mem _ _).mp (mul_mem (mul_mem h1 h2) (inv_mem h1)))
  have hwd : KillsIdeal k A (dynamicParabolicIdeal k A d) (l₁⁻¹ * g) :=
    (mem _ _).mp (mul_mem (inv_mem ((mem _ _).mpr hl₁d)) ((mem _ _).mpr hgd))
  -- Step 2: the limit of `l₁` along `d`.
  obtain ⟨l, hl₂d, hl₂c, ha⟩ := exists_limit_mem d (dynamicLeviIdeal k A c) hl₁d (fun s => by
    have h1 := (mem (dynamicLeviIdeal k A c) _).mpr (hdL s)
    have h2 := (mem (dynamicLeviIdeal k A c) _).mpr hl₁c
    exact (mem _ _).mp (mul_mem (mul_mem h1 h2) (inv_mem h1)))
  have hac : KillsIdeal k A (dynamicLeviIdeal k A c) (l⁻¹ * l₁) :=
    (mem _ _).mp (mul_mem (inv_mem ((mem _ _).mpr hl₂c)) ((mem _ _).mpr hl₁c))
  -- Step 3: the limit of `w = l₁⁻¹ g` along `d`.
  obtain ⟨b, hbd, hbc, hv⟩ := exists_limit_mem d (dynamicUnipotentIdeal k A c) hwd (fun s =>
    killsIdeal_unipotent_conj c (killsIdeal_parabolic_of_levi c (hdL s)) hw)
  have hvc : KillsIdeal k A (dynamicUnipotentIdeal k A c) (b⁻¹ * (l₁⁻¹ * g)) :=
    (mem _ _).mp (mul_mem (inv_mem ((mem _ _).mpr hbc)) ((mem _ _).mpr hw))
  refine ⟨l, l⁻¹ * l₁, b, b⁻¹ * (l₁⁻¹ * g), ⟨hl₂c, hl₂d⟩, ⟨hac, ha⟩, ⟨hbc, hbd⟩, ⟨hvc, hv⟩, ?_⟩
  group

end Decomposition


section Tori

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- A cocharacter factors through the identity component. -/
lemma cocharFactorsThrough_identityComponentIdeal_of_mem [Algebra.FiniteType k A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    CocharFactorsThrough (identityComponentIdeal k A) c := by
  have _ : (RingHom.ker (cocharBialgHom c).toAlgHom.toRingHom).IsHopfIdeal k :=
    isHopfIdeal_ker_bialgHom (cocharBialgHom c)
  have _ : (RingHom.ker (cocharBialgHom c).toAlgHom.toRingHom).IsPrime := RingHom.ker_isPrime _
  intro a ha
  have h := identityComponentIdeal_le_of_isPrime (k := k)
    (RingHom.ker (cocharBialgHom c).toAlgHom.toRingHom) ha
  rw [← cocharBialgHom_toAlgHom c]
  exact h


attribute [local instance] finiteType_quotient

omit [IsAlgClosed k] in
lemma dynamicLeviIdeal_cocharRestrict_le_map (J : Ideal A) [J.IsHopfIdeal k]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough J c) :
    dynamicLeviIdeal k (A ⧸ J) (cocharRestrict J c hc) ≤
      (dynamicLeviIdeal k A c).map (Ideal.Quotient.mk J) := by
  unfold dynamicLeviIdeal
  rw [Ideal.span_le]
  rintro _ ⟨y, n, hn, rfl⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [SetLike.mem_coe, dynCoeff_cocharRestrict J c hc n a]
  exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨a, n, hn, rfl⟩)

/-- **A maximal torus whose group contains `L_c` carries `c`.**  If `T = Spec (A ⧸ I)` is a
maximal torus of `G` (not necessarily connected) with `T ≤ L_c`, then `c` factors through `T`. -/
lemma cocharFactorsThrough_of_dynamicLeviIdeal_le_of_commute [Algebra.FiniteType k A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) {I : Ideal A}
    (hT : IsMaxTorusIdeal k A I) (hle : dynamicLeviIdeal k A c ≤ I) :
    CocharFactorsThrough I c := by
  have _ := hT.isHopfIdeal
  have _ := hT.isDomain
  have hprime : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime I).mp hT.isDomain
  have hJI : identityComponentIdeal k A ≤ I := identityComponentIdeal_le_of_isPrime I
  have hc₀ := cocharFactorsThrough_identityComponentIdeal_of_mem c
  have hT' := hT.map_mk (identityComponentIdeal k A) hJI
  have hle' : dynamicLeviIdeal k (A ⧸ identityComponentIdeal k A)
      (cocharRestrict (identityComponentIdeal k A) c hc₀) ≤
      I.map (Ideal.Quotient.mk (identityComponentIdeal k A)) :=
    (dynamicLeviIdeal_cocharRestrict_le_map _ c hc₀).trans (Ideal.map_mono hle)
  have h := cocharFactorsThrough_of_dynamicLeviIdeal_le _ hT' hle'
  intro a ha
  have h2 := h (Ideal.Quotient.mk _ a) (Ideal.mem_map_of_mem _ ha)
  rwa [cocharAlg_cocharRestrict] at h2

/-- Cocharacters whose Levi subgroups both contain a maximal torus have commuting images. -/
lemma cocharEval_commute_of_levi_le [Algebra.FiniteType k A] {I : Ideal A}
    (hT : IsMaxTorusIdeal k A I) (c d : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hc : dynamicLeviIdeal k A c ≤ I) (hd : dynamicLeviIdeal k A d ≤ I) (s t : kˣ) :
    cocharEval (k := k) c s * cocharEval (k := k) d t =
      cocharEval (k := k) d t * cocharEval (k := k) c s := by
  have _ := hT.isHopfIdeal
  exact mul_comm_of_killsIdeal_isTorus I hT.isTorus
    ((cocharFactorsThrough_iff_forall_cocharEval I c).mp
      (cocharFactorsThrough_of_dynamicLeviIdeal_le_of_commute c hT hc) s)
    ((cocharFactorsThrough_iff_forall_cocharEval I d).mp
      (cocharFactorsThrough_of_dynamicLeviIdeal_le_of_commute d hT hd) t)

omit [IsAlgClosed k] in
/-- If two closed subgroup schemes have the same `T`-points for all `T`, then `H' ≤ H`. -/
lemma le_of_pointsSubgroup_eq {H H' : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k))}
    (h : ∀ S, H.pointsSubgroup S = H'.pointsSubgroup S) : H' ≤ H := by
  have : H'.incl ∈ H'.pointsSubgroup H'.carrier := ⟨𝟙 _, by change 𝟙 _ ≫ H'.incl = H'.incl; exact Category.id_comp _⟩
  rw [← h] at this
  obtain ⟨f, hf⟩ := this
  exact ⟨f, hf⟩

/-- A maximal split torus `T` of `G` is, as a closed subgroup scheme, `Spec (A ⧸ I)` for a
maximal torus ideal `I`. -/
lemma exists_isMaxTorusIdeal_of_isMaximalSplitTorus
    (T : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k))) (hT : T.IsMaximalSplitTorus k) :
    ∃ (I : Ideal A) (_ : I.IsHopfIdeal k), IsMaxTorusIdeal k A I ∧
      T ≤ ClosedSubgroupScheme.ofHopfIdeal k A I ∧ ClosedSubgroupScheme.ofHopfIdeal k A I ≤ T := by
  classical
  obtain ⟨hT_tor, hT_max⟩ := (ClosedSubgroupScheme.isMaximalTorus_iff_isMaximalSplitTorus T).mpr hT
  obtain ⟨I, hI_hopf, hTI, hIT⟩ := ClosedSubgroupScheme.exists_ofHopfIdeal_equiv T
  let e : T.carrier ≅ (ClosedSubgroupScheme.ofHopfIdeal k A I).carrier :=
    { hom := ClosedSubgroupScheme.factor hTI
      inv := ClosedSubgroupScheme.factor hIT
      hom_inv_id := by
        have : Mono T.incl.left := inferInstance
        ext1; apply (cancel_mono T.incl.left).mp
        simp only [Over.comp_left, Over.id_left, Category.assoc, Category.id_comp]
        have h1 := congrArg Over.Hom.left (ClosedSubgroupScheme.factor_comp_incl hIT)
        have h2 := congrArg Over.Hom.left (ClosedSubgroupScheme.factor_comp_incl hTI)
        rw [Over.comp_left] at h1 h2
        rw [h1, h2]
      inv_hom_id := by
        have : Mono (ClosedSubgroupScheme.ofHopfIdeal k A I).incl.left := inferInstance
        ext1; apply (cancel_mono (ClosedSubgroupScheme.ofHopfIdeal k A I).incl.left).mp
        simp only [Over.comp_left, Over.id_left, Category.assoc, Category.id_comp]
        have h1 := congrArg Over.Hom.left (ClosedSubgroupScheme.factor_comp_incl hTI)
        have h2 := congrArg Over.Hom.left (ClosedSubgroupScheme.factor_comp_incl hIT)
        rw [Over.comp_left] at h1 h2
        rw [h1, h2] }
  have hI_split : IsSplitTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)) := by
    obtain ⟨r, eT, heT⟩ := (isTorus_iff_isSplitTorus_of_isAlgClosed T.carrier).mp hT_tor
    have : IsMonHom eT.hom := heT
    refine ⟨r, e.symm ≪≫ eT, ?_⟩
    change IsMonHom (e.inv ≫ eT.hom)
    infer_instance
  have hI_tor : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)) :=
    (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr hI_split
  obtain ⟨r, ⟨eD⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus (k := k) hI_tor
  have hI_dom : IsDomain (A ⧸ I) :=
    Function.Injective.isDomain eD.toAlgEquiv.toRingEquiv.toRingHom eD.injective
  refine ⟨I, hI_hopf, ⟨⟨hI_hopf, hI_dom, hI_tor⟩, ?_⟩, hTI, hIT⟩
  intro J hJ hJ_le
  obtain ⟨hJh, hJd, hJt⟩ := hJ
  have hT_le_J : T ≤ ClosedSubgroupScheme.ofHopfIdeal k A J :=
    hTI.trans ((ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff I J).mpr hJ_le)
  have hJ_le_T : ClosedSubgroupScheme.ofHopfIdeal k A J ≤ T :=
    hT_max (ClosedSubgroupScheme.ofHopfIdeal k A J) hJt hT_le_J
  have hI_le_J : I ≤ J :=
    (ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff J I).mp (hJ_le_T.trans hTI)
  exact le_antisymm hJ_le hI_le_J

end Tori

section LemmaIII

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]

/-- **Lemma 6.2(iii)** of Bate–Martin–Röhrle, equation (6.3). -/
theorem parabolicIntersection_decomposition : ParabolicIntersectionDecomposition k A := by
  intro c d T hT hc hd g hg
  obtain ⟨I, hIh, hI, hTI, hIT⟩ := exists_isMaxTorusIdeal_of_isMaximalSplitTorus T hT
  have hcI : dynamicLeviIdeal k A c ≤ I :=
    (ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff I (dynamicLeviIdeal k A c)).mp
      (hIT.trans hc)
  have hdI : dynamicLeviIdeal k A d ≤ I :=
    (ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff I (dynamicLeviIdeal k A d)).mp
      (hIT.trans hd)
  let e := Spec.mapMulEquiv (R := k) (S := A) (T := k)
  obtain ⟨g', rfl⟩ := e.surjective g
  obtain ⟨l, a, b, v, ⟨hlc, hld⟩, ⟨hac, had⟩, ⟨hbc, hbd⟩, ⟨hvc, hvd⟩, hg'⟩ :=
    exists_decomp_of_commute c d (cocharEval_commute_of_levi_le hI c d hcI hdI)
      ((killsIdeal_parabolic_iff_mem c g').mpr hg.1) ((killsIdeal_parabolic_iff_mem d g').mpr hg.2)
  refine ⟨e l, ⟨(killsIdeal_levi_iff_mem c l).mp hlc, (killsIdeal_levi_iff_mem d l).mp hld⟩,
    e a, ⟨(killsIdeal_levi_iff_mem c a).mp hac, (killsIdeal_unipotent_iff_mem d a).mp had⟩,
    e b, ⟨(killsIdeal_unipotent_iff_mem c b).mp hbc, (killsIdeal_levi_iff_mem d b).mp hbd⟩,
    e v, ⟨(killsIdeal_unipotent_iff_mem c v).mp hvc, (killsIdeal_unipotent_iff_mem d v).mp hvd⟩, ?_⟩
  rw [hg', map_mul, map_mul, map_mul]

end LemmaIII

section D3

open CommutingCocharacters in
/-- `GmHopf.evalUnit` at a unit of `k` agrees with `laurentEvalT`. -/
lemma evalUnit_eq_laurentEvalT {k : Type u} [Field k] (u : kˣ) :
    GmHopf.evalUnit k u = laurentEvalT (k := k) k u := by
  apply GmHopf.algHom_ext k
  rw [GmHopf.evalUnit_T]
  change _ = laurentEvalT (k := k) k u (AddMonoidAlgebra.single (1 : ℤ) (1 : k))
  rw [laurentEvalT_single]
  simp

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]

open CommutingCocharacters in
omit [IsAlgClosed k] in
lemma cEval_eq_cocharEval (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (u : kˣ) :
    cEval k c k u = cocharEval (k := k) c u := by
  apply WithConv.ofConv_injective
  rw [cEval_ofConv, evalUnit_eq_laurentEvalT]
  rfl

omit [IsAlgClosed k] in
open CommutingCocharacters in
/-- Commuting cocharacters have commuting images on `k`-points. -/
lemma cocharEval_commute_of_cocharsCommute {c d : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
    (h : CocharsCommute (R := k) c d) (s t : kˣ) :
    cocharEval (k := k) c s * cocharEval (k := k) d t =
      cocharEval (k := k) d t * cocharEval (k := k) c s := by
  have := h k s t
  rwa [cEval_eq_cocharEval, cEval_eq_cocharEval] at this

open CommutingCocharacters in
/-- A cocharacter that agrees with `c d` on `k`-points satisfies `IsComb` for `m = 1`. -/
lemma isComb_one_of_cocharEval (c d σ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hσ : ∀ t : kˣ, cocharEval (k := k) σ t = cocharEval (k := k) c t * cocharEval (k := k) d t) :
    IsComb k c d σ 1 := by
  have hX : WithConv.toConv (cocharAlg k σ) =
      WithConv.toConv (cocharAlg k c) * WithConv.toConv (cocharAlg k d) := by
    apply WithConv.ofConv_injective
    apply AlgHom.ext
    intro a
    apply sub_eq_zero.mp
    apply eq_zero_of_forall_laurentEvalT_eq_zero
    intro lam
    have h1 : ∀ e : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)),
        convPost k A (laurentEvalT (k := k) k lam) (WithConv.toConv (cocharAlg k e)) =
          cocharEval (k := k) e lam := fun e => by
      apply WithConv.ofConv_injective; rw [convPost_apply]; rfl
    have h2 := congrArg (fun w => w.ofConv a) (hσ lam)
    rw [← h1, ← h1, ← h1, ← map_mul] at h2
    rw [map_sub]
    have h3 := h2
    simp only [convPost_ofConv_apply] at h3
    rw [h3, sub_self]
  intro B _ _ u
  rw [cEval_eq_convPost, cEval_eq_convPost, cEval_eq_convPost, hX, map_mul, pow_one]

end D3

section Sigma

open CommutingCocharacters

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {c d σ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}

lemma dynCoeff_sigma_sum (hn : IsComb k c d σ 1) (a : A) (n : ℤ) :
    dynCoeff k σ n a = ∑ i ∈ ((twoOrbit c d).ofConv a).coeff.support,
      dynCoeff k d (n - i) (dynCoeff k c i a) := by
  have := dynCoeff_eq_sum c d σ 1 hn a n
  simpa using this

/-- For `g ∈ P_c ∩ P_d`, the point `g` lies in `P_σ` and its limit along `σ` is the limit along
`c` of its limit along `d`. -/
lemma killsIdeal_parabolic_sigma (hcomm : CocharsCommute (R := k) c d) (hn : IsComb k c d σ 1)
    {g : WithConv (A →ₐ[k] k)} (hc : KillsIdeal k A (dynamicParabolicIdeal k A c) g)
    (hd : KillsIdeal k A (dynamicParabolicIdeal k A d) g) :
    KillsIdeal k A (dynamicParabolicIdeal k A σ) g ∧
      ∀ x, g.ofConv (dynCoeff k σ 0 x) = g.ofConv (dynCoeff k d 0 (dynCoeff k c 0 x)) := by
  have hc' : g ∈ parSubgroup k k c := by rwa [killsIdeal_parabolic_iff] at hc
  have hd' : g ∈ parSubgroup k k d := by rwa [killsIdeal_parabolic_iff] at hd
  have hterm : ∀ (i j : ℤ) (x : A), (i < 0 ∨ j < 0) →
      g.ofConv (dynCoeff k d j (dynCoeff k c i x)) = 0 := by
    rintro i j x (hi | hj)
    · rw [dynCoeff_comm c d hcomm i j x]
      exact (mem_parSubgroup_iff k k c g).mp hc' _ i hi
    · exact (mem_parSubgroup_iff k k d g).mp hd' _ j hj
  refine ⟨?_, fun x => ?_⟩
  · rw [killsIdeal_parabolic_iff, mem_parSubgroup_iff]
    intro a n hn'
    rw [dynCoeff_sigma_sum hn, map_sum]
    refine Finset.sum_eq_zero fun i _ => hterm i (n - i) a ?_
    omega
  · rw [dynCoeff_sigma_sum hn, map_sum]
    rw [Finset.sum_eq_single (0 : ℤ)]
    · simp
    · intro i _ hi
      exact hterm i (0 - i) x (by omega)
    · intro h0
      have h1 : ((twoOrbit c d).ofConv x).coeff 0 = 0 := by
        by_contra hne
        exact h0 (Finsupp.mem_support_iff.mpr hne)
      have h2 := twoOrbit_coeff c d x 0 0
      rw [h1] at h2
      have h3 : dynCoeff k d 0 (dynCoeff k c 0 x) = 0 := by
        rw [← h2]; rfl
      simp [h3]

/-- `U_d ∩ P_c ≤ U_σ`. -/
private lemma killsIdeal_unipotent_sigma_left (hcomm : CocharsCommute (R := k) c d)
    (hn : IsComb k c d σ 1) {g : WithConv (A →ₐ[k] k)}
    (hc : KillsIdeal k A (dynamicParabolicIdeal k A c) g)
    (hd : KillsIdeal k A (dynamicUnipotentIdeal k A d) g) :
    KillsIdeal k A (dynamicUnipotentIdeal k A σ) g := by
  have hd' : g ∈ uniSubgroup k k d := by rwa [killsIdeal_unipotent_iff] at hd
  obtain ⟨hPσ, hlim⟩ := killsIdeal_parabolic_sigma hcomm hn hc
    (killsIdeal_parabolic_of_unipotent d hd)
  rw [killsIdeal_unipotent_iff, mem_uniSubgroup_iff]
  refine ⟨(mem_parSubgroup_iff k k σ g).mp (by rwa [← killsIdeal_parabolic_iff]), fun x => ?_⟩
  rw [hlim, (mem_uniSubgroup_iff k k d g).mp hd' |>.2]
  simp [counit_dynCoeff]

end Sigma

section D3main

open CommutingCocharacters

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {c d σ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}

omit [IsAlgClosed k] in
lemma cocharsCommute_symm (hcomm : CocharsCommute (R := k) c d) : CocharsCommute (R := k) d c :=
  fun B _ _ u v => (hcomm B v u).symm

omit [IsAlgClosed k] in
lemma isComb_one_symm (hcomm : CocharsCommute (R := k) c d) (hn : IsComb k c d σ 1) :
    IsComb k d c σ 1 := fun B _ _ u => by
  rw [hn B u, pow_one, pow_one, hcomm B u u]

omit [IsAlgClosed k] in
/-- `U_c ∩ P_d ≤ U_σ`. -/
private lemma killsIdeal_unipotent_sigma_right (hcomm : CocharsCommute (R := k) c d)
    (hn : IsComb k c d σ 1) {g : WithConv (A →ₐ[k] k)}
    (hc : KillsIdeal k A (dynamicUnipotentIdeal k A c) g)
    (hd : KillsIdeal k A (dynamicParabolicIdeal k A d) g) :
    KillsIdeal k A (dynamicUnipotentIdeal k A σ) g :=
  killsIdeal_unipotent_sigma_left (cocharsCommute_symm hcomm) (isComb_one_symm hcomm hn) hd hc

/-- **Lemma 6.2(iii), the form with `σ = c + d`**, on `k`-points. -/
private theorem killsIdeal_unipotent_sigma_iff (hcomm : CocharsCommute (R := k) c d)
    (hσ : ∀ t : kˣ, cocharEval (k := k) σ t = cocharEval (k := k) c t * cocharEval (k := k) d t)
    {g : WithConv (A →ₐ[k] k)} :
    (KillsIdeal k A (dynamicUnipotentIdeal k A σ) g ∧
      (KillsIdeal k A (dynamicParabolicIdeal k A c) g ∧
        KillsIdeal k A (dynamicParabolicIdeal k A d) g)) ↔
      ∃ a b v : WithConv (A →ₐ[k] k),
        (KillsIdeal k A (dynamicLeviIdeal k A c) a ∧ KillsIdeal k A (dynamicUnipotentIdeal k A d) a) ∧
        (KillsIdeal k A (dynamicUnipotentIdeal k A c) b ∧ KillsIdeal k A (dynamicLeviIdeal k A d) b) ∧
        (KillsIdeal k A (dynamicUnipotentIdeal k A c) v ∧
          KillsIdeal k A (dynamicUnipotentIdeal k A d) v) ∧ g = a * b * v := by
  have hn := isComb_one_of_cocharEval c d σ hσ
  have mem : ∀ (I : Ideal A) [I.IsHopfIdeal k] (x : WithConv (A →ₐ[k] k)),
      x ∈ killSubgroup (k := k) I ↔ KillsIdeal k A I x := fun I _ x => mem_killSubgroup_iff I x
  constructor
  · rintro ⟨hgσ, hgc, hgd⟩
    obtain ⟨l, a, b, v, ⟨hlc, hld⟩, ⟨hac, had⟩, ⟨hbc, hbd⟩, ⟨hvc, hvd⟩, hg⟩ :=
      exists_decomp_of_commute c d (cocharEval_commute_of_cocharsCommute hcomm) hgc hgd
    have haσ := killsIdeal_unipotent_sigma_left hcomm hn
      (killsIdeal_parabolic_of_levi c hac) had
    have hbσ := killsIdeal_unipotent_sigma_right hcomm hn hbc
      (killsIdeal_parabolic_of_levi d hbd)
    have hvσ := killsIdeal_unipotent_sigma_left hcomm hn
      (killsIdeal_parabolic_of_unipotent c hvc) hvd
    have hlU : KillsIdeal k A (dynamicUnipotentIdeal k A σ) l := by
      have : l = g * v⁻¹ * b⁻¹ * a⁻¹ := by rw [hg]; group
      rw [this, ← mem]
      exact mul_mem (mul_mem (mul_mem ((mem _ _).mpr hgσ) (inv_mem ((mem _ _).mpr hvσ)))
        (inv_mem ((mem _ _).mpr hbσ))) (inv_mem ((mem _ _).mpr haσ))
    have hlL : KillsIdeal k A (dynamicLeviIdeal k A σ) l := by
      rw [killsIdeal_dynamicLeviIdeal_iff_commute]
      intro lam
      have h1 := (killsIdeal_dynamicLeviIdeal_iff_commute c l).mp hlc lam
      have h2 := (killsIdeal_dynamicLeviIdeal_iff_commute d l).mp hld lam
      rw [hσ lam, mul_assoc, h2, ← mul_assoc, h1, mul_assoc]
    have hl1 : l = 1 := killsIdeal_levi_of_unipotent_inf σ hlL hlU
    refine ⟨a, b, v, ⟨hac, had⟩, ⟨hbc, hbd⟩, ⟨hvc, hvd⟩, ?_⟩
    rw [hg, hl1, one_mul]
  · rintro ⟨a, b, v, ⟨hac, had⟩, ⟨hbc, hbd⟩, ⟨hvc, hvd⟩, rfl⟩
    have haσ := killsIdeal_unipotent_sigma_left hcomm hn
      (killsIdeal_parabolic_of_levi c hac) had
    have hbσ := killsIdeal_unipotent_sigma_right hcomm hn hbc
      (killsIdeal_parabolic_of_levi d hbd)
    have hvσ := killsIdeal_unipotent_sigma_left hcomm hn
      (killsIdeal_parabolic_of_unipotent c hvc) hvd
    have hac' := killsIdeal_parabolic_of_levi c hac
    have had' := killsIdeal_parabolic_of_unipotent d had
    have hbc' := killsIdeal_parabolic_of_unipotent c hbc
    have hbd' := killsIdeal_parabolic_of_levi d hbd
    have hvc' := killsIdeal_parabolic_of_unipotent c hvc
    have hvd' := killsIdeal_parabolic_of_unipotent d hvd
    refine ⟨?_, ?_, ?_⟩
    · rw [← mem]
      exact mul_mem (mul_mem ((mem _ _).mpr haσ) ((mem _ _).mpr hbσ)) ((mem _ _).mpr hvσ)
    · rw [← mem]
      exact mul_mem (mul_mem ((mem _ _).mpr hac') ((mem _ _).mpr hbc')) ((mem _ _).mpr hvc')
    · rw [← mem]
      exact mul_mem (mul_mem ((mem _ _).mpr had') ((mem _ _).mpr hbd')) ((mem _ _).mpr hvd')

end D3main

section D3points

open CommutingCocharacters

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {c d σ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}

/-- **Lemma 6.2(iii), the form with `σ = c + d`**: if `c` and `d` commute and `σ(t) = c(t) d(t)`
for `t ∈ kˣ`, then `U_σ ∩ P_c ∩ P_d = (L_c ∩ U_d)(U_c ∩ L_d)(U_c ∩ U_d)`. -/
theorem mem_dynamicUnipotent_inf_iff (hcomm : CocharsCommute (R := k) c d)
    (hσ : ∀ t : kˣ, cocharEval (k := k) σ t = cocharEval (k := k) c t * cocharEval (k := k) d t)
    (g : Points ((Spec ↧A).asOver (Spec ↧k)) (baseSpec k)) :
    g ∈ dynamicUnipotent k A σ ⊓ (dynamicParabolic k A c ⊓ dynamicParabolic k A d) ↔
      ∃ a ∈ dynamicLevi k A c ⊓ dynamicUnipotent k A d,
      ∃ b ∈ dynamicUnipotent k A c ⊓ dynamicLevi k A d,
      ∃ v ∈ dynamicUnipotent k A c ⊓ dynamicUnipotent k A d, g = a * b * v := by
  obtain ⟨g', rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective g
  have key := killsIdeal_unipotent_sigma_iff hcomm hσ (g := g')
  simp only [Subgroup.mem_inf, ← killsIdeal_unipotent_iff_mem, ← killsIdeal_parabolic_iff_mem]
  rw [key]
  constructor
  · rintro ⟨a, b, v, ⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, rfl⟩
    exact ⟨Spec.mapMulEquiv a, ⟨(killsIdeal_levi_iff_mem c a).mp h1,
      (killsIdeal_unipotent_iff_mem d a).mp h2⟩, Spec.mapMulEquiv b,
      ⟨(killsIdeal_unipotent_iff_mem c b).mp h3, (killsIdeal_levi_iff_mem d b).mp h4⟩,
      Spec.mapMulEquiv v, ⟨(killsIdeal_unipotent_iff_mem c v).mp h5,
        (killsIdeal_unipotent_iff_mem d v).mp h6⟩, by rw [map_mul, map_mul]⟩
  · rintro ⟨a', ⟨h1, h2⟩, b', ⟨h3, h4⟩, v', ⟨h5, h6⟩, hg⟩
    obtain ⟨a, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective a'
    obtain ⟨b, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective b'
    obtain ⟨v, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective v'
    refine ⟨a, b, v, ⟨(killsIdeal_levi_iff_mem c a).mpr h1, (killsIdeal_unipotent_iff_mem d a).mpr h2⟩,
      ⟨(killsIdeal_unipotent_iff_mem c b).mpr h3, (killsIdeal_levi_iff_mem d b).mpr h4⟩,
      ⟨(killsIdeal_unipotent_iff_mem c v).mpr h5, (killsIdeal_unipotent_iff_mem d v).mpr h6⟩, ?_⟩
    apply (Spec.mapMulEquiv (R := k) (S := A) (T := k)).injective
    rw [hg, map_mul, map_mul]

end D3points

section F

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]

attribute [local instance] finiteType_quotient

/-- Two maximal tori of `G` lying in a connected closed subgroup `Spec (A ⧸ H)` are conjugate
by a point of that subgroup. -/
lemma exists_conj_of_isMaxTorusIdeal (H : Ideal A) [H.IsHopfIdeal k] [IsDomain (A ⧸ H)]
    {I₁ I₂ : Ideal A} (h₁ : IsMaxTorusIdeal k A I₁) (h₂ : IsMaxTorusIdeal k A I₂)
    (hH₁ : H ≤ I₁) (hH₂ : H ≤ I₂) :
    ∃ q : WithConv (A →ₐ[k] k), KillsIdeal k A H q ∧
      (∀ y, KillsIdeal k A I₂ y → KillsIdeal k A I₁ (q * y * q⁻¹)) ∧
      (∀ z, KillsIdeal k A I₁ z → KillsIdeal k A I₂ (q⁻¹ * z * q)) := by
  have hT₁ := h₁.map_mk H hH₁
  have hT₂ := h₂.map_mk H hH₂
  have _ := hT₁.isHopfIdeal
  have _ := hT₁.isDomain
  have _ := hT₂.isHopfIdeal
  have _ := hT₂.isDomain
  obtain ⟨g, hg⟩ := maximalTori_conjugate _ hT₁.isTorus hT₁.forall_eq _ hT₂.isTorus hT₂.forall_eq
  have hg' : ∀ a, a ∈ I₁.map (Ideal.Quotient.mk H) ↔
      conjAlgEquiv g a ∈ I₂.map (Ideal.Quotient.mk H) := fun a => by
    rw [← hg]; rfl
  let pull := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) H)
  refine ⟨pull g, killsIdeal_kPointsPullHom_mk H g, fun y hy => ?_, fun z hz => ?_⟩
  · obtain ⟨x, rfl⟩ := exists_kPointsPullHom_mk_eq H (fun a ha => hy a (hH₂ ha))
    have hx : KillsIdeal k (A ⧸ H) (I₂.map (Ideal.Quotient.mk H)) x :=
      (killsIdeal_map_mk_iff_pull H I₂ x).mpr hy
    have h2 : KillsIdeal k (A ⧸ H) (I₁.map (Ideal.Quotient.mk H)) (g * x * g⁻¹) := by
      intro a ha
      have h := AlgHom.congr_fun (comp_conjAlgEquiv x g) a
      change x.ofConv (conjAlgEquiv g a) = (g * x * g⁻¹).ofConv a at h
      rw [← h]
      exact hx _ ((hg' a).mp ha)
    have h3 := (killsIdeal_map_mk_iff_pull H I₁ _).mp h2
    simpa only [pull, map_mul, map_inv] using h3
  · obtain ⟨w, rfl⟩ := exists_kPointsPullHom_mk_eq H (fun a ha => hz a (hH₁ ha))
    have hw : KillsIdeal k (A ⧸ H) (I₁.map (Ideal.Quotient.mk H)) w :=
      (killsIdeal_map_mk_iff_pull H I₁ w).mpr hz
    have h2 : KillsIdeal k (A ⧸ H) (I₂.map (Ideal.Quotient.mk H)) (g⁻¹ * w * g) := by
      intro a ha
      have h := AlgHom.congr_fun (comp_conjAlgEquiv_symm w g) a
      change w.ofConv ((conjAlgEquiv g).symm a) = (g⁻¹ * w * g).ofConv a at h
      rw [← h]
      refine hw _ ((hg' _).mpr ?_)
      rwa [AlgEquiv.apply_symm_apply]
    have h3 := (killsIdeal_map_mk_iff_pull H I₂ _).mp h2
    simpa only [pull, map_mul, map_inv] using h3

/-- **Conjugacy of maximal tori in R-parabolic subgroups**: any two maximal split tori of `G`
contained in `P_c` are conjugate by an element of `P_c(k)`.  Here `G` is not assumed connected or
reductive. -/
theorem maximalToriConjugateInParabolics : MaximalToriConjugateInParabolics k A := by
  intro c T T' hT hT' hTc hT'c
  obtain ⟨I₁, h₁, hI₁, hT1, h1T⟩ := exists_isMaxTorusIdeal_of_isMaximalSplitTorus T hT
  obtain ⟨I₂, h₂, hI₂, hT2, h2T⟩ := exists_isMaxTorusIdeal_of_isMaximalSplitTorus T' hT'
  have _ := hI₁.isDomain
  have _ := hI₂.isDomain
  set K := dynamicParabolicScheme k A c with hK
  have hH : ∀ (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)],
      ClosedSubgroupScheme.ofHopfIdeal k A I ≤ K → K.identityComponentIdeal k A ≤ I := by
    intro I _ _ hIK
    have : IsReduced (ClosedSubgroupScheme.ofHopfIdeal k A I).carrier.left := by
      change IsReduced (Spec ↧(A ⧸ I)); infer_instance
    have : ConnectedSpace (ClosedSubgroupScheme.ofHopfIdeal k A I).carrier.left := by
      change ConnectedSpace (Spec ↧(A ⧸ I)); infer_instance
    have h := ClosedSubgroupScheme.le_identityComponent_of_connected k A (H := K)
      (K := ClosedSubgroupScheme.ofHopfIdeal k A I) hIK
    exact (ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff I _).mp h
  obtain ⟨q, hqH, hq1, hq2⟩ := exists_conj_of_isMaxTorusIdeal (K.identityComponentIdeal k A) hI₁
    hI₂ (hH I₁ (h1T.trans hTc)) (hH I₂ (h2T.trans hT'c))
  have hIPH : dynamicParabolicIdeal k A c ≤ K.identityComponentIdeal k A :=
    (ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff _ _).mp
      (K.identityComponent_le k A)
  have hqP : KillsIdeal k A (dynamicParabolicIdeal k A c) q := fun a ha => hqH a (hIPH ha)
  have hpts : ∀ (T₀ : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k))) (I : Ideal A)
      [I.IsHopfIdeal k], T₀ ≤ ClosedSubgroupScheme.ofHopfIdeal k A I →
      ClosedSubgroupScheme.ofHopfIdeal k A I ≤ T₀ →
      T₀.pointsSubgroup (baseSpec k) =
        (ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup (baseSpec k) :=
    fun T₀ I _ h h' => le_antisymm (ClosedSubgroupScheme.pointsSubgroup_mono h _)
      (ClosedSubgroupScheme.pointsSubgroup_mono h' _)
  have hmem : ∀ (I : Ideal A) [I.IsHopfIdeal k] (x : WithConv (A →ₐ[k] k)),
      Spec.mapMulEquiv x ∈ (ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup (baseSpec k) ↔
        KillsIdeal k A I x := fun I _ x => mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal I x
  refine ⟨Spec.mapMulEquiv q⁻¹, ?_, ?_⟩
  · refine (killsIdeal_parabolic_iff_mem c q⁻¹).mp ?_
    exact (mem_killSubgroup_iff _ _).mp (inv_mem ((mem_killSubgroup_iff _ _).mpr hqP))
  · rw [hpts T I₁ hT1 h1T, hpts T' I₂ hT2 h2T]
    ext y
    obtain ⟨y', rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective y
    rw [mem_conjSubgroup_iff]
    have hy : (Spec.mapMulEquiv (R := k) (S := A) (T := k) q⁻¹)⁻¹ *
        Spec.mapMulEquiv y' * Spec.mapMulEquiv q⁻¹ = Spec.mapMulEquiv (q * y' * q⁻¹) := by
      simp [map_mul, map_inv]
    rw [hy, hmem, hmem]
    constructor
    · intro h
      have := hq2 _ h
      simpa [mul_assoc] using this
    · intro h
      exact hq1 _ h

end F

section LemmaIBase

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- A cocharacter of `G` factoring through `Spec (A ⧸ J)` lifts to a cocharacter of it. -/
lemma exists_cocharacter_of_cocharFactorsThrough (J : Ideal A) [J.IsHopfIdeal k]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough J c) :
    ∃ c' : Cocharacter k (ClosedSubgroupScheme.ofHopfIdeal k A J).carrier,
      (ClosedSubgroupScheme.ofHopfIdeal k A J).cocharacter k c' = c := by
  have h := (ClosedSubgroupScheme.exists_factor_over_iff J (Gm k) c.hom).mpr
    ((ClosedSubgroupScheme.exists_factor_iff_sectionsPullback (A := ↧A) J
      (ClosedSubgroupScheme.affineLeft c.hom)).mpr (fun a ha => by
        have h1 : ClosedSubgroupScheme.affineLeft c.hom =
            Spec.map (CommRingCat.ofHom (cocharAlg k c).toRingHom) :=
          congrArg CommaMorphism.left (mapMulEquiv_cocharAlg k c).symm
        rw [h1]
        exact (ClosedSubgroupScheme.sectionsPullback_map_eq_zero_iff
          (CommRingCat.ofHom (cocharAlg k c).toRingHom) a).mpr (hc a ha)))
  obtain ⟨f, hf⟩ := h
  have := c.isMonHom
  have hmon : IsMonHom f :=
    { one_hom := by
        rw [← cancel_mono (ClosedSubgroupScheme.ofHopfIdeal k A J).incl, Category.assoc, hf,
          IsMonHom.one_hom c.hom, IsMonHom.one_hom (ClosedSubgroupScheme.ofHopfIdeal k A J).incl]
      mul_hom := by
        rw [← cancel_mono (ClosedSubgroupScheme.ofHopfIdeal k A J).incl, Category.assoc,
          Category.assoc, hf, IsMonHom.mul_hom c.hom,
          IsMonHom.mul_hom (ClosedSubgroupScheme.ofHopfIdeal k A J).incl,
          MonoidalCategory.tensorHom_comp_tensorHom_assoc, hf] }
  exact ⟨⟨f⟩, Cocharacter.ext k hf⟩

/-- The quotient of `A` by the vanishing ideal of a commutative subgroup `Γ ≤ G(k)` is a
cocommutative Hopf algebra. -/
lemma isCocomm_quotient_vanishingIdeal (Γ : Subgroup (WithConv (A →ₐ[k] k)))
    (hΓ : ∀ g ∈ Γ, ∀ h ∈ Γ, g * h = h * g) :
    Coalgebra.IsCocomm k (A ⧸ vanishingIdeal k A Γ) := by
  let I := vanishingIdeal k A Γ
  refine ⟨?_⟩
  apply LinearMap.ext
  intro y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  let mkI : A →ₗ[k] (A ⧸ I) := (Ideal.Quotient.mkₐ k I).toLinearMap
  have hc : Coalgebra.comul (R := k) (Ideal.Quotient.mk I a) =
      TensorProduct.map mkI mkI (Coalgebra.comul (R := k) a) :=
    (LinearMap.congr_fun (Bialgebra.Quotient.mkBialgHom (R := k) I).map_comp_comul a).symm
  change TensorProduct.comm k (A ⧸ I) (A ⧸ I) (Coalgebra.comul (R := k) (Ideal.Quotient.mk I a)) =
    Coalgebra.comul (R := k) (Ideal.Quotient.mk I a)
  rw [hc]
  set z := TensorProduct.map mkI mkI (Coalgebra.comul (R := k) a) with hz
  have hcomp : ∀ (g₁ g₂ : WithConv (A →ₐ[k] k)) (h₁ : g₁ ∈ Γ) (h₂ : g₂ ∈ Γ)
      (w : (A ⧸ I) ⊗[k] (A ⧸ I)),
      vanishingIdealLift k A Γ h₂ (evalLeftAlgHom (vanishingIdealLift k A Γ h₁) w) =
        (Algebra.TensorProduct.lmul' k) (Algebra.TensorProduct.map
          (vanishingIdealLift k A Γ h₁) (vanishingIdealLift k A Γ h₂) w) := by
    intro g₁ g₂ h₁ h₂ w
    induction w using TensorProduct.inductionOn with
    | tmul x y => simp [evalLeftAlgHom_tmul, smul_eq_mul]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hcommz : ∀ (φ₁ φ₂ : (A ⧸ I) →ₐ[k] k) (w : (A ⧸ I) ⊗[k] (A ⧸ I)),
      (Algebra.TensorProduct.lmul' k) (Algebra.TensorProduct.map φ₁ φ₂
        (TensorProduct.comm k (A ⧸ I) (A ⧸ I) w)) =
      (Algebra.TensorProduct.lmul' k) (Algebra.TensorProduct.map φ₂ φ₁ w) := by
    intro φ₁ φ₂ w
    induction w using TensorProduct.inductionOn with
    | tmul x y => simp [mul_comm]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hgz : ∀ (g₁ g₂ : WithConv (A →ₐ[k] k)) (h₁ : g₁ ∈ Γ) (h₂ : g₂ ∈ Γ),
      (Algebra.TensorProduct.lmul' k) (Algebra.TensorProduct.map
          (vanishingIdealLift k A Γ h₁) (vanishingIdealLift k A Γ h₂) z) = (g₁ * g₂).ofConv a := by
    intro g₁ g₂ h₁ h₂
    rw [AlgHom.convMul_def]
    have hm : (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
        (Algebra.TensorProduct.map (vanishingIdealLift k A Γ h₁)
          (vanishingIdealLift k A Γ h₂)).toLinearMap ∘ₗ TensorProduct.map mkI mkI =
        (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
          (Algebra.TensorProduct.map g₁.ofConv g₂.ofConv).toLinearMap := by
      apply TensorProduct.ext'
      intro x y
      simp [mkI]
      rfl
    exact LinearMap.congr_fun hm (Coalgebra.comul (R := k) a)
  have hw : TensorProduct.comm k (A ⧸ I) (A ⧸ I) z - z = 0 := by
    let b := Module.Basis.ofVectorSpace k (A ⧸ I)
    apply eq_zero_of_forall_tensorBasisCoord_eq_zero b
    intro i
    apply eq_zero_of_forall_vanishingIdealLift k A Γ
    intro g₁ hg₁
    rw [← basis_coord_evalLeftAlgHom]
    have hev : evalLeftAlgHom (vanishingIdealLift k A Γ hg₁)
        (TensorProduct.comm k (A ⧸ I) (A ⧸ I) z - z) = 0 := by
      apply eq_zero_of_forall_vanishingIdealLift k A Γ
      intro g₂ hg₂
      rw [map_sub, map_sub, hcomp, hcomp, hcommz, hgz g₂ g₁ hg₂ hg₁, hgz g₁ g₂ hg₁ hg₂,
        hΓ g₂ hg₂ g₁ hg₁, sub_self]
    rw [hev, map_zero]
  exact sub_eq_zero.mp hw

end LemmaIBase

section LemmaI

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]

open CommutingCocharacters

variable [IsAlgClosed k]

/-- Two cocharacters whose images commute factor through a common commutative closed subgroup
scheme (the Zariski closure of the group they generate). -/
theorem exists_commutative_subgroup_of_cocharEval_commute
    (c d : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hcd : ∀ s t : kˣ, cocharEval (k := k) c s * cocharEval (k := k) d t =
      cocharEval (k := k) d t * cocharEval (k := k) c s) :
    ∃ (T : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k))) (_ : IsCommMonObj T.carrier)
      (c' d' : Cocharacter k T.carrier), T.cocharacter k c' = c ∧ T.cocharacter k d' = d := by
  let S : Set (WithConv (A →ₐ[k] k)) :=
    Set.range (cocharEval (k := k) c) ∪ Set.range (cocharEval (k := k) d)
  have hS : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x := by
    rintro x (⟨s, rfl⟩ | ⟨s, rfl⟩) y (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · rw [← cocharEval_mul, ← cocharEval_mul, mul_comm]
    · exact hcd s t
    · exact (hcd t s).symm
    · rw [← cocharEval_mul, ← cocharEval_mul, mul_comm]
  let Γ := Subgroup.closure S
  have h1 : Γ ≤ Subgroup.centralizer (S : Set (WithConv (A →ₐ[k] k))) := by
    refine (Subgroup.closure_le _).mpr fun x hx => Subgroup.mem_centralizer_iff.mpr fun y hy => ?_
    exact hS y hy x hx
  have h2 : (S : Set (WithConv (A →ₐ[k] k))) ⊆
      Subgroup.centralizer (Γ : Set (WithConv (A →ₐ[k] k))) := fun x hx =>
    Subgroup.mem_centralizer_iff.mpr fun y hy => (Subgroup.mem_centralizer_iff.mp (h1 hy) x hx).symm
  have h3 : Γ ≤ Subgroup.centralizer (Γ : Set (WithConv (A →ₐ[k] k))) :=
    (Subgroup.closure_le _).mpr h2
  have hΓ : ∀ g ∈ Γ, ∀ h ∈ Γ, g * h = h * g := fun g hg h hh =>
    (Subgroup.mem_centralizer_iff.mp (h3 hh) g hg)
  have _ : (vanishingIdeal k A Γ).IsHopfIdeal k := isHopfIdeal_vanishingIdeal k A Γ
  have _ := isCocomm_quotient_vanishingIdeal Γ hΓ
  have hfac : ∀ e : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)),
      (∀ t : kˣ, cocharEval (k := k) e t ∈ Γ) → CocharFactorsThrough (vanishingIdeal k A Γ) e :=
    fun e he => (cocharFactorsThrough_iff_forall_cocharEval _ e).mpr fun t a ha => ha _ (he t)
  obtain ⟨c', hc'⟩ := exists_cocharacter_of_cocharFactorsThrough (vanishingIdeal k A Γ) c
    (hfac c fun t => Subgroup.subset_closure (Or.inl ⟨t, rfl⟩))
  obtain ⟨d', hd'⟩ := exists_cocharacter_of_cocharFactorsThrough (vanishingIdeal k A Γ) d
    (hfac d fun t => Subgroup.subset_closure (Or.inr ⟨t, rfl⟩))
  refine ⟨ClosedSubgroupScheme.ofHopfIdeal k A (vanishingIdeal k A Γ), ?_, c', d', hc', hd'⟩
  change IsCommMonObj ((Spec ↧(A ⧸ vanishingIdeal k A Γ)).asOver (Spec ↧k))
  infer_instance

end LemmaI

section LemmaIResults

open CommutingCocharacters

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- **Lemma 6.2(i) of Bate–Martin–Röhrle, in its literal form.**  If `λ(s)` and `μ(t)` commute for
all `s, t ∈ kˣ`, then `λ, μ` factor through a commutative closed subgroup scheme `T` (as `c', d'`),
and for all large `m` the cocharacter `ν_m = m c' + d'` (so `ν_m(t) = λ(t)ᵐ μ(t)`) satisfies
`P_{ν_m} = (P_μ ∩ L_λ) R_u(P_λ)`, `L_{ν_m} = L_λ ∩ L_μ` and `P_{ν_m} ≤ P_λ`. -/
theorem exists_dynamicParabolic_nsmul_add_eq_of_commute [Algebra.FiniteType k A]
    (c d : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hcd : ∀ s t : kˣ, cocharEval (k := k) c s * cocharEval (k := k) d t =
      cocharEval (k := k) d t * cocharEval (k := k) c s) :
    ∃ (T : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k))) (_ : IsCommMonObj T.carrier)
      (c' d' : Cocharacter k T.carrier), T.cocharacter k c' = c ∧ T.cocharacter k d' = d ∧
      ∃ m₀ : ℕ, ∀ m ≥ m₀,
        (∀ t : kˣ, cocharEval (k := k) (T.cocharacter k (m • c' + d')) t =
          cocharEval (k := k) c t ^ m * cocharEval (k := k) d t) ∧
        dynamicParabolic k A (T.cocharacter k (m • c' + d')) =
          (dynamicParabolic k A d ⊓ dynamicLevi k A c) ⊔ dynamicUnipotent k A c ∧
        dynamicLevi k A (T.cocharacter k (m • c' + d')) =
          dynamicLevi k A c ⊓ dynamicLevi k A d ∧
        dynamicParabolic k A (T.cocharacter k (m • c' + d')) ≤ dynamicParabolic k A c := by
  obtain ⟨T, hT, c', d', hc, hd⟩ := exists_commutative_subgroup_of_cocharEval_commute c d hcd
  refine ⟨T, hT, c', d', hc, hd, ?_⟩
  subst hc hd
  obtain ⟨m₀, hm₀⟩ := exists_nat_forall_lemma_6_2_i T c' d'
  refine ⟨m₀, fun m hm => ?_⟩
  obtain ⟨_, hL, _, ⟨hPle, _⟩, _, hP⟩ := hm₀ m hm
  refine ⟨fun t => ?_, hP, hL, hPle⟩
  have h := isComb_cocharacter T c' d' m k t
  rwa [cEval_eq_cocharEval, cEval_eq_cocharEval, cEval_eq_cocharEval] at h

/-- Commuting cocharacters `c, d` admit `σ` with `σ(t) = c(t) d(t)`, and for it
`U_σ ∩ P_c ∩ P_d = (L_c ∩ U_d)(U_c ∩ L_d)(U_c ∩ U_d)`. -/
theorem exists_cocharacter_mem_dynamicUnipotent_inf_iff [Algebra.FiniteType k A]
    (c d : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hcd : ∀ s t : kˣ, cocharEval (k := k) c s * cocharEval (k := k) d t =
      cocharEval (k := k) d t * cocharEval (k := k) c s) :
    ∃ σ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)),
      (∀ t : kˣ, cocharEval (k := k) σ t = cocharEval (k := k) c t * cocharEval (k := k) d t) ∧
      ∀ g : Points ((Spec ↧A).asOver (Spec ↧k)) (baseSpec k),
        g ∈ dynamicUnipotent k A σ ⊓ (dynamicParabolic k A c ⊓ dynamicParabolic k A d) ↔
          ∃ a ∈ dynamicLevi k A c ⊓ dynamicUnipotent k A d,
          ∃ b ∈ dynamicUnipotent k A c ⊓ dynamicLevi k A d,
          ∃ v ∈ dynamicUnipotent k A c ⊓ dynamicUnipotent k A d, g = a * b * v := by
  obtain ⟨T, hT, c', d', hc, hd⟩ := exists_commutative_subgroup_of_cocharEval_commute c d hcd
  subst hc hd
  have hσ : ∀ t : kˣ, cocharEval (k := k) (T.cocharacter k (1 • c' + d')) t =
      cocharEval (k := k) (T.cocharacter k c') t * cocharEval (k := k) (T.cocharacter k d') t := by
    intro t
    have h := isComb_cocharacter T c' d' 1 k t
    rwa [cEval_eq_cocharEval, cEval_eq_cocharEval, cEval_eq_cocharEval, pow_one] at h
  exact ⟨_, hσ, mem_dynamicUnipotent_inf_iff (cocharsCommute_cocharacter T c' d') hσ⟩

/-- **Lemma 6.2(ii), the reverse direction**: `P_μ(L_λ) R_u(P_λ)`, for `μ ∈ Y(L_λ)`, is an
R-parabolic subgroup contained in `P_λ`.  Here `μ(t) ∈ L_λ` commutes with `λ(s)`, so Lemma
6.2(i) applies. -/
theorem isRParabolic_of_exists_cocharacter_levi [Algebra.FiniteType k A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (d : Cocharacter k (dynamicLeviScheme k A c).carrier)
    (Q : Subgroup (Points ((Spec ↧A).asOver (Spec ↧k)) (baseSpec k)))
    (hQ : Q = (dynamicParabolic k A ((dynamicLeviScheme k A c).cocharacter k d) ⊓
              dynamicLevi k A c) ⊔ dynamicUnipotent k A c) :
    IsRParabolic k A Q ∧ Q ≤ dynamicParabolic k A c := by
  have hcd : ∀ s t : kˣ, cocharEval (k := k) c s *
      cocharEval (k := k) ((dynamicLeviScheme k A c).cocharacter k d) t =
      cocharEval (k := k) ((dynamicLeviScheme k A c).cocharacter k d) t *
        cocharEval (k := k) c s := by
    intro s t
    have h := mapMulEquiv_cocharEval_mem (dynamicLeviScheme k A c) d t
    rw [dynamicLeviScheme_pointsSubgroup] at h
    exact (killsIdeal_dynamicLeviIdeal_iff_commute c _).mp ((killsIdeal_levi_iff_mem c _).mpr h) s
  obtain ⟨T, hT, c', d', hc, hd, m₀, hm₀⟩ := exists_dynamicParabolic_nsmul_add_eq_of_commute c _ hcd
  obtain ⟨_, hP, _, hle⟩ := hm₀ m₀ le_rfl
  exact ⟨⟨_, hQ.trans hP.symm⟩, hQ ▸ hP ▸ hle⟩

end LemmaIResults

end BMR
end GroupScheme
end AlgebraicGeometry
