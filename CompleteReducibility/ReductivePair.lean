import AlgGroups.Structure.Transporter.Main
import AlgGroups.Structure.Dynamic.CommutingCocharacters
import CompleteReducibility.LeviConjugacyCR
import CompleteReducibility.UnipotentConjugacy
import AlgGroups.Structure.SubgroupClass
import AlgGroups.Structure.RootSubgroups.Basic
import AlgGroups.Structure.Lie.Cochar
import AlgGroups.Structure.Regular
import AlgGroups.Structure.UnipotentRadicalParabolic

/-!
# Reductive pairs: conjugacy into the limit image, and `G`-cr implies `H`-cr

Let `G = Spec A` over `k = k̄`, `λ` a cocharacter of `G`, `Q = U_G(λ)` (ideal `I_Q`), and
`H = Spec (A ⧸ I_H)` a reduced closed subgroup with `λ ∈ Y(H)`, so `R = U_H(λ)` has ideal
`I_H ⊔ I_Q`. For a subgroup `X ≤ P_λ(k)`, `c_λ(X)` (`limitImage`) is its image under the limit map
`c_λ : P_λ → L_λ`, `x ↦ lim_{t→0} λ(t) x λ(t)⁻¹`.

## Main results

* `exists_conj_eq_limitImage_of_dim_eq`: if `X ≤ P_λ(k) ∩ H(k)` is `G`-completely reducible,
  `J = c_λ(X)`, `Lie R` has a `J`-stable complement in `Lie Q`, and `dim Q^J = dim Lie(Q)^J`, then
  `r X r⁻¹ = J` for some `r ∈ R(k)`.
* `UnipotentFixedDimEqLieFixed k A`: the statement `dim Q^J = dim Lie(Q)^J` for all `λ` and
  `G`-completely reducible `J ≤ L_λ`, as a named proposition. It is
  only ever a hypothesis, never an axiom.
* `exists_conj_eq_limitImage_of_unipotentFixedDimEqLieFixed`: the previous result with the
  dimension hypothesis supplied by `UnipotentFixedDimEqLieFixed`.
* `IsReductivePair`: `Lie H` has an `Ad(H)`-stable complement in `Lie G` (Richardson;
  Bate–Martin–Röhrle).
* `UnipotentFixedDimEqLieFixedOn k A 𝒞`: the same statement for `J` in a class `𝒞` of subgroups,
  with no reductivity or connectedness built in.
* `isGCompletelyReducible_of_isReductivePair_of_unipotentFixedDimEqLieFixedOn`: for a reductive
  pair and a conjugation-invariant class `𝒞` satisfying `UnipotentFixedDimEqLieFixedOn`,
  `G`-complete reducibility of `X ≤ H(k)` in `𝒞` implies `H`-complete reducibility, in any
  characteristic.
* `isGCompletelyReducible_of_isReductivePair`: for a reductive pair, `G`-complete reducibility of
  `X ≤ H(k)` implies `H`-complete reducibility, given `UnipotentFixedDimEqLieFixed`.

The last step of both is `isGCompletelyReducible_quotient_of_forall_conj_eq_limitImage`
(`CompleteReducibility.UnipotentConjugacy`), where `c_λ(X)` (`limitImage`) is also defined.

In the proof the quotient `Q/R` is replaced by the
transporter `Z = {u ∈ Q : u⁻¹ j u j⁻¹ ∈ R ∀ j ∈ J}` (`exists_unipotent_mul_eq_of_killsIdeal_transporterIdeal`
in `AlgGroups.Structure.Transporter.Main`): the `J`-fixed points of `Q/R` are `Z/R`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry

namespace GroupScheme

/-! ### `G`-complete reducibility gives a unipotent conjugator -/

section Conjugator

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))

/-- For `G` reductive and `X ≤ P_λ(k)` `G`-completely reducible there is `u ∈ U_λ(k)` with
`u x u⁻¹ = c_λ(x)` for every `x ∈ X`. -/
lemma exists_uniSubgroup_conj_eq_limitMapPoints (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    {X : Subgroup (WithConv (A →ₐ[k] k))} (hXP : X ≤ parSubgroup k k c)
    (hX : IsGCompletelyReducible k A
      (X.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) :
    ∃ u ∈ uniSubgroup k k c, ∀ (x : WithConv (A →ₐ[k] k)) (hx : x ∈ X),
      limitMapPoints c ⟨x, hXP hx⟩ = u * x * u⁻¹ := by
  set φ := Spec.mapMulEquiv (R := k) (S := A) (T := k)
  have hrel := (isRelativelyGCompletelyReducible_top_iff (R := k) (A := A)).2 hX
  have hU := (isRelativelyGCompletelyReducible_iff_unipotentConjCondition_of_isReductive hred
    (ClosedSubgroupScheme.top _) _).1 hrel
  have hc : (ClosedSubgroupScheme.top ((Spec ↧A).asOver (Spec ↧k))).cocharacter k c = c :=
    Cocharacter.ext k (Category.comp_id c.hom)
  have hXP' : X.map φ.toMonoidHom ≤ dynamicParabolic k A c := by
    rintro _ ⟨x, hx, rfl⟩
    exact (mem_dynamicParabolic_mapMulEquiv_iff k A c x).2 (hXP hx)
  obtain ⟨u', ⟨hu', -⟩, hL⟩ := hU _ ⟨c, rfl⟩ (by rw [hc]; exact hXP')
  rw [hc] at hu' hL
  refine ⟨φ.symm (u'⁻¹), ?_, fun x hx => ?_⟩
  · rw [← mem_dynamicUnipotent_mapMulEquiv_iff, MulEquiv.apply_symm_apply]
    exact inv_mem hu'
  · have hxL := hL ⟨x, hx, rfl⟩
    have hp : φ x ∈ dynamicParabolic k A c := hXP' ⟨x, hx, rfl⟩
    have h := (mem_dynamicLevi_conj_unipotent_iff_limitMap_eq k A c hp hu').1 hxL
    apply φ.injective
    rw [mapMulEquiv_limitMapPoints]
    change limitMap k A c ⟨φ x, hp⟩ = _
    rw [h, map_mul, map_mul]
    simp only [map_inv, MulEquiv.apply_symm_apply, inv_inv]

end Conjugator

/-! ### Conjugacy into the limit image -/

section LimitImage

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))

omit [IsAlgClosed k] in
/-- `U_λ(k)` is normalised by `P_λ(k)`. -/
lemma conj_mem_uniSubgroup_of_mem_parSubgroup {x u : WithConv (A →ₐ[k] k)}
    (hx : x ∈ parSubgroup k k c) (hu : u ∈ uniSubgroup k k c) :
    x * u * x⁻¹ ∈ uniSubgroup k k c := by
  rw [← mem_dynamicUnipotent_mapMulEquiv_iff, map_mul, map_mul, map_inv]
  have hx' := (mem_dynamicParabolic_mapMulEquiv_iff k A c x).2 hx
  have hu' := (mem_dynamicUnipotent_mapMulEquiv_iff k A c u).2 hu
  obtain ⟨hup, hul⟩ := (mem_dynamicUnipotent_iff k A c _).1 hu'
  refine (mem_dynamicUnipotent_iff k A c _).2 ⟨mul_mem (mul_mem hx' hup) (inv_mem hx'), ?_⟩
  have h : (⟨_, mul_mem (mul_mem hx' hup) (inv_mem hx')⟩ : dynamicParabolic k A c) =
      ⟨_, hx'⟩ * ⟨_, hup⟩ * (⟨_, hx'⟩ : dynamicParabolic k A c)⁻¹ := rfl
  rw [h, map_mul, map_mul, map_inv, hul, mul_one, mul_inv_cancel]

variable [Algebra.FiniteType k A]

local notation "I_Q" => dynamicUnipotentIdeal k A c

/-- **Conjugacy into the limit image**. Let `G = Spec A` be reductive over
`k = k̄`, `λ` a cocharacter, `Q = U_G(λ)`, `H = Spec (A ⧸ I_H)` a reduced closed subgroup with
`λ ∈ Y(H)`, and `R = U_H(λ)` (ideal `I_H ⊔ I_Q`). Let `X ≤ P_λ(k) ∩ H(k)` be `G`-completely
reducible and `J = c_λ(X)` (`limitImage`). Suppose that `Lie R` has a `J`-stable complement `V`
in `Lie Q`, and that `dim Q^J = dim Lie(Q)^J`. Then `X` is `R(k)`-conjugate to `J`.

Only `J`-stability of the complement is used. `G` reductive is used for conjugacy of R-Levi
subgroups. `Q^J` is the reduced centraliser; its dimension is that of `Q ∩ C_G(J)`
(`algDim (A ⧸ (I_Q ⊔ centralizerPtsIdeal J))`). `H` need not be reductive. -/
theorem exists_conj_eq_limitImage_of_dim_eq (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (I_H : Ideal A) [I_H.IsHopfIdeal k] [_root_.IsReduced (A ⧸ I_H)]
    (hc : CocharFactorsThrough I_H c)
    (X : Subgroup (WithConv (A →ₐ[k] k))) (hXP : X ≤ parSubgroup k k c)
    (hXH : ∀ x ∈ X, KillsIdeal k A I_H x)
    (hX : IsGCompletelyReducible k A
      (X.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom))
    (V : Submodule k (PointDerivation k A))
    (hVR : V ⊓ pointDerivationKill (k := k) (I_H ⊔ I_Q) = ⊥)
    (hVQ : V ⊔ pointDerivationKill (k := k) (I_H ⊔ I_Q) = pointDerivationKill (k := k) I_Q)
    (hVJ : ∀ j ∈ limitImage c X, ∀ D ∈ V, Ad j D ∈ V)
    (hdim : algDim (A ⧸ (I_Q ⊔ centralizerPtsIdeal (limitImage c X))) =
      Module.finrank k (lieFixed (limitImage c X) ⊓ pointDerivationKill (k := k) I_Q :
        Submodule k (PointDerivation k A))) :
    ∃ r : WithConv (A →ₐ[k] k), KillsIdeal k A (I_H ⊔ I_Q) r ∧
      conjSubgroup r X = limitImage c X := by
  obtain ⟨u, huQ, hu⟩ := exists_uniSubgroup_conj_eq_limitMapPoints c hred hXP hX
  set J := limitImage c X with hJdef
  have hJ : ∀ j, j ∈ J ↔ ∃ x ∈ X, u * x * u⁻¹ = j := fun j => by
    rw [hJdef, mem_limitImage_iff c hXP]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, (hu x hx).symm⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, hu x hx⟩
  have hJL : J ≤ leviSubgroup k k c := limitImage_le_leviSubgroup c X
  have hJH : ∀ j ∈ J, KillsIdeal k A I_H j := fun j hj => by
    obtain ⟨x, hx, rfl⟩ := (mem_limitImage_iff c hXP j).1 hj
    exact killsIdeal_limitMapPoints c I_H hc _ (hXH x hx)
  -- `u` lies in the transporter `Z`: `J` fixes the coset `uR`
  have hZ : KillsIdeal k A (transporterIdeal I_Q (I_H ⊔ I_Q) (J : Set (WithConv (A →ₐ[k] k)))) u := by
    rw [killsIdeal_transporterIdeal_iff]
    refine ⟨(killsIdeal_unipotent_iff k u).2 huQ, fun j hj => ?_⟩
    rw [ptT_self]
    obtain ⟨x, hx, rfl⟩ := (hJ j).1 hj
    have he : u⁻¹ * (u * x * u⁻¹) * u * (u * x * u⁻¹)⁻¹ = x * (u * x * u⁻¹)⁻¹ := by group
    rw [he]
    refine (killsIdeal_sup_iff I_H I_Q _).2 ⟨?_, ?_⟩
    · have hj' := hJH _ hj
      exact (mem_killSubgroup_iff I_H _).1 ((killSubgroup I_H).mul_mem
        ((mem_killSubgroup_iff I_H _).2 (hXH x hx))
        ((killSubgroup I_H).inv_mem ((mem_killSubgroup_iff I_H _).2 hj')))
    · have he' : x * (u * x * u⁻¹)⁻¹ = x * u * x⁻¹ * u⁻¹ := by group
      rw [he', killsIdeal_unipotent_iff k]
      exact mul_mem (conj_mem_uniSubgroup_of_mem_parSubgroup c (hXP hx) huQ) (inv_mem huQ)
  -- `u = g r` with `g ∈ (Q^J)(k)`, `r ∈ R(k)`
  obtain ⟨g, r, hg, hr, hgr⟩ := exists_unipotent_mul_eq_of_killsIdeal_transporterIdeal c I_H hc J hJL hJH
    V hVR hVQ hVJ hdim u hZ
  have hgC : g ∈ Subgroup.centralizer (J : Set (WithConv (A →ₐ[k] k))) :=
    (forall_ofConv_centralizerPtsIdeal_iff J g).1 fun a ha =>
      hg a (Ideal.mem_sup_left (Ideal.le_radical ha))
  have hkey : ∀ x ∈ X, r * x * r⁻¹ = u * x * u⁻¹ := fun x hx => by
    have hcomm : u * x * u⁻¹ * g = g * (u * x * u⁻¹) :=
      Subgroup.mem_centralizer_iff.1 hgC _ ((hJ _).2 ⟨x, hx, rfl⟩)
    calc r * x * r⁻¹ = g⁻¹ * (u * x * u⁻¹ * g) := by rw [hgr]; group
      _ = u * x * u⁻¹ := by rw [hcomm, ← mul_assoc, inv_mul_cancel, one_mul]
  refine ⟨r, hr, ?_⟩
  ext y
  rw [hJ y]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (hkey x hx).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, by simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulAut.conj_apply,
      hkey x hx]⟩

end LimitImage

/-! ### The dimension hypothesis as a named statement -/

section FixedDim

/-- **Fixed points of the unipotent radical** (a hypothesis; it can fail in characteristic `2`, see below): for `G = Spec A` reductive
(possibly disconnected) over `k = k̄`, every cocharacter `λ`, and every `G`-completely reducible
`J ≤ L_λ(k)`, `dim Q^J = dim Lie(Q)^J` where `Q = U_G(λ)`.
`Q^J` is the reduced centraliser; its dimension is `algDim (A ⧸ (I_Q ⊔ centralizerPtsIdeal J))`.

By `isGCompletelyReducible_of_isReductivePair` it fails for the group of type `G₂` in characteristic `2` of
`GCRFiniteNotCRInReductivePairG2`. Do not assume it for every group without excluding characteristic `2`. -/
def UnipotentFixedDimEqLieFixed (k : Type u) [Field k] [IsAlgClosed k] (A : Type u) [CommRing A]
    [HopfAlgebra k A] [Algebra.FiniteType k A] : Prop :=
  IsReductive k ((Spec ↧A).asOver (Spec ↧k)) →
    ∀ (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (J : Subgroup (WithConv (A →ₐ[k] k))),
      J ≤ leviSubgroup k k c →
      IsGCompletelyReducible k A (J.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) →
      algDim (A ⧸ (dynamicUnipotentIdeal k A c ⊔ centralizerPtsIdeal J)) =
        Module.finrank k (lieFixed J ⊓ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c) :
          Submodule k (PointDerivation k A))

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))

omit [IsAlgClosed k] in
lemma map_conjSubgroup_mapMulEquiv (u : WithConv (A →ₐ[k] k)) (X : Subgroup (WithConv (A →ₐ[k] k))) :
    (conjSubgroup u X).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom =
      conjSubgroup (Spec.mapMulEquiv u) (X.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
  rw [conjSubgroup, conjSubgroup, Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  simp [MulAut.conj_apply, map_mul, map_inv]

/-- For `X ≤ P_λ(k)` `G`-completely reducible in reductive `G`, `c_λ(X) = u X u⁻¹` with
`u ∈ U_λ(k)`. -/
lemma exists_uniSubgroup_conjSubgroup_eq_limitImage
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    {X : Subgroup (WithConv (A →ₐ[k] k))} (hXP : X ≤ parSubgroup k k c)
    (hX : IsGCompletelyReducible k A
      (X.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) :
    ∃ u ∈ uniSubgroup k k c, conjSubgroup u X = limitImage c X := by
  obtain ⟨u, huQ, hu⟩ := exists_uniSubgroup_conj_eq_limitMapPoints c hred hXP hX
  refine ⟨u, huQ, ?_⟩
  ext j
  rw [mem_limitImage_iff c hXP, conjSubgroup, Subgroup.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, by rw [hu x hx]; simp [MulAut.conj_apply]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, by rw [hu x hx]; simp [MulAut.conj_apply]⟩

/-- For `X ≤ P_λ(k)` `G`-completely reducible in reductive `G`, `c_λ(X)` is `G`-completely
reducible. -/
lemma isGCompletelyReducible_limitImage (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    {X : Subgroup (WithConv (A →ₐ[k] k))} (hXP : X ≤ parSubgroup k k c)
    (hX : IsGCompletelyReducible k A
      (X.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) :
    IsGCompletelyReducible k A
      ((limitImage c X).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
  obtain ⟨u, -, hJ⟩ := exists_uniSubgroup_conjSubgroup_eq_limitImage c hred hXP hX
  rw [← hJ, map_conjSubgroup_mapMulEquiv]
  exact (isGCompletelyReducible_conj_iff k A _ _).2 hX

variable [Algebra.FiniteType k A]

/-- **Conjugacy into the limit image, with the dimension hypothesis from
`UnipotentFixedDimEqLieFixed`**. For `G`
reductive (possibly disconnected), the dimension hypothesis of `exists_conj_eq_limitImage_of_dim_eq` follows
from `UnipotentFixedDimEqLieFixed k A`. Same deviations as there. -/
theorem exists_conj_eq_limitImage_of_unipotentFixedDimEqLieFixed
    (h : UnipotentFixedDimEqLieFixed k A)
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (I_H : Ideal A) [I_H.IsHopfIdeal k] [_root_.IsReduced (A ⧸ I_H)]
    (hc : CocharFactorsThrough I_H c)
    (X : Subgroup (WithConv (A →ₐ[k] k))) (hXP : X ≤ parSubgroup k k c)
    (hXH : ∀ x ∈ X, KillsIdeal k A I_H x)
    (hX : IsGCompletelyReducible k A
      (X.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom))
    (V : Submodule k (PointDerivation k A))
    (hVR : V ⊓ pointDerivationKill (k := k) (I_H ⊔ dynamicUnipotentIdeal k A c) = ⊥)
    (hVQ : V ⊔ pointDerivationKill (k := k) (I_H ⊔ dynamicUnipotentIdeal k A c) =
      pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c))
    (hVJ : ∀ j ∈ limitImage c X, ∀ D ∈ V, Ad j D ∈ V) :
    ∃ r : WithConv (A →ₐ[k] k), KillsIdeal k A (I_H ⊔ dynamicUnipotentIdeal k A c) r ∧
      conjSubgroup r X = limitImage c X :=
  exists_conj_eq_limitImage_of_dim_eq c hred I_H hc X hXP hXH hX V hVR hVQ hVJ
    (h hred c _ (limitImage_le_leviSubgroup c X) (isGCompletelyReducible_limitImage c hred hXP hX))

end FixedDim

/-! ### Reductive pairs and graded complements -/

section Pair

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

/-- `(G, H)` is a **reductive pair**: `Lie H` has an `Ad(H(k))`-stable
complement in `Lie G`. Here `H = Spec (A ⧸ I_H)`, `Lie H = pointDerivationKill I_H`. Reductivity
of `H` is a separate hypothesis where needed. -/
def IsReductivePair (I_H : Ideal A) : Prop :=
  ∃ V : Submodule k (PointDerivation k A), IsCompl V (pointDerivationKill (k := k) I_H) ∧
    ∀ h : WithConv (A →ₐ[k] k), KillsIdeal k A I_H h → ∀ D ∈ V, Ad h D ∈ V

variable [IsAlgClosed k] [Algebra.FiniteType k A] [_root_.IsReduced A]
  (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))

/-- `Ad(λ(s))` acts on the `λ`-weight-`m` space by `s ^ m`. -/
lemma pdWeightProj_Ad_cocharEval (s : kˣ) (m : ℤ) (D : PointDerivation k A) :
    pdWeightProj c m (Ad (cocharEval (k := k) c s) D) = (s : k) ^ m • pdWeightProj c m D := by
  ext a
  rw [pdWeightProj_apply, Ad_apply, conjAlgEquiv_cocharEval_dynCoeff, map_smul,
    PointDerivation.smul_apply, pdWeightProj_apply, smul_eq_mul]

/-- A subspace of `Lie G` stable under `Ad(λ(s))` for all `s ∈ kˣ` is the sum of its
`λ`-weight components. -/
lemma pdWeightProj_mem_of_forall_Ad_cocharEval_mem (V : Submodule k (PointDerivation k A))
    (hV : ∀ s : kˣ, ∀ D ∈ V, Ad (cocharEval (k := k) c s) D ∈ V) (m : ℤ) {D : PointDerivation k A}
    (hD : D ∈ V) : pdWeightProj c m D ∈ V := by
  classical
  obtain ⟨S, hS⟩ := exists_finset_pdWeightProj_eq_zero (k := k) (A := A) c
  by_cases hm : m ∈ S
  swap
  · rw [hS D m hm]; exact V.zero_mem
  rw [← Submodule.Quotient.mk_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  intro φ
  set f : GmHopf k := ∑ n ∈ S, AddMonoidAlgebra.single n (φ (V.mkQ (pdWeightProj c n D)))
  have hf : f = 0 := eq_zero_of_forall_laurentEvalT_eq_zero f fun s => by
    have hAd : Ad (cocharEval (k := k) c s) D = ∑ n ∈ S, (s : k) ^ n • pdWeightProj c n D := by
      conv_lhs => rw [← pdWeightProj_sum c hS (Ad (cocharEval (k := k) c s) D)]
      exact Finset.sum_congr rfl fun n _ => pdWeightProj_Ad_cocharEval c s n D
    have h0 : φ (V.mkQ (Ad (cocharEval (k := k) c s) D)) = 0 := by
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero V).2 (hV s D hD), map_zero]
    rw [hAd, map_sum, map_sum] at h0
    simp only [f, map_sum, laurentEvalT_single, map_smul, smul_eq_mul] at h0 ⊢
    exact h0
  have hcoeff := congrArg (coeffLM k m) hf
  simp only [f, map_sum, map_zero] at hcoeff
  rw [Finset.sum_eq_single m (fun n _ hn => coeffLM_single_of_ne hn _) (fun h => absurd hm h),
    coeffLM_single_same] at hcoeff
  exact hcoeff

omit [IsAlgClosed k] [Algebra.FiniteType k A] [_root_.IsReduced A] in
/-- `Lie H` is graded by the weights of `λ ∈ Y(H)`. -/
lemma pdWeightProj_mem_pointDerivationKill (I_H : Ideal A) [I_H.IsHopfIdeal k]
    (hc : CocharFactorsThrough I_H c) (m : ℤ) {D : PointDerivation k A}
    (hD : D ∈ pointDerivationKill (k := k) I_H) : pdWeightProj c m D ∈ pointDerivationKill (k := k) I_H :=
  fun a ha => by rw [pdWeightProj_apply]; exact hD _ (dynStable_of_cocharFactorsThrough I_H hc m a ha)

/-- **A complement to `Lie H` gives a complement in `Lie Q`.** If `V` is an `Ad(H(k))`-stable complement to `Lie H`
in `Lie G` and `λ ∈ Y(H)`, then `V ∩ Lie Q` (the positive `λ`-weight part of `V`) is a complement
to `Lie R = Lie H ∩ Lie Q` in `Lie Q`, stable under `Ad(H(k) ∩ L_λ(k))`. -/
theorem isCompl_inf_lie_dynamicUnipotent (I_H : Ideal A) [I_H.IsHopfIdeal k]
    (hc : CocharFactorsThrough I_H c) (V : Submodule k (PointDerivation k A))
    (hVc : IsCompl V (pointDerivationKill (k := k) I_H))
    (hVH : ∀ h : WithConv (A →ₐ[k] k), KillsIdeal k A I_H h → ∀ D ∈ V, Ad h D ∈ V) :
    (V ⊓ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c)) ⊓
        pointDerivationKill (k := k) (I_H ⊔ dynamicUnipotentIdeal k A c) = ⊥ ∧
      (V ⊓ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c)) ⊔
        pointDerivationKill (k := k) (I_H ⊔ dynamicUnipotentIdeal k A c) =
        pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c) ∧
      ∀ j : WithConv (A →ₐ[k] k), KillsIdeal k A I_H j → j ∈ leviSubgroup k k c →
        ∀ D ∈ V ⊓ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c),
          Ad j D ∈ V ⊓ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c) := by
  classical
  set LQ := pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c)
  set LH := pointDerivationKill (k := k) I_H
  rw [pointDerivationKill_sup]
  have hVgr : ∀ m, ∀ D ∈ V, pdWeightProj c m D ∈ V :=
    pdWeightProj_mem_of_forall_Ad_cocharEval_mem c V fun s D hD =>
      hVH _ (fun a ha => cocharEval_ofConv_eq_zero I_H hc s a ha) D hD
  obtain ⟨S, hS⟩ := exists_finset_pdWeightProj_eq_zero (k := k) (A := A) c
  -- the projection to positive weights
  set P : PointDerivation k A →ₗ[k] PointDerivation k A :=
    ∑ n ∈ S.filter (0 < ·), pdWeightProj c n
  have hPapp : ∀ D, P D = ∑ n ∈ S.filter (0 < ·), pdWeightProj c n D := fun D => by
    rw [LinearMap.sum_apply]
  have hPQ : ∀ D, P D ∈ LQ := fun D => by
    rw [mem_pointDerivationKill_dynamicUnipotent_iff]
    intro m hm
    rw [hPapp, pdWeightProj_sum_apply]
    exact ite_eq_right fun hmem => absurd (Finset.mem_filter.mp hmem).2 (by omega)
  have hPid : ∀ D ∈ LQ, P D = D := fun D hD => by
    rw [mem_pointDerivationKill_dynamicUnipotent_iff] at hD
    rw [hPapp]
    conv_rhs => rw [← pdWeightProj_sum c hS D]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs with hn
    · rfl
    · exact (hD n (not_lt.mp hn)).symm
  have hPmem : ∀ (W : Submodule k (PointDerivation k A)), (∀ m, ∀ D ∈ W, pdWeightProj c m D ∈ W) →
      ∀ D ∈ W, P D ∈ W := fun W hW D hD => by
    rw [hPapp]; exact W.sum_mem fun n _ => hW n D hD
  refine ⟨?_, ?_, ?_⟩
  · rw [eq_bot_iff]
    rintro D ⟨⟨hV, -⟩, hH, -⟩
    exact hVc.disjoint.le_bot ⟨hV, hH⟩
  · apply le_antisymm
    · exact sup_le inf_le_right (inf_le_right)
    · intro D hD
      have htop : D ∈ V ⊔ LH := by rw [hVc.sup_eq_top]; trivial
      obtain ⟨v, hv, h, hh, rfl⟩ := Submodule.mem_sup.1 htop
      rw [← hPid _ hD, map_add]
      exact Submodule.add_mem_sup ⟨hPmem V hVgr v hv, hPQ v⟩
        ⟨hPmem LH (fun m D hD => pdWeightProj_mem_pointDerivationKill c I_H hc m hD) h hh, hPQ h⟩
  · rintro j hjH hjL D ⟨hDV, hDQ⟩
    exact ⟨hVH j hjH D hDV, Ad_mem_pointDerivationKill_dynamicUnipotent hjL hDQ⟩

end Pair

/-! ### `G`-complete reducibility implies `H`-complete reducibility for a reductive pair -/

section ReductivePairCR

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A] (I_H : Ideal A) [I_H.IsHopfIdeal k]

variable [IsAlgClosed k] [Algebra.FiniteType k A]

local notation "pull" => kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I_H)

variable (k A) in
/-- **Fixed points of the unipotent radical, for a class of subgroups** (a hypothesis, which can fail in characteristic `2`): for
`G = Spec A` over `k = k̄`, every cocharacter `λ`, and every `G`-completely reducible `J ≤ L_λ(k)`
in the class `𝒞`, `dim Q^J = dim Lie(Q)^J` where `Q = U_G(λ)`. For `𝒞` all subgroups and `G` reductive it is
`UnipotentFixedDimEqLieFixed` (`unipotentFixedDimEqLieFixedOn_of_unipotentFixedDimEqLieFixed`).
`Q^J` is the reduced centraliser, of dimension `algDim (A ⧸ (I_Q ⊔ centralizerPtsIdeal J))`. -/
def UnipotentFixedDimEqLieFixedOn (𝒞 : Subgroup (WithConv (A →ₐ[k] k)) → Prop) : Prop :=
  ∀ (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (J : Subgroup (WithConv (A →ₐ[k] k))),
    J ≤ leviSubgroup k k c →
    IsGCompletelyReducible k A (J.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) →
    𝒞 J →
    algDim (A ⧸ (dynamicUnipotentIdeal k A c ⊔ centralizerPtsIdeal J)) =
      Module.finrank k (lieFixed J ⊓ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c) :
        Submodule k (PointDerivation k A))

/-- `UnipotentFixedDimEqLieFixed` gives `UnipotentFixedDimEqLieFixedOn` for every class. -/
lemma unipotentFixedDimEqLieFixedOn_of_unipotentFixedDimEqLieFixed
    (h : UnipotentFixedDimEqLieFixed k A) (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (𝒞 : Subgroup (WithConv (A →ₐ[k] k)) → Prop) : UnipotentFixedDimEqLieFixedOn k A 𝒞 :=
  fun c J hJ hJcr _ => h hred c J hJ hJcr

/-- **`G`-complete reducibility passes to a reductive pair, for a class of subgroups**. Let `G = Spec A` be reductive over `k = k̄`, `𝒞` a
class of subgroups of `G(k)` closed under conjugation, satisfying `UnipotentFixedDimEqLieFixedOn`,
and `H = Spec (A ⧸ I_H)` a reduced closed subgroup such that `(G, H)` is a reductive pair. Then
every `X ≤ H(k)` whose image in `G(k)` lies in `𝒞` and is `G`-completely reducible is
`H`-completely reducible.

No hypothesis on the characteristic, on connectedness of `G`, or on reductivity of `H`. -/
theorem isGCompletelyReducible_of_isReductivePair_of_unipotentFixedDimEqLieFixedOn
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    {𝒞 : Subgroup (WithConv (A →ₐ[k] k)) → Prop} (h𝒞 : IsConjInvariant 𝒞)
    (hfix : UnipotentFixedDimEqLieFixedOn k A 𝒞)
    [_root_.IsReduced (A ⧸ I_H)] (hpair : IsReductivePair (k := k) I_H)
    (X : Subgroup (WithConv ((A ⧸ I_H) →ₐ[k] k))) (hXC : 𝒞 (X.map pull))
    (hX : IsGCompletelyReducible k A
      ((X.map pull).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) :
    IsGCompletelyReducible k (A ⧸ I_H)
      (X.map (Spec.mapMulEquiv (R := k) (S := A ⧸ I_H) (T := k)).toMonoidHom) := by
  apply isGCompletelyReducible_quotient_of_forall_conj_eq_limitImage
  intro c hc hXGP
  have hXGH : ∀ x ∈ X.map pull, KillsIdeal k A I_H x := by
    rintro _ ⟨y, -, rfl⟩ a ha
    change y.ofConv (Ideal.Quotient.mk I_H a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]
  -- (a) `J = c_λ(X)` is `Q`-conjugate to `X`, so is `G`-cr and in `𝒞`
  obtain ⟨u, -, hu⟩ := exists_uniSubgroup_conjSubgroup_eq_limitImage c hred hXGP hX
  have hdim := hfix c _ (limitImage_le_leviSubgroup c _)
    (isGCompletelyReducible_limitImage c hred hXGP hX) (hu ▸ h𝒞 u _ hXC)
  -- (b) positive weights in an `H`-stable complement to `Lie H`
  have _ := isReduced_of_isReductive hred
  obtain ⟨V, hVc, hVH⟩ := hpair
  obtain ⟨hVR, hVQ, hVJ⟩ := isCompl_inf_lie_dynamicUnipotent c I_H hc V hVc hVH
  exact exists_conj_eq_limitImage_of_dim_eq c hred I_H hc _ hXGP hXGH hX _ hVR hVQ
    (fun j hj => by
      obtain ⟨x, hx, rfl⟩ := (mem_limitImage_iff c hXGP j).1 hj
      exact hVJ _ (killsIdeal_limitMapPoints c I_H hc _ (hXGH x hx))
        (limitMapPoints_mem_leviSubgroup c _)) hdim

/-- **`G`-completely reducible subgroups of a reductive pair are `H`-completely reducible**, assuming `UnipotentFixedDimEqLieFixed k A`. Let `G` be
reductive (possibly disconnected) over `k = k̄`, and `H = Spec (A ⧸ I_H)` a reduced closed subgroup such that
`(G, H)` is a reductive pair. Then every subgroup `X ≤ H(k)` that is `G`-completely reducible is
`H`-completely reducible.

`G`-complete reducibility of `X` is that of its image in `G(k)` (under `H(k) ↪ G(k)`);
`H`-complete reducibility is complete reducibility in the ambient group `H`.
Reductivity of `H` is not needed. -/
theorem isGCompletelyReducible_of_isReductivePair (h : UnipotentFixedDimEqLieFixed k A)
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    [_root_.IsReduced (A ⧸ I_H)] (hpair : IsReductivePair (k := k) I_H)
    (X : Subgroup (WithConv ((A ⧸ I_H) →ₐ[k] k)))
    (hX : IsGCompletelyReducible k A
      ((X.map (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I_H))).map
        (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) :
    IsGCompletelyReducible k (A ⧸ I_H)
      (X.map (Spec.mapMulEquiv (R := k) (S := A ⧸ I_H) (T := k)).toMonoidHom) :=
  isGCompletelyReducible_of_isReductivePair_of_unipotentFixedDimEqLieFixedOn I_H hred
    isConjInvariant_true
    (unipotentFixedDimEqLieFixedOn_of_unipotentFixedDimEqLieFixed h hred _) hpair X trivial hX

end ReductivePairCR

end GroupScheme

end AlgebraicGeometry
