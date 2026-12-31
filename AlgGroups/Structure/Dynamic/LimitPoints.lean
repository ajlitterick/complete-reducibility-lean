/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Dynamic.DynamicCell
import AlgGroups.Structure.Transporter.Main
import AlgGroups.Structure.CentreQuotient.Basic
import AlgGroups.Structure.RootSubgroups.WeylConj

/-! # Limits, parabolics and Levi subgroups on geometric points -/

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

/-! ### The limit map on `k`-points of `P_λ` -/

section LimitConv

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  (c : Cocharacter k (Spec[k] A))

/-- `P_λ(k)` in the `WithConv` model, mapped into the points model. -/
noncomputable def parToDynamicParabolic : parSubgroup k k c →* dynamicParabolic k A c :=
  ((Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom.comp
    (parSubgroup k k c).subtype).codRestrict _
    (fun g => (mem_dynamicParabolic_mapMulEquiv_iff k A c g.1).2 g.2)

/-- The limit map `c_λ : P_λ(k) → L_λ(k)`, `x ↦ lim_{t→0} λ(t) x λ(t)⁻¹`, on `WithConv` points. -/
noncomputable def limitMapPoints : parSubgroup k k c →* WithConv (A →ₐ[k] k) :=
  (Spec.mapMulEquiv (R := k) (S := A) (T := k)).symm.toMonoidHom.comp
    ((limitMap k A c).comp (parToDynamicParabolic c))

lemma mapMulEquiv_limitMapPoints (g : parSubgroup k k c) :
    Spec.mapMulEquiv (limitMapPoints c g) =
      limitMap k A c ⟨Spec.mapMulEquiv g.1,
        (mem_dynamicParabolic_mapMulEquiv_iff k A c g.1).2 g.2⟩ := by
  simp only [limitMapPoints, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply]
  rfl

/-- `c_λ(x)(a) = x(γ₀ a)`, with `γ₀` the weight-zero component for `λ`. -/
lemma limitMapPoints_ofConv_apply (g : parSubgroup k k c) (a : A) :
    (limitMapPoints c g).ofConv a = g.1.ofConv (dynCoeff k c 0 a) := by
  obtain ⟨ℓ, hℓ, hlim⟩ := CommutingCocharacters.limitMap_mapMulEquiv k A c g.1 g.2
  have h : limitMapPoints c g = ℓ := by
    apply (Spec.mapMulEquiv (R := k) (S := A) (T := k)).injective
    rw [mapMulEquiv_limitMapPoints, hlim]
  rw [h, hℓ]

lemma limitMapPoints_mem_leviSubgroup (g : parSubgroup k k c) :
    limitMapPoints c g ∈ leviSubgroup k k c := by
  rw [← mem_dynamicLevi_mapMulEquiv_iff, mapMulEquiv_limitMapPoints]
  exact limitMap_mem_dynamicLevi k A c _

/-- If `λ ∈ Y(H)` then `c_λ` maps `P_λ(k) ∩ H(k)` into `H(k)`. -/
lemma killsIdeal_limitMapPoints (I_H : Ideal A) [I_H.IsHopfIdeal k] (hc : CocharFactorsThrough I_H c)
    (g : parSubgroup k k c) (hg : KillsIdeal k A I_H g.1) :
    KillsIdeal k A I_H (limitMapPoints c g) := fun a ha => by
  change (limitMapPoints c g).ofConv a = 0
  rw [limitMapPoints_ofConv_apply]
  exact hg _ (dynStable_of_cocharFactorsThrough I_H hc 0 a ha)

/-- `c_λ(X)`: the image of `X ∩ P_λ(k)` under the limit map. -/
noncomputable def limitImage (X : Subgroup (WithConv (A →ₐ[k] k))) :
    Subgroup (WithConv (A →ₐ[k] k)) :=
  (X.subgroupOf (parSubgroup k k c)).map (limitMapPoints c)

lemma mem_limitImage_iff {X : Subgroup (WithConv (A →ₐ[k] k))} (hX : X ≤ parSubgroup k k c)
    (j : WithConv (A →ₐ[k] k)) :
    j ∈ limitImage c X ↔ ∃ (x : WithConv (A →ₐ[k] k)) (hx : x ∈ X), limitMapPoints c ⟨x, hX hx⟩ = j := by
  constructor
  · rintro ⟨⟨x, hxP⟩, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hX hx⟩, hx, rfl⟩

lemma limitImage_le_leviSubgroup (X : Subgroup (WithConv (A →ₐ[k] k))) :
    limitImage c X ≤ leviSubgroup k k c := by
  rintro _ ⟨g, -, rfl⟩
  exact limitMapPoints_mem_leviSubgroup c g

end LimitConv

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] (c : Cocharacter k (Spec[k] A))

/-- `x ∈ L_c` iff `x` commutes with all `c(s)`. -/
lemma mem_leviSubgroup_iff_commute (x : WithConv (A →ₐ[k] k)) :
    x ∈ leviSubgroup k k c ↔ ∀ s : kˣ, cocharEval (k := k) c s * x = x * cocharEval (k := k) c s := by
  rw [← killsIdeal_levi_iff, killsIdeal_dynamicLeviIdeal_iff_commute]

variable [Algebra.FiniteType k A]

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
/-- `x = l u` with `l` the limit of `x ∈ P_c` and `u ∈ U_c`. -/
lemma limitMapPoints_inv_mul_mem_uniSubgroup {x : WithConv (A →ₐ[k] k)} (hx : x ∈ parSubgroup k k c) :
    (limitMapPoints c ⟨x, hx⟩)⁻¹ * x ∈ uniSubgroup k k c := by
  have hg' := (mem_dynamicParabolic_mapMulEquiv_iff k A c x).2 hx
  let p : dynamicParabolic k A c := ⟨Spec.mapMulEquiv x, hg'⟩
  let l₀ := limitRetract k A c p
  have hl : l₀.1 ∈ dynamicParabolic k A c := dynamicLevi_le_dynamicParabolic k A c l₀.2
  rw [← mem_dynamicUnipotent_mapMulEquiv_iff, map_mul, map_inv, mapMulEquiv_limitMapPoints, mem_dynamicUnipotent_iff]
  refine ⟨mul_mem (inv_mem hl) hg', ?_⟩
  have h1 : (⟨l₀.1⁻¹ * Spec.mapMulEquiv x, mul_mem (inv_mem hl) hg'⟩ : dynamicParabolic k A c) =
      (⟨l₀.1, hl⟩ : dynamicParabolic k A c)⁻¹ * p := rfl
  have h2 := congrArg Subtype.val (limitRetract_of_mem_levi k A c l₀)
  change limitMap k A c ⟨l₀.1, _⟩ = l₀.1 at h2
  have h3 : limitMap k A c p = l₀.1 := rfl
  refine (congrArg (limitMap k A c) h1).trans ?_
  rw [map_mul, map_inv, h2, h3, inv_mul_cancel]

omit [Algebra.FiniteType k A] in
omit [IsAlgClosed k] in
lemma mem_parSubgroup_of_mem_uniSubgroup {c : Cocharacter k (Spec[k] A)} {u : WithConv (A →ₐ[k] k)} (hu : u ∈ uniSubgroup k k c) :
    u ∈ parSubgroup k k c :=
  (killsIdeal_parabolic_iff k u).1 (killsIdeal_parabolic_of_unipotent _ ((killsIdeal_unipotent_iff k u).2 hu))

namespace LinearlyReductiveExtension

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
lemma mem_levi_conj (h x : WithConv (A →ₐ[k] k)) : x ∈ leviSubgroup k k (cocharConj h c) ↔ h⁻¹ * x * h ∈ leviSubgroup k k c := by
  rw [← killsIdeal_levi_iff, killsIdeal_dynamicLeviIdeal_cocharConj_iff, killsIdeal_levi_iff]

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
lemma mem_par_conj (h x : WithConv (A →ₐ[k] k)) : x ∈ parSubgroup k k (cocharConj h c) ↔ h⁻¹ * x * h ∈ parSubgroup k k c := by
  rw [← killsIdeal_parabolic_iff, killsIdeal_dynamicParabolicIdeal_cocharConj_iff, killsIdeal_parabolic_iff]

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
lemma mem_uni_conj (h x : WithConv (A →ₐ[k] k)) : x ∈ uniSubgroup k k (cocharConj h c) ↔ h⁻¹ * x * h ∈ uniSubgroup k k c := by
  rw [← killsIdeal_unipotent_iff, dynamicUnipotentIdeal_cocharConj, killsIdeal_comap_conjAlgEquiv_iff, killsIdeal_unipotent_iff]

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
lemma limitMapPoints_uni {v : WithConv (A →ₐ[k] k)} (hv : v ∈ uniSubgroup k k c) : limitMapPoints c ⟨v, mem_parSubgroup_of_mem_uniSubgroup hv⟩ = 1 := by
  have h1 := mul_mem (limitMapPoints_inv_mul_mem_uniSubgroup c (mem_parSubgroup_of_mem_uniSubgroup hv)) (inv_mem hv)
  rw [mul_inv_cancel_right] at h1
  exact inv_eq_one.1 (eq_one_of_mem_leviSubgroup_of_mem_uniSubgroup c (inv_mem (limitMapPoints_mem_leviSubgroup c _)) h1)

end LinearlyReductiveExtension

end AlgebraicGeometry.GroupScheme
