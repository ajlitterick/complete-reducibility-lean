/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.Relative.Rationality.Family
import AlgGroups.Structure.Rationality.Difference
import AlgGroups.Structure.Dynamic.UnipotentOrder
import AlgGroups.Structure.Transporter.Cell

/-! # Rationality of unipotent conjugators

Suppose u in U(d) conjugates a subgroup H defined over F into L(d),
where d descends to F. If H contains a geometric cocharacter c with
U(d) ≤ U(c), then u itself descends to F. In particular this works
for nested parabolics in a reductive group and for Levi witnesses.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

variable [IsAlgClosed k]

/-- Lift an inclusion of unipotent subgroups to arbitrary test algebras.
Only the source subgroup needs to be reduced. -/
theorem uniSubgroup_le_of_points {A : Type u} [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] {a b : Cocharacter k (Spec[k] A)}
    [_root_.IsReduced (A ⧸ dynamicUnipotentIdeal k A a)]
    (h : dynamicUnipotent k A a ≤ dynamicUnipotent k A b)
    (T : Type u) [CommRing T] [Algebra k T] : uniSubgroup k T a ≤ uniSubgroup k T b := by
  have hi : dynamicUnipotentIdeal k A b ≤ dynamicUnipotentIdeal k A a :=
    le_of_forall_killsIdeal (k := k) _ _ fun g hg =>
      (killsIdeal_unipotent_iff_mem b g).mpr (h ((killsIdeal_unipotent_iff_mem a g).mp hg))
  intro g hg
  rw [← killsIdeal_unipotent_iff] at hg ⊢
  exact fun x hx => hg x (hi hx)

variable {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))} {c d e : Cocharacter k (Spec[k] (k ⊗[F] A₀))}
  {P Q H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

omit [IsAlgClosed k] in
/-- On the coordinates of H, conjugation by u⁻¹ is the restriction of
the zero-weight projection for d. -/
theorem conjugation_agrees_with_dynCoeff (d₀ : Cocharacter F (Spec[F] A₀))
    {u : WithConv ((k ⊗[F] A₀) →ₐ[k] k)}
    (hu : Spec.mapMulEquiv u ∈ dynamicUnipotent k (k ⊗[F] A₀) (cocharExt k d₀))
    (hl : ∀ x ∈ H, (Spec.mapMulEquiv u)⁻¹ * x * Spec.mapMulEquiv u ∈
      dynamicLevi k (k ⊗[F] A₀) (cocharExt k d₀))
    (x : WithConv ((k ⊗[F] A₀) →ₐ[k] k)) (hx : Spec.mapMulEquiv x ∈ H) (a : A₀) :
    (u⁻¹ * x * u).ofConv (1 ⊗ₜ[F] a) = x.ofConv (1 ⊗ₜ[F] dynCoeff F d₀ 0 a) := by
  rw [conjugation_agrees_with_dynCoeff_apply hu (hl _ hx), dynCoeff_cocharExt_one_tmul]

/-- Descent by uniqueness. The detecting cocharacter c need not descend
or even normalize the ground-field structure of H. -/
theorem mem_rationalPoints_of_conj [Algebra.FiniteType k (k ⊗[F] A₀)]
    [_root_.IsReduced ((k ⊗[F] A₀) ⧸ dynamicUnipotentIdeal k (k ⊗[F] A₀) d)]
    (hd : RationalCochar F d) (hH : IsDefinedOver F H)
    (hc : ∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) c t) ∈ H)
    (hU : dynamicUnipotent k (k ⊗[F] A₀) d ≤ dynamicUnipotent k (k ⊗[F] A₀) c)
    {g : (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))} (hu : g ∈ dynamicUnipotent k (k ⊗[F] A₀) d)
    (hl : ∀ x ∈ H, g⁻¹ * x * g ∈ dynamicLevi k (k ⊗[F] A₀) d) :
    g ∈ rationalPoints F k A₀ := by
  obtain ⟨u, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := (k ⊗[F] A₀)) (T := k)).surjective g
  obtain ⟨d₀, rfl⟩ := hd
  apply mem_rationalPoints_of_tensor
  let φ : k →ₐ[F] k ⊗[F] k := Algebra.TensorProduct.includeLeft
  let ψ : k →ₐ[F] k ⊗[F] k := Algebra.TensorProduct.includeRight
  have hL := transportPoint_mul_inv_mem_levi φ ψ hH
    (conjugation_agrees_with_dynCoeff d₀ hu hl) hc
  have hR : RationalCochar F (cocharExt k d₀) := ⟨_, rfl⟩
  have h1 := eq_one_of_mem_leviSubgroup_inf_uniSubgroup hL
    (uniSubgroup_le_of_points hU _ (mul_mem (transportPoint_mem_uni φ hR hu)
      (inv_mem (transportPoint_mem_uni ψ hR hu))))
  have he := congrArg (extPts F k A₀ (k ⊗[F] k)) (mul_inv_eq_one.mp h1)
  rwa [extPts_transportPoint, extPts_transportPoint] at he

theorem mem_rationalPoints_of_conj_of_le (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hd : RationalCochar F d) (hH : IsDefinedOver F H)
    (hc : ∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) c t) ∈ H)
    (hle : dynamicParabolic k (k ⊗[F] A₀) c ≤ dynamicParabolic k (k ⊗[F] A₀) d)
    {g : (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))} (hu : g ∈ dynamicUnipotent k (k ⊗[F] A₀) d)
    (hl : ∀ x ∈ H, g⁻¹ * x * g ∈ dynamicLevi k (k ⊗[F] A₀) d) :
    g ∈ rationalPoints F k A₀ := by
  have := finiteType_of_isReductive hG
  have := isReduced_of_isReductive hG
  have := isReduced_dynamicUnipotent (A := (k ⊗[F] A₀)) d
  exact mem_rationalPoints_of_conj hd hH hc
    (dynamicUnipotent_antitone hG hle) hu hl

end AlgebraicGeometry.GroupScheme
