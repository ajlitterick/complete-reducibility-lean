/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Rationality.Difference
import AlgGroups.Structure.Rationality.Arithmetic
import AlgGroups.Structure.Dynamic.OpenCell

/-! # Descent in the open cell -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

variable {c d : Cocharacter k (Spec[k] (k ⊗[F] A₀))} {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))}
  {T : Type u} [CommRing T] [Algebra F T] [Algebra k T] [IsScalarTower F k T]

theorem transportPoint_mem_par (φ : k →ₐ[F] T) (hd : RationalCochar F d)
    {u : WithConv ((k ⊗[F] A₀) →ₐ[k] k)} (hu : Spec.mapMulEquiv u ∈ dynamicParabolic k (k ⊗[F] A₀) d) :
    transportPoint φ u ∈ parSubgroup k T d := by
  obtain ⟨d₀, rfl⟩ := hd
  rw [← extPts_mem_parSubgroup_iff, extPts_transportPoint, ← killsIdeal_parabolic_iff]
  rw [mem_dynamicParabolic_mapMulEquiv_iff, ← extPts_mem_parSubgroup_iff,
    ← killsIdeal_parabolic_iff] at hu
  intro a ha
  rw [convPost_ofConv_apply, hu a ha, map_zero]

theorem transportPoint_mul (φ : k →ₐ[F] T) (x y : WithConv ((k ⊗[F] A₀) →ₐ[k] k)) :
    transportPoint φ (x * y) = transportPoint φ x * transportPoint φ y := by
  unfold transportPoint
  rw [map_mul, map_mul, map_mul]

theorem transportPoint_eq_of_rational (φ ψ : k →ₐ[F] T) {x : WithConv ((k ⊗[F] A₀) →ₐ[k] k)}
    (hx : Spec.mapMulEquiv x ∈ rationalPoints F k A₀) :
    transportPoint φ x = transportPoint ψ x := by
  obtain ⟨u, hu⟩ := mem_rationalPoints_iff.mp hx
  obtain rfl := (Spec.mapMulEquiv (R := k) (S := (k ⊗[F] A₀)) (T := k)).injective hu
  apply (extPts F k A₀ T).injective
  rw [extPts_transportPoint, extPts_transportPoint, extPts_pointExt, convPost_comp, convPost_comp]
  have he : φ.comp (Algebra.ofId F k) = ψ.comp (Algebra.ofId F k) :=
    AlgHom.ext fun x => (φ.commutes x).trans (ψ.commutes x).symm
  rw [he]

/-- In the open cell P(d) U(−d), a point is rational iff each factor
is rational. This does not need a smoothness or finiteness condition. -/
theorem mul_mem_rationalPoints_iff_cell (hd : RationalCochar F d) {a b : (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}
    (ha : a ∈ dynamicParabolic k (k ⊗[F] A₀) d) (hb : b ∈ dynamicUnipotent k (k ⊗[F] A₀) d.neg) :
    a * b ∈ rationalPoints F k A₀ ↔ a ∈ rationalPoints F k A₀ ∧ b ∈ rationalPoints F k A₀ := by
  refine ⟨fun h => ?_, fun h => mul_mem h.1 h.2⟩
  suffices hr : a ∈ rationalPoints F k A₀ from
    ⟨hr, by simpa only [inv_mul_cancel_left] using (rationalPoints F k A₀).mul_mem (inv_mem hr) h⟩
  obtain ⟨x, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := (k ⊗[F] A₀)) (T := k)).surjective a
  obtain ⟨y, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := (k ⊗[F] A₀)) (T := k)).surjective b
  have hn : RationalCochar F d.neg := by
    obtain ⟨d₀, rfl⟩ := hd
    exact ⟨d₀.neg, cocharExt_neg _⟩
  apply mem_rationalPoints_of_tensor
  let φ : k →ₐ[F] k ⊗[F] k := Algebra.TensorProduct.includeLeft
  let ψ : k →ₐ[F] k ⊗[F] k := Algebra.TensorProduct.includeRight
  rw [← map_mul] at h
  have he := transportPoint_eq_of_rational φ ψ h
  rw [transportPoint_mul, transportPoint_mul] at he
  have hs : (transportPoint φ x)⁻¹ * transportPoint ψ x =
      transportPoint φ y * (transportPoint ψ y)⁻¹ := by
    calc
      _ = (transportPoint φ x)⁻¹ * (transportPoint ψ x * transportPoint ψ y) *
          (transportPoint ψ y)⁻¹ := by group
      _ = _ := by rw [← he]; group
  have hu : (transportPoint φ x)⁻¹ * transportPoint ψ x ∈ uniSubgroup k (k ⊗[F] k) d.neg := by
    rw [hs]
    exact mul_mem (transportPoint_mem_uni φ hn hb) (inv_mem (transportPoint_mem_uni ψ hn hb))
  have hp := mul_mem (inv_mem (transportPoint_mem_par φ hd ha)) (transportPoint_mem_par ψ hd ha)
  have h1 := eq_one_of_mem_uniSubgroup_neg_inf_parSubgroup d hu hp
  have ht := congrArg (extPts F k A₀ (k ⊗[F] k)) (inv_mul_eq_one.mp h1)
  rwa [extPts_transportPoint, extPts_transportPoint] at ht

end AlgebraicGeometry.GroupScheme
