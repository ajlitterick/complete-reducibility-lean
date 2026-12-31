/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Rationality.GroundSubgroup

/-! # The defining ideal of a rational parabolic -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

variable {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))} {c d e : Cocharacter k (Spec[k] (k ⊗[F] A₀))}
  {P Q H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

variable [IsAlgClosed k] [Algebra.FiniteType F A₀]

section Ideals

variable [_root_.IsReduced (k ⊗[F] A₀)]

theorem IsDefinedOver.parabolic_ideal (h : IsDefinedOver F (dynamicParabolic k (k ⊗[F] A₀) c)) :
    ∃ I : Ideal A₀, dynamicParabolicIdeal k (k ⊗[F] A₀) c =
      I.map (Algebra.TensorProduct.includeRight : A₀ →ₐ[F] (k ⊗[F] A₀)) := by
  obtain ⟨I, hi, hr⟩ := h.exists_ideal
  have := isReduced_dynamicParabolic (A := (k ⊗[F] A₀)) c
  refine ⟨I, le_antisymm (le_of_forall_killsIdeal (k := k) _ _ fun x hx => ?_)
    (le_of_forall_killsIdeal (k := k) _ _ fun x hx => ?_)⟩
  · exact (killsIdeal_parabolic_iff_mem c x).mpr ((hi x).mpr hx)
  · exact (hi x).mp ((killsIdeal_parabolic_iff_mem c x).mp hx)

end Ideals

end AlgebraicGeometry.GroupScheme
