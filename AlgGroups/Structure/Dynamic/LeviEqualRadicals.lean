/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Dynamic.LeviIntersection
import AlgGroups.Structure.Dynamic.UnipotentOrder

/-! # Levi intersections for nested parabolics with equal unipotent radicals -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]

variable {c d : Cocharacter k (Spec[k] A)}

/-- Restrict the larger Levi. No condition on components. -/
theorem inf_dynamicLevi_eq_of_unipotent_le (hG : IsReductive k (Spec[k] A))
    (hd : CocharFactorsThrough (dynamicLeviIdeal k A c) d)
    (hp : dynamicParabolic k A c ≤ dynamicParabolic k A d)
    (hu : dynamicUnipotent k A c ≤ dynamicUnipotent k A d) :
    dynamicParabolic k A c ⊓ dynamicLevi k A d = dynamicLevi k A c := by
  refine le_antisymm ?_
    (le_inf (dynamicLevi_le_dynamicParabolic _ _ _) (dynamicLevi_le_of_dynamicParabolic_le hG hd hp))
  rw [← dynamicLeviScheme_pointsSubgroup k A d]
  apply (dynamicParabolic_inf_le_dynamicLevi_iff_disjoint c _ ?_).mpr
  · rw [dynamicLeviScheme_pointsSubgroup]
    exact (disjoint_iff.mpr (dynamicLevi_inf_dynamicUnipotent k A d)).symm.mono_left hu
  · intro t
    rw [dynamicLeviScheme_pointsSubgroup, ← killsIdeal_levi_iff_mem]
    exact (cocharFactorsThrough_iff_forall_cocharEval _ _).mp hd.levi_symm t

end AlgebraicGeometry.GroupScheme
