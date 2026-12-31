/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Dynamic.LimitSubgroups

/-! # Levi containment and intersection with the contracting subgroup -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {P Q : Subgroup (Points (Spec[k] A) (baseSpec k))}
  {c d : Cocharacter k (Spec[k] A)}

/-- A limit in a closed subgroup stays in it if the subgroup contains
the cocharacter. This discharges the stability clause in the ring test. -/
theorem dynamicParabolic_inf_le_dynamicLevi_iff_disjoint
    (c : Cocharacter k (Spec[k] A)) (M : ClosedSubgroupScheme (Spec[k] A))
    (hc : ∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) c t) ∈
      M.pointsSubgroup (baseSpec k)) :
    dynamicParabolic k A c ⊓ M.pointsSubgroup (baseSpec k) ≤ dynamicLevi k A c ↔
      Disjoint (dynamicUnipotent k A c) (M.pointsSubgroup (baseSpec k)) := by
  rw [dynamicParabolic_inf_le_dynamicLevi_iff, disjoint_iff, and_iff_left_iff_imp]
  exact fun _ x => limitMap_mem_pointsSubgroup_of_mem c x hc

/-- Membership of one cocharacter in the other's Levi puts it in
the other's parabolic. -/
theorem CocharFactorsThrough.eval_mem_parabolic
    (h : CocharFactorsThrough (dynamicLeviIdeal k A d) c) (t : kˣ) :
    Spec.mapMulEquiv (cocharEval (k := k) c t) ∈ dynamicParabolic k A d :=
  dynamicLevi_le_dynamicParabolic k A d ((killsIdeal_levi_iff_mem _ _).mp
    ((cocharFactorsThrough_iff_forall_cocharEval _ _).mp h t))

end AlgebraicGeometry.GroupScheme
