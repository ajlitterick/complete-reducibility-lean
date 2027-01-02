/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Radical.UnipotentRadicalParabolic

/-! # Unipotent points and a reductivity test for closed subgroups -/

open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.GroupScheme

section UnipotentPoints

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]

/-- A point of a connected unipotent closed subgroup is unipotent. -/
lemma isUnipotentPoint_of_killsIdeal {R : Ideal A} [R.IsHopfIdeal k] [IsDomain (A ⧸ R)]
    (hU : IsUnipotent k (Spec[k] (A ⧸ R))) {x : WithConv (A →ₐ[k] k)}
    (hx : KillsIdeal k A R x) : IsUnipotentPoint x := by
  obtain ⟨x₀, rfl⟩ := exists_kPointsPullHom_mk_eq R hx
  exact isUnipotentPoint_kPointsPullHom _ (isUnipotent_iff_forall_isUnipotentPoint.mp hU x₀)

end UnipotentPoints

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

/-- A closed subgroup is reductive if the points of its unipotent radical are trivial. -/
lemma isReductive_of_forall_unipotentRadical_eq_one (J : Ideal A) [J.IsHopfIdeal k] [_root_.IsReduced (A ⧸ J)]
    (h : ∀ x ∈ killSubgroup (k := k) (unipotentRadicalIdealOf (k := k) J), x = 1) : IsReductive k (Spec[k] (A ⧸ J)) := by
  have _ : IsDomain (A ⧸ unipotentRadicalIdealOf (k := k) J) := isDomain_quotient_unipotentRadicalIdealOf J
  rw [isReductive_iff_unipotentRadicalIdealOf_eq]
  refine le_antisymm (fun a ha => killsIdeal_one (k := k) _ a ha) (le_of_forall_killsIdeal (k := k) _ _ fun x hx => ?_)
  rw [h x ((mem_killSubgroup_iff _ x).2 hx)]
  exact fun a ha => ha

end AlgebraicGeometry.GroupScheme
