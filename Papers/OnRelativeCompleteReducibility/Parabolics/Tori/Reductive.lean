import AlgGroups.Structure.Tori.SolvablePullbacks
import CompleteReducibility.KempfConsequences

/-! # Reductivity of a torus subgroup -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- A torus in an affine group of finite type is reductive. -/
theorem IsTorusIdeal.isReductive {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    {I : Ideal A} (h : IsTorusIdeal k A I) :
    let := h.isHopfIdeal
    IsReductive k (Spec[k] (A ⧸ I)) := by
  have := h.isHopfIdeal
  have := h.isDomain
  have := isDomain_quotient_unipotentRadicalIdealOf (k := k) I
  refine isReductive_of_forall_unipotentRadical_eq_one I fun x hx => ?_
  have hx' := (mem_killSubgroup_iff _ x).mp hx
  exact eq_one_of_isSemisimplePoint_of_isUnipotentPoint
    (isSemisimplePoint_of_killsIdeal_isTorus I h.isTorus
      (fun a ha => hx' a (le_unipotentRadicalIdealOf I ha)))
    (isUnipotentPoint_of_killsIdeal (isUnipotent_unipotentRadicalIdealOf I) hx')

end AlgebraicGeometry.GroupScheme
