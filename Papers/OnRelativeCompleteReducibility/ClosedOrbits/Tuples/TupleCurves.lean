import AlgGroups.Structure.GIT.TupleLimits
import Papers.OnRelativeCompleteReducibility.ClosedOrbits.Tuples.TupleLimits

/-! # Limits of simultaneous conjugation via affine-line extensions -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {R A : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A]
  {c d : Cocharacter R (Spec[R] A)}
  {H Q : Subgroup (Points (Spec[R] A) (baseSpec R))}
variable {I : Type*} {v w z : I → Points (Spec[R] A) (baseSpec R)}

theorem HasTupleLimit.image (h : HasTupleLimit c v w) :
    tupleSubgroup w = leviImage c (tupleSubgroup v) := by
  obtain ⟨hv, rfl⟩ := hasTupleLimit_iff.mp h
  exact tupleSubgroup_limit hv

end AlgebraicGeometry.GroupScheme
