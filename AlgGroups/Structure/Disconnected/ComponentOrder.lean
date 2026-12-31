import Mathlib.GroupTheory.Index
import AlgGroups.Structure.FixedPoints.CentraliserE

/-! # Component order of a closed subgroup on points -/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme
variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]

/-- For a closed subgroup Y, the order of the group of components Y/Y°. -/
noncomputable def componentOrder (Y : Subgroup (WithConv (A →ₐ[k] k))) : ℕ :=
  (killSubgroup (k := k) (closureIdentityIdeal Y)).relIndex Y

end AlgebraicGeometry.GroupScheme
