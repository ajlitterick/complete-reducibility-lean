import ReductiveReps.Weights.Decomposition
import Mathlib.Algebra.DirectSum.Module

/-! # Weight decompositions as internal direct sums -/

open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A]
  {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {ρ : Representation k (GPoints k A) V} {I : Ideal A} [I.IsHopfIdeal k]

/-- A finite-dimensional rational representation is the internal direct sum of
its weight spaces for the given torus. -/
theorem IsRational.isInternal_wt (hρ : IsRational ρ) [IsDomain (A ⧸ I)]
    [DecidableEq (CharLattice k I)] (hT : IsTorus k (Spec[k] (A ⧸ I))) : DirectSum.IsInternal (wt I ρ) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_wt hT) (iSup_wt_eq_top hT hρ)

end AlgebraicGeometry.GroupScheme
