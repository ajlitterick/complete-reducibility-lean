import ReductiveReps.Weights

open AlgebraicGeometry.GroupScheme

namespace Examples

universe u
variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
variable {V : Type*} [AddCommGroup V] [Module k V]
variable {I : Ideal A} [I.IsHopfIdeal k] {ρ : Representation k (GPoints k A) V}

section Decomposition
variable [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] [FiniteDimensional k V]
  (hT : IsMaxTorusIdeal k A I) (hρ : IsRational ρ)
include hT hρ

-- Every vector of the dual has a finite weight decomposition.
theorem dualWeightExpansion (f : Module.Dual k V) :
    ∃ (S : Finset (CharLattice k I)) (w : CharLattice k I → Module.Dual k V),
      (∀ μ, w μ ∈ wt I ρ.dual μ) ∧ f = ∑ μ ∈ S, w μ := by
  have := hT.isDomain
  exact exists_wt_decomp hT.isTorus hρ.dual f

-- Use the direct sum in Mathlib's vocabulary.
open scoped Classical in
theorem weightSpaceSum : DirectSum.IsInternal (wt I ρ) := by
  have := hT.isDomain
  exact hρ.isInternal_wt hT.isTorus

end Decomposition

-- Evaluate a weight vector at an actual torus point.
theorem evaluateWeight {μ : CharLattice k I} {v : V} (hv : v ∈ wt I ρ μ) (t : torusPts (k := k) I) :
    ρ t.1 v = torusVal μ t • v :=
  mem_wt_iff_forall_torusPts.mp hv t

end Examples
