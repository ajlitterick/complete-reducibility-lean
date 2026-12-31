import ReductiveReps.HighestWeight.Casimir

/-! # Existence of a rational module with nondegenerate trace form -/

open AlgebraicGeometry WithConv
universe u
namespace AlgebraicGeometry.GroupScheme

/-- A finite-dimensional rational representation with nondegenerate
trace form on the Lie algebra, in coordinates. -/
def HasTraceModule (k A : Type u) [Field k] [IsAlgClosed k] [CommRing A]
    [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A] : Prop :=
  ∃ (n : ℕ) (ρ : Representation k (WithConv (A →ₐ[k] k)) (Fin n → k)) (hρ : IsRational ρ),
    hρ.traceForm.Nondegenerate

end AlgebraicGeometry.GroupScheme
