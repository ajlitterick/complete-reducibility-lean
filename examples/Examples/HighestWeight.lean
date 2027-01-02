import ReductiveReps.HighestWeight

/-! # Realising a dominant character -/

open AlgebraicGeometry AlgebraicGeometry.GroupScheme

namespace Examples

universe u

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hG : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  (b : (reductiveRootDatum I hG hT).Base)

/-- Extract a simple rational module of the requested highest weight.
The base fixes the choice of positive roots. -/
theorem simpleWithWeight (μ : CharLattice k I) (hμ : Dominant b μ) :
    ∃ (m : ℕ) (ρ : Representation k (GPoints k A) (Fin m → k)),
      IsRational ρ ∧ NoSub ρ ∧ IsHighest b ρ μ := by
  obtain ⟨m, ρ, hρ, hs, hw⟩ := hasSimple_iff_dominant.mpr hμ
  exact ⟨m, ρ, hρ, hs, hw⟩

end Examples
