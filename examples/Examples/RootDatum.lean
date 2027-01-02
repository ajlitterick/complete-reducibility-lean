import AlgGroups.RootDatum

/-! # Transport from a maximal torus to Mathlib's root datum -/

open AlgebraicGeometry AlgebraicGeometry.GroupScheme

namespace Examples

universe u

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  (hG : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)

/-- Every element of the combinatorial Weyl group has a group-theoretic representative. -/
theorem liftWeylElement (w : (reductiveRootDatum I hG hT).weylGroup) :
    ∃ v : WeylGroup k I, weylGroupEquivRootDatum I hG hT v = w :=
  (weylGroupEquivRootDatum I hG hT).surjective w

end Examples
