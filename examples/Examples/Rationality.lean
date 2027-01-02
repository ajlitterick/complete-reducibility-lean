import CompleteReducibility.Rationality

/-! # Rationality over a ground field F

The point group is taken over an extension k. The cocharacters in the
criterion must be rational over F. No algebraic closure assumption on F is made.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme
open scoped MonoidalCategory MonObj TensorProduct

namespace Examples

universe u

variable {F k A : Type u} [Field F] [Field k] [Algebra F k] [CommRing A] [HopfAlgebra F A]
  {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A))}
  {H P : Subgroup (Points (Spec[k] (k ⊗[F] A)) (baseSpec k))}

/-- The rational test supplies a rational partner and hence a geometric Levi. -/
theorem getPartner (h : RelativeCocharacterCriterionOver F K H)
    (hP : IsRationalParabolic F K P) (hp : H ≤ P) :
    (∃ Q, RationalPartner F K P Q ∧ H ≤ Q) ∧
      HasRelativeLeviContaining k (k ⊗[F] A) K P H := by
  have hw := h P hP hp
  exact ⟨(rationalWitness_iff_exists_partner hp).mp hw, hw.geometric⟩

/-- Here k is algebraically closed. Rational irreducibility over F rules out
proper rational parabolics containing H. -/
theorem fullParabolic [IsAlgClosed k] [Algebra.FiniteType F A] [IsReduced (k ⊗[F] A)]
    (h : IsRelativelyGIrreducibleOver F K H) (hP : IsRationalParabolic F K P)
    (hp : H ≤ P) : P = ⊤ :=
  h.criterion P hP hp

end Examples
