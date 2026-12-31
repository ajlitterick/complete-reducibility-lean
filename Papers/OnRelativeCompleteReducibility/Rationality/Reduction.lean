import CompleteReducibility.Relative.Rationality.Reduction
import Papers.OnRelativeCompleteReducibility.Rationality.Below

/-! # Projecting rational complete reducibility to a Levi -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

variable {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))} {c d e : Cocharacter k (Spec[k] (k ⊗[F] A₀))}
  {P Q H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

variable [IsAlgClosed k] [Algebra.FiniteType F A₀]

/-- The forward implication of Proposition 5.5(i) for the
cocharacter formulation, for arbitrary closed geometric K. -/
theorem RelativeCocharacterCriterionOver.inLevi (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (h : RelativeCocharacterCriterionOver F K H) (hc : RationalIn F K c)
    (hh : H ≤ dynamicLevi k (k ⊗[F] A₀) c) : RationalCRInLevi F K H c :=
  (rationalCRInLevi_iff_below hG hc hh).mpr fun Q hp hq _ => h Q hp hq

end AlgebraicGeometry.GroupScheme
