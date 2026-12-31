import CompleteReducibility.Relative.Rationality.Descent.Enlargement
import Papers.OnRelativeCompleteReducibility.Rationality.Descent.StableDescent
import Papers.OnRelativeCompleteReducibility.Rationality.Descent.StableRepresentative
import Papers.OnRelativeCompleteReducibility.Rationality.Descent.EqualRadicals

/-! # Rational enlargement with the same unipotent radical -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

open WeightFiltration

variable {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))} {c d e : Cocharacter k (Spec[k] (k ⊗[F] A₀))}
  {P Q H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

variable [IsAlgClosed k] [Algebra.FiniteType F A₀]

/-- Connected G gives equality, so the rational cocharacter family
is exactly the F-defined part of the relative family. -/
theorem isRationalParabolic_iff [ConnectedSpace (Spec ↧(k ⊗[F] A₀))] (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hK : IsDefinedOver F (K.pointsSubgroup (baseSpec k))) :
    IsRationalParabolic F K P ↔ IsRelativeRParabolic k (k ⊗[F] A₀) K P ∧ IsDefinedOver F P := by
  have := isReduced_of_isReductive hG
  refine ⟨fun hp => ⟨hp.geometric, hp.defined⟩, ?_⟩
  rintro ⟨⟨a, rfl⟩, hp⟩
  obtain ⟨d, hd, -, hle, hu⟩ := exists_rational_enlargement hG hK a hp
  exact ⟨d, hd, parabolic_eq_of_unipotent_le hG hle hu.le⟩

end AlgebraicGeometry.GroupScheme
