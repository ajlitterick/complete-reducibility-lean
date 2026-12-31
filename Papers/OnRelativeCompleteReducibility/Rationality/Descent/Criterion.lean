import CompleteReducibility.Relative.Rationality.Descent.Criterion
import Papers.OnRelativeCompleteReducibility.Rationality.Descent.Enlargement
import Papers.OnRelativeCompleteReducibility.Rationality.Descent.Ascent

/-! # Definition 5.1 and the rational cocharacter criterion

The complete reducibility equivalence requires neither connectedness
of G nor reductivity of K. For irreducibility we distinguish proper
parabolics from parabolics missing part of the identity component.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

variable {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))} {c d e : Cocharacter k (Spec[k] (k ⊗[F] A₀))}
  {P Q H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

variable [IsAlgClosed k] [Algebra.FiniteType F A₀]

/-- Remark 5.2, complete reducibility. H need not be defined over F. -/
theorem remark_5_2 (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hK : IsDefinedOver F (K.pointsSubgroup (baseSpec k))) :
    IsRelativelyGCompletelyReducibleOver F K H ↔ RelativeCocharacterCriterionOver F K H :=
  ⟨fun h => h.criterion hG, fun h => h.descend hG hK⟩

/-- Remark 5.2, irreducibility for connected G. -/
theorem remark_5_2_irreducible [ConnectedSpace (Spec ↧(k ⊗[F] A₀))] (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hK : IsDefinedOver F (K.pointsSubgroup (baseSpec k))) :
    IsRelativelyGIrreducibleOver F K H ↔ RelativeIrreducibleCriterionOver F K H := by
  have := isReduced_of_isReductive hG
  exact ⟨fun h => h.criterion,
    fun h P hp hd => h P ((isRationalParabolic_iff hG hK).mpr ⟨hp, hd⟩)⟩

/-- If the rational irreducibility test succeeds, any exceptional
F-defined relative parabolic containing H must contain G°. -/
theorem RelativeIrreducibleCriterionOver.component_le (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hK : IsDefinedOver F (K.pointsSubgroup (baseSpec k)))
    (h : RelativeIrreducibleCriterionOver F K H) (hP : IsRelativeRParabolic k (k ⊗[F] A₀) K P)
    (hp : IsDefinedOver F P) (hh : H ≤ P) :
    (identityComponent k (k ⊗[F] A₀)).pointsSubgroup (baseSpec k) ≤ P := by
  obtain ⟨a, rfl⟩ := hP
  obtain ⟨d, hd, -, hle, hu⟩ := exists_rational_enlargement hG hK a hp
  have he := parabolic_inf_identityComponent_eq_of_unipotent_le hG hle hu.le
  rw [h _ ⟨d, hd, rfl⟩ (hh.trans hle), top_inf_eq] at he
  exact he.ge.trans inf_le_left

end AlgebraicGeometry.GroupScheme
