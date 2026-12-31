import CompleteReducibility.Relative.Rationality.MinimalParabolic
import Papers.OnRelativeCompleteReducibility.Rationality.Minima
import Papers.OnRelativeCompleteReducibility.Rationality.Reduction

/-! # Irreducibility and minimal parabolics over F -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

variable {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))} {c d e : Cocharacter k (Spec[k] (k ⊗[F] A₀))}
  {P Q H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

variable [IsAlgClosed k]

variable [Algebra.FiniteType F A₀]

theorem RationalIrreducibleInLevi.minimalOvergroup (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hi : RationalIrreducibleInLevi F K H c) (hc : RationalIn F K c)
    (hh : H ≤ dynamicParabolic k (k ⊗[F] A₀) c) :
    IsMinimalRationalOvergroup F K H (dynamicParabolic k (k ⊗[F] A₀) c) := by
  refine ⟨⟨⟨c, hc, rfl⟩, hh⟩, ?_⟩
  rintro Q ⟨hQ, hq⟩ hle
  obtain ⟨d, hd, rfl, hcd, -⟩ := hQ.align_below hG hc hle
  exact (dynamicParabolic_le_iff c).mpr
    ⟨hi d hd hcd hq, BMR.dynamicUnipotent_le_of_dynamicParabolic_le hG _ _ hle⟩

/-- For H in P(c), minimality is equivalent to the irreducibility
test for its projection onto L(c), expressed directly using H. -/
theorem minimalRationalOvergroup_iff (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hc : RationalIn F K c) (hh : H ≤ dynamicParabolic k (k ⊗[F] A₀) c) :
    IsMinimalRationalOvergroup F K H (dynamicParabolic k (k ⊗[F] A₀) c) ↔
      RationalIrreducibleInLevi F K H c :=
  ⟨fun hm => hm.irreducible hc, fun hi => hi.minimalOvergroup hG hc hh⟩

/-- Proposition 5.5(ii) from left to right, for arbitrary K. -/
theorem RelativeCocharacterCriterionOver.irreducibleInMinimalLevi
    (hG : IsReductive k (Spec[k] (k ⊗[F] A₀))) (h : RelativeCocharacterCriterionOver F K H)
    (hc : RationalIn F K c) (hm : IsMinimalRationalLevi F K H (dynamicLevi k (k ⊗[F] A₀) c)) :
    RationalIrreducibleInLevi F K H c :=
  (hm.cr_iff_irreducible hc).mp (h.inLevi hG hc hm.prop.2)

/-- Theorem 5.6(i) implies (iii) for the cocharacter formulation.
No connectedness or assumption on K is needed. -/
theorem RelativeCocharacterCriterionOver.exists_irreducibleInLevi
    (hG : IsReductive k (Spec[k] (k ⊗[F] A₀))) (h : RelativeCocharacterCriterionOver F K H) :
    ∃ c : Cocharacter k (Spec[k] (k ⊗[F] A₀)), RationalIn F K c ∧ H ≤ dynamicLevi k (k ⊗[F] A₀) c ∧ RationalIrreducibleInLevi F K H c := by
  have := Algebra.FiniteType.isNoetherianRing k (k ⊗[F] A₀)
  obtain ⟨c, hc, hm⟩ := exists_minimal_rational_levi (F := F) (K := K) (H := H)
  exact ⟨c, hc, hm.prop.2, h.irreducibleInMinimalLevi hG hc hm⟩

end AlgebraicGeometry.GroupScheme
