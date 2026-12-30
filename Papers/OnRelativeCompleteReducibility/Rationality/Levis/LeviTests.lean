import Papers.OnRelativeCompleteReducibility.Rationality.Levis.SubgroupTests
import Papers.OnRelativeCompleteReducibility.Rationality.Levis.LeviModel
import Papers.OnRelativeCompleteReducibility.Rationality.Descent.Criterion

/-! # From ambient tests to the actual rational Levi

Here I is a defining ideal of the rational Levi over F. Both relative
tests use the same definitions on the scalar extension of Spec(A₀/I)
as they do on the original group.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

variable {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))} {c d e : Cocharacter k (Spec[k] (k ⊗[F] A₀))}
  {P Q H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

variable (I : Ideal A₀) [I.IsHopfIdeal F]

theorem quotient_criterion_iff_inLevi
    (he : dynamicLeviIdeal k (k ⊗[F] A₀) c = extendIdeal F k I) (hh : H ≤ dynamicLevi k (k ⊗[F] A₀) c) :
    RelativeCocharacterCriterionOver (k := k) (A₀ := A₀ ⧸ I) F
      (K.preimage (scalarQuotient F k I)) (H.comap (affinePoints (A := (k ⊗[F] A₀)) (scalarQuotient F k I))) ↔
      RationalCRInLevi F K H c := by
  have hr := affinePoints_range_of_leviIdeal I he
  rw [rational_criterion_preimage_iff I (hh.trans hr.ge), hr, ← he]
  rfl

theorem quotient_irreducible_iff_inLevi
    (he : dynamicLeviIdeal k (k ⊗[F] A₀) c = extendIdeal F k I) (hh : H ≤ dynamicLevi k (k ⊗[F] A₀) c) :
    RelativeIrreducibleCriterionOver (k := k) (A₀ := A₀ ⧸ I) F
      (K.preimage (scalarQuotient F k I)) (H.comap (affinePoints (A := (k ⊗[F] A₀)) (scalarQuotient F k I))) ↔
      RationalIrreducibleInLevi F K H c := by
  have hr := affinePoints_range_of_leviIdeal I he
  rw [rational_irreducible_preimage_iff I (hh.trans hr.ge), hr, ← he]
  rfl

variable [IsAlgClosed k] [Algebra.FiniteType F A₀]

theorem quotient_relativeCR_iff_inLevi (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hf : IsDefinedOver F (K.pointsSubgroup (baseSpec k))) (hc : RationalIn F K c)
    (he : dynamicLeviIdeal k (k ⊗[F] A₀) c = extendIdeal F k I) (hh : H ≤ dynamicLevi k (k ⊗[F] A₀) c) :
    IsRelativelyGCompletelyReducibleOver (k := k) (A₀ := A₀ ⧸ I) F
      (K.preimage (scalarQuotient F k I)) (H.comap (affinePoints (A := (k ⊗[F] A₀)) (scalarQuotient F k I))) ↔
      RationalCRInLevi F K H c := by
  have := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ F I) Ideal.Quotient.mk_surjective
  rw [remark_5_2]
  · exact quotient_criterion_iff_inLevi (K := K) I he hh
  · exact isReductive_scalarQuotient_levi I hG he
  · exact hf.intersection_levi I hc he

theorem quotient_relativeIrreducible_iff_inLevi [ConnectedSpace (Spec ↧(k ⊗[F] A₀))]
    (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hf : IsDefinedOver F (K.pointsSubgroup (baseSpec k))) (hc : RationalIn F K c)
    (he : dynamicLeviIdeal k (k ⊗[F] A₀) c = extendIdeal F k I) (hh : H ≤ dynamicLevi k (k ⊗[F] A₀) c) :
    IsRelativelyGIrreducibleOver (k := k) (A₀ := A₀ ⧸ I) F
      (K.preimage (scalarQuotient F k I)) (H.comap (affinePoints (A := (k ⊗[F] A₀)) (scalarQuotient F k I))) ↔
      RationalIrreducibleInLevi F K H c := by
  have := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ F I) Ideal.Quotient.mk_surjective
  have := isReduced_of_isReductive hG
  have := connectedSpace_scalarQuotient_levi I he
  rw [remark_5_2_irreducible]
  · exact quotient_irreducible_iff_inLevi (K := K) I he hh
  · exact isReductive_scalarQuotient_levi I hG he
  · exact hf.intersection_levi I hc he

end AlgebraicGeometry.GroupScheme
