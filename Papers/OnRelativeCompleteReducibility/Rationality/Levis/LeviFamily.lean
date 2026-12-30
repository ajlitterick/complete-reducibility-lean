import Papers.OnRelativeCompleteReducibility.Rationality.Levis.LeviTests

/-! # Relative complete reducibility and irreducibility in a rational Levi -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

section Definitions

variable (F) (K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))) (H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k)))
  (c₀ : Cocharacter F (Spec[F] A₀))

/-- Definition 5.1 in L with respect to the scheme intersection K ∩ L.
Use the base change of the quotient over F. -/
def IsRelativelyCompletelyReducibleInLeviOver : Prop :=
  let I := dynamicLeviIdeal F A₀ c₀
  IsRelativelyGCompletelyReducibleOver (k := k) (A₀ := A₀ ⧸ I) F
      (K.preimage (scalarQuotient F k I)) (H.comap (affinePoints (A := (k ⊗[F] A₀)) (scalarQuotient F k I)))

/-- Relative irreducibility over F inside the same Levi. -/
def IsRelativelyIrreducibleInLeviOver : Prop :=
  let I := dynamicLeviIdeal F A₀ c₀
  IsRelativelyGIrreducibleOver (k := k) (A₀ := A₀ ⧸ I) F
      (K.preimage (scalarQuotient F k I)) (H.comap (affinePoints (A := (k ⊗[F] A₀)) (scalarQuotient F k I)))

end Definitions

variable {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))} {c d e : Cocharacter k (Spec[k] (k ⊗[F] A₀))}
  {P Q H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

variable [IsAlgClosed k] [Algebra.FiniteType F A₀]
  {c₀ : Cocharacter F (Spec[F] A₀)}

theorem relativeCR_inLeviOver_iff (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hf : IsDefinedOver F (K.pointsSubgroup (baseSpec k)))
    (hc : (cocharExt k c₀).hom ∈ K.pointsSubgroup (Gm k))
    (hh : H ≤ dynamicLevi k (k ⊗[F] A₀) (cocharExt k c₀)) :
    IsRelativelyCompletelyReducibleInLeviOver F K H c₀ ↔
      RationalCRInLevi F K H (cocharExt k c₀) := by
  exact quotient_relativeCR_iff_inLevi (dynamicLeviIdeal F A₀ c₀) hG hf
    ⟨⟨c₀, rfl⟩, hc⟩ (dynamicLeviIdeal_cocharExt k c₀) hh

theorem relativeIrreducible_inLeviOver_iff [ConnectedSpace (Spec ↧(k ⊗[F] A₀))]
    (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hf : IsDefinedOver F (K.pointsSubgroup (baseSpec k)))
    (hc : (cocharExt k c₀).hom ∈ K.pointsSubgroup (Gm k))
    (hh : H ≤ dynamicLevi k (k ⊗[F] A₀) (cocharExt k c₀)) :
    IsRelativelyIrreducibleInLeviOver F K H c₀ ↔
      RationalIrreducibleInLevi F K H (cocharExt k c₀) := by
  exact quotient_relativeIrreducible_iff_inLevi (dynamicLeviIdeal F A₀ c₀) hG hf
    ⟨⟨c₀, rfl⟩, hc⟩ (dynamicLeviIdeal_cocharExt k c₀) hh

end AlgebraicGeometry.GroupScheme
