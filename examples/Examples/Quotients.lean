import AlgGroups.Quotients

/-! # The point group of a smooth quotient -/

open AlgebraicGeometry.GroupScheme

namespace Examples

universe u

/-- Apply the first isomorphism theorem to the quotient morphism.
The scheme kernel has the prescribed vanishing ideal as well. -/
theorem quotientPoints {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A]
    [HopfAlgebra k A] [Algebra.FiniteType k A] [IsReduced A]
    (H : Subgroup (GPoints k A)) [H.Normal] (hH : IsZariskiClosedPoints H) :
    ∃ (B : Type u) (_ : CommRing B) (_ : HopfAlgebra k B) (π : B →ₐc[k] A),
      kerIdeal π = vanishingIdeal k A H ∧ Nonempty ((GPoints k A ⧸ H) ≃* GPoints k B) := by
  obtain ⟨B, _, _, _, _, π, hs, hk, hi⟩ := SmoothQuotient.exists_quotient H hH
  refine ⟨B, _, _, π, hi, ?_⟩
  subst H
  exact ⟨QuotientGroup.quotientKerEquivOfSurjective (kPointsPullHom π) hs⟩

-- The quotient has the prescribed kernel on points and on schemes.
-- Its action pulls back to the original rational representation.
theorem descendRepresentation {k A V : Type u} [Field k] [IsAlgClosed k]
    [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsReduced A]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (H : Subgroup (GPoints k A)) [H.Normal] (hH : IsZariskiClosedPoints H)
    (ρ : Representation k (GPoints k A) V) (hρ : IsRational ρ)
    (htriv : ∀ g ∈ H, ρ g = 1) :
    ∃ (B : Type u) (_ : CommRing B) (_ : HopfAlgebra k B)
      (π : B →ₐc[k] A) (σ : Representation k (GPoints k B) V),
      Function.Surjective (pullOnPoints k π) ∧ (pullOnPoints k π).ker = H ∧
      kerIdeal π = vanishingIdeal k A H ∧ IsRational σ ∧ σ.comp (pullOnPoints k π) = ρ := by
  obtain ⟨B, _, _, _, _, π, hs, hk, hi⟩ := SmoothQuotient.exists_quotient H hH
  have hπ : kerIdeal π = vanishingIdeal k A (kPointsPullHom π).ker := by
    rw [hk]
    exact hi
  obtain ⟨σ, hσ, he⟩ := rational_quotient π hs hπ ρ hρ (fun g hg => htriv g (hk ▸ hg))
  refine ⟨B, inferInstance, inferInstance, π, σ, ?_⟩
  rw [← kPointsPullHom_eq_pullOnPoints π]
  exact ⟨hs, hk, hi, hσ, MonoidHom.ext he⟩

end Examples
