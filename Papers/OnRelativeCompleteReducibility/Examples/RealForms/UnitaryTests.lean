import Papers.OnRelativeCompleteReducibility.Examples.RealForms.UnitaryOvergroups

/-! # The two tests in Remark 5.8 need not agree on a subgroup -/

open CategoryTheory AlgebraicGeometry WithConv Matrix
open scoped MonoidalCategory MonObj TensorProduct ComplexConjugate

namespace AlgebraicGeometry.GroupScheme.RealForm.UnitaryBlocks

open TwoBlocks

variable {R : Type} [CommRing R] [HopfAlgebra ℝ R] {e : (ℂ ⊗[ℝ] R) ≃ₐc[ℂ] D}

theorem upper_maximal (ht : ∀ x, Paired e.toBialgHom x (twist x)) :
    IsMaximalDefinedParabolic ℝ (ambient R) (upper e) := by
  refine ⟨⟨upper_defined ht, (chain e).2.ne⟩, ?_⟩
  rintro S ⟨hs, hn⟩ hle
  rcases interval e hs.1.isRParabolic hn ((chain e).1.le.trans hle) with h | h
  · exact h.le.trans (chain e).1.le
  · exact h.le

theorem passes_defined (ht : ∀ x, Paired e.toBialgHom x (twist x)) :
    CommonLeviTest ℂ (ℂ ⊗[ℝ] R) (IsMaximalDefinedParabolic ℝ (ambient R)) (lower e) := by
  intro S hs hle
  have he := maximal_defined_above ht hs hle
  subst S
  have hl : IsRLeviOf ℂ (ℂ ⊗[ℝ] R) (upper e ⊓ upper e) (upper e) := by
    rw [inf_idem, upper, transfer_isRLeviOf]
    exact ⟨c ℂ 0 1, rfl, Q_eq_levi⟩
  exact ⟨_, hs, hle, hl, hl⟩

theorem fails_rational (ht : ∀ x, Paired e.toBialgHom x (twist x)) :
    ¬ CommonLeviTest ℂ (ℂ ⊗[ℝ] R) (IsMaximalRationalParabolic ℝ (ambient R)) (lower e) := by
  intro h
  obtain ⟨S, _, hle, hl, _⟩ := h _ (lower_maximal ht) le_rfl
  rw [inf_eq_left.mpr hle] at hl
  obtain ⟨d, -, hd⟩ := hl
  exact H_not_levi ((transfer_isRLevi e).mp ⟨d, hd⟩)

theorem not_CR [Algebra.FiniteType ℝ R] (ht : ∀ x, Paired e.toBialgHom x (twist x)) :
    ¬ IsRelativelyGCompletelyReducibleOver ℝ (ambient R) (lower e) := by
  intro h
  have hG := reductive_model e (reductive (k := ℂ))
  obtain ⟨d, -, he, hl⟩ := h.criterion hG _ (lower_rational ht) le_rfl
  exact H_not_levi ((transfer_isRLevi e).mp
    ⟨d, le_antisymm hl ((dynamicLevi_le_dynamicParabolic _ _ d).trans he.ge)⟩)

set_option maxHeartbeats 600000 in
/-- Even with K = G and H itself a real parabolic, the maximal and
reconstructed tests make different demands in the two formulations.
Each of the two equivalences of Theorem 5.7 still holds separately. -/
theorem tests_differ :
    ∃ (R : Type) (_ : CommRing R) (_ : HopfAlgebra ℝ R) (_ : Algebra.FiniteType ℝ R),
      IsReductive ℂ (Spec[ℂ] (ℂ ⊗[ℝ] R)) ∧ ¬ ConnectedSpace (Spec ↧(ℂ ⊗[ℝ] R)) ∧
      (ambient R).IsReductive ℂ ∧ IsDefinedOver ℝ ((ambient R).pointsSubgroup (baseSpec ℂ)) ∧
      ∃ U V : Subgroup (Points (Spec[ℂ] (ℂ ⊗[ℝ] R)) (baseSpec ℂ)), U < V ∧ IsMaximalRationalParabolic ℝ (ambient R) U ∧
        IsMaximalDefinedParabolic ℝ (ambient R) V ∧ ¬ IsRationalParabolic ℝ (ambient R) V ∧
        IsDefinedOver ℝ U ∧ ¬ IsRelativelyGCompletelyReducibleOver ℝ (ambient R) U ∧
        CommonLeviTest ℂ (ℂ ⊗[ℝ] R) (IsMaximalDefinedParabolic ℝ (ambient R)) U ∧
        CommonLeviTest ℂ (ℂ ⊗[ℝ] R) (IsReconstructedDefinedParabolic ℝ (ambient R)) U ∧
        ¬ CommonLeviTest ℂ (ℂ ⊗[ℝ] R) (IsMaximalRationalParabolic ℝ (ambient R)) U ∧
        ¬ CommonLeviTest ℂ (ℂ ⊗[ℝ] R) (IsReconstructedRationalParabolic ℝ (ambient R)) U := by
  obtain ⟨R, hR, hH, hf, e, ht⟩ := model
  have hG := reductive_model e (reductive (k := ℂ))
  have := isReduced_of_isReductive hG
  have hK : IsDefinedOver ℝ ((ambient R).pointsSubgroup (baseSpec ℂ)) := by
    rw [ambient, ClosedSubgroupScheme.top_pointsSubgroup]
    exact definedOver_top
  have hk : (ambient R).IsReductive ℂ := hG
  have hd : ¬ ConnectedSpace (Spec ↧(ℂ ⊗[ℝ] R)) := by
    intro hc
    have hm := upper_maximal ht
    rw [maximal_defined_eq_rational hG hK] at hm
    exact upper_not_rational ht hm.prop.1
  exact ⟨R, hR, hH, hf, hG, hd, hk, hK, lower e, upper e, (chain e).1, lower_maximal ht, upper_maximal ht,
    upper_not_rational ht, (lower_rational ht).defined, not_CR ht, passes_defined ht,
    (theorem_5_7_defined (H := lower e) hG hk hK).mp (passes_defined ht), fails_rational ht,
    mt (theorem_5_7 (H := lower e) hG hk).mpr (fails_rational ht)⟩

end AlgebraicGeometry.GroupScheme.RealForm.UnitaryBlocks
