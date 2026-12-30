import Papers.OnRelativeCompleteReducibility.Examples.RealForms.HalfTurnGeometry
import Papers.OnRelativeCompleteReducibility.Rationality.Levis.FullLevi

/-! # The rational parabolic family need not inherit reconstruction -/

open CategoryTheory AlgebraicGeometry WithConv Matrix
open scoped MonoidalCategory MonObj TensorProduct ComplexConjugate

namespace AlgebraicGeometry.GroupScheme.RealForm.DualCyclic

open CyclicOpposition

variable {R : Type} [CommRing R] [HopfAlgebra ℝ R] {e : (ℂ ⊗[ℝ] R) ≃ₐc[ℂ] D 8}
  {Q : Subgroup (Points (Spec[ℂ] (ℂ ⊗[ℝ] R)) (baseSpec ℂ))}

theorem rational_test (ht : ∀ x, Paired e.toBialgHom x (twist 4 x))
    {w : Fin 8 → ℤ} (hw : balanced w) : IsRationalParabolic ℝ (ambient R) (test e w) := by
  refine ⟨_, ⟨(rational_weights_iff ht w).mpr hw, ?_⟩, rfl⟩
  rw [ambient, ClosedSubgroupScheme.top_pointsSubgroup]
  exact Subgroup.mem_top _

/-- The rational cocharacter family has just two members. -/
theorem rational_iff (ht : ∀ x, Paired e.toBialgHom x (twist 4 x)) :
    IsRationalParabolic ℝ (ambient R) Q ↔ Q = ⊤ ∨ Q = test e testWeights := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨d, rfl⟩ := exists_push e c
    obtain ⟨w, rfl⟩ := exists_weights d
    by_cases hw : w = 0
    · subst w
      exact .inl (test_top_iff.mpr zero_top)
    · have he := parabolic_test_eq ((rational_weights_iff ht w).mp hc.1) hw
      exact .inr (le_antisymm (test_le_iff.mpr he.le) (test_le_iff.mpr he.ge))
  · rintro (rfl | rfl)
    · rw [← (test_top_iff (e := e)).mpr zero_top]
      exact rational_test ht (by intro i; simp)
    · exact rational_test ht test_balanced

theorem maximal (ht : ∀ x, Paired e.toBialgHom x (twist 4 x)) :
    IsMaximalRationalParabolic ℝ (ambient R) (test e testWeights) := by
  refine ⟨⟨rational_test ht test_balanced, mt test_top_iff.mp
    (ne_top_of_lt test_lt_two)⟩, ?_⟩
  rintro Q ⟨hq, hn⟩ _
  exact (((rational_iff ht).mp hq).resolve_left hn).le

theorem two_not_rational (ht : ∀ x, Paired e.toBialgHom x (twist 4 x)) :
    ¬ IsRationalParabolic ℝ (ambient R) (test e two) := by
  intro h
  rcases (rational_iff ht).mp h with he | he
  · exact P_two_maximal.ne_top (test_top_iff.mp he)
  · exact test_lt_two.not_ge (test_le_iff.mp he.le)

/-- The equality of the reconstructed families asserted before 5.6
fails for disconnected groups. K is the whole group. -/
theorem reconstruction_counterexample :
    ∃ (R : Type) (_ : CommRing R) (_ : HopfAlgebra ℝ R) (_ : Algebra.FiniteType ℝ R),
      IsReductive ℂ (Spec[ℂ] (ℂ ⊗[ℝ] R)) ∧ ¬ ConnectedSpace (Spec ↧(ℂ ⊗[ℝ] R)) ∧
      (ambient R).IsReductive ℂ ∧ IsDefinedOver ℝ ((ambient R).pointsSubgroup (baseSpec ℂ)) ∧
      ∃ Q : Subgroup (Points (Spec[ℂ] (ℂ ⊗[ℝ] R)) (baseSpec ℂ)), IsMaximalRationalParabolic ℝ (ambient R) Q ∧
        IsReconstructedRationalParabolic ℝ (ambient R) Q ∧
        ¬ IsRelativeRParabolic' ℂ (ℂ ⊗[ℝ] R) (ambient R) Q := by
  obtain ⟨R, hR, hH, hf, e, ht⟩ := model (4 : Fin 8) (by decide)
  have hG := reductive_model e cyclic_isReductive
  have := isReduced_of_isReductive hG
  have hK : IsDefinedOver ℝ ((ambient R).pointsSubgroup (baseSpec ℂ)) := by
    rw [ambient, ClosedSubgroupScheme.top_pointsSubgroup]
    exact definedOver_top
  have hd : ¬ ConnectedSpace (Spec ↧(ℂ ⊗[ℝ] R)) := fun h => not_reconstructed e
    ((test_geometric e testWeights).isRelativeRParabolic'_of_connected hG)
  exact ⟨R, hR, hH, hf, hG, hd, hG, hK, _, maximal ht, (maximal ht).reconstructed,
    not_reconstructed e⟩

end AlgebraicGeometry.GroupScheme.RealForm.DualCyclic
