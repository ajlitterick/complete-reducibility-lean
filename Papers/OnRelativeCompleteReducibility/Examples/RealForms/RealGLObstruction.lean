import Papers.OnRelativeCompleteReducibility.Examples.RealForms.RealGLMaximal

/-! # A maximal parabolic over ℝ which is not geometrically maximal -/

open CategoryTheory AlgebraicGeometry WithConv Matrix
open scoped MonoidalCategory MonObj TensorProduct ComplexConjugate

namespace AlgebraicGeometry.GroupScheme.RealForm.WeilGL

variable {n : ℕ}

variable {R : Type} [CommRing R] [HopfAlgebra ℝ R] {e : (ℂ ⊗[ℝ] R) ≃ₐc[ℂ] Coord n}
  {P Q : Subgroup (Pt n)} {U V : Subgroup (Points (Spec[ℂ] (ℂ ⊗[ℝ] R)) (baseSpec ℂ))}

variable [Algebra.FiniteType ℝ R]

/-- Every two-weight flag supplies an example in the real form. -/
theorem of_two_weights (ht : ∀ x, Paired e.toBialgHom x (twist x))
    (w : Fin n → ℤ) (hw : ∃ i j, w i < w j ∧ ∀ a, w a = w i ∨ w a = w j) :
    ∃ U : Subgroup (Points (Spec[ℂ] (ℂ ⊗[ℝ] R)) (baseSpec ℂ)), IsMaximalRationalParabolic ℝ (ambient R) U ∧
      ¬ IsMaximalRelativeRParabolic ℂ (ℂ ⊗[ℝ] R) (ambient R) U ∧
      ∃ V, IsRParabolic ℂ (ℂ ⊗[ℝ] R) V ∧ U < V ∧ V < ⊤ := by
  have hm := (GL.maximal_iff_two_weights (k := ℂ) w).mpr hw
  have hr := (maximal_iff ht hm.1.1.isRParabolic).mpr hm
  exact ⟨_, hr, not_geometric_maximal ht hr.1.1, strict_overgroup ht hr.1.1 hr.1.2⟩

/-- Counterexample to the equality of the family of maximal rational
parabolics with the rational members of the geometric maximal family
asserted just before Theorem 5.6. Here G = K is connected reductive. -/
theorem maximality_counterexample :
    ∃ (R : Type) (_ : CommRing R) (_ : HopfAlgebra ℝ R) (_ : Algebra.FiniteType ℝ R),
      IsReductive ℂ (Spec[ℂ] (ℂ ⊗[ℝ] R)) ∧ ConnectedSpace (Spec ↧(ℂ ⊗[ℝ] R)) ∧
      (ambient R).IsReductive ℂ ∧ IsDefinedOver ℝ ((ambient R).pointsSubgroup (baseSpec ℂ)) ∧
      ∃ U : Subgroup (Points (Spec[ℂ] (ℂ ⊗[ℝ] R)) (baseSpec ℂ)), IsMaximalRationalParabolic ℝ (ambient R) U ∧
        ¬ IsMaximalRelativeRParabolic ℂ (ℂ ⊗[ℝ] R) (ambient R) U ∧
        ∃ V, IsRParabolic ℂ (ℂ ⊗[ℝ] R) V ∧ U < V ∧ V < ⊤ := by
  obtain ⟨R, hR, hH, hf, e, ht⟩ := model 2
  have hg := reductive_model e (reductive 2)
  refine ⟨R, hR, hH, hf, hg, connected e, hg, defined_ambient e, of_two_weights ht ![1, 0] ?_⟩
  exact ⟨1, 0, by decide, by decide⟩

end AlgebraicGeometry.GroupScheme.RealForm.WeilGL
