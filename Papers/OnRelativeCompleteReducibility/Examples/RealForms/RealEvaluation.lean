import Papers.OnRelativeCompleteReducibility.Rationality.Descent.Evaluation
import Papers.OnRelativeCompleteReducibility.Examples.RealForms.RealTransport

/-! # Real cocharacters from a single complex point -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct ComplexConjugate

namespace AlgebraicGeometry.GroupScheme.RealForm

variable {R A : Type} [CommRing R] [CommRing A]

variable [HopfAlgebra ℝ R] [HopfAlgebra ℂ A]

noncomputable abbrev twoUnit : ℝˣ := Units.mk0 2 (by norm_num)

theorem two_infinite : Function.Injective (fun m : ℤ => twoUnit ^ m) := by
  intro m n h
  apply zpow_right_injective₀ (a := (2 : ℝ)) (by norm_num) (by norm_num)
  have hv := congrArg Units.val h
  rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val] at hv
  exact hv

theorem ground_two : (groundUnit ℂ twoUnit : ℂ) = 2 := map_ofNat (algebraMap ℝ ℂ) 2

theorem real_iff_fixed_two {e : (ℂ ⊗[ℝ] R) ≃ₐc[ℂ] A} {τ : CPoint A → CPoint A}
    (ht : ∀ x, Paired e.toBialgHom x (τ x)) (c : Cocharacter ℂ (Spec[ℂ] A)) :
    RationalCochar (k := ℂ) (A₀ := R) ℝ (cocharPush (k := ℂ) (B := (ℂ ⊗[ℝ] R)) e.toBialgHom c) ↔
      τ (cocharEval (k := ℂ) c (groundUnit ℂ twoUnit)) =
        cocharEval (k := ℂ) c (groundUnit ℂ twoUnit) := by
  refine ⟨fun hc => fixed_eval ht (d := c) hc (by rw [ground_two, map_ofNat]), fun h => ?_⟩
  rw [rationalCochar_iff_eval_one (k := ℂ) (A₀ := R) two_infinite, mapMulEquiv_mem_rationalPoints_iff]
  intro a
  have he := ht (cocharEval (k := ℂ) c (groundUnit ℂ twoUnit)) a
  rw [h] at he
  rw [cocharEval_apply, cocharAlg_cocharPush]
  exact Complex.conj_eq_iff_real.mp he.symm

end AlgebraicGeometry.GroupScheme.RealForm
