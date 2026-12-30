import Papers.OnRelativeCompleteReducibility.Examples.RealForms.RealCyclicDual
import Papers.OnRelativeCompleteReducibility.GL.Weights.WeightOrder
import Papers.OnRelativeCompleteReducibility.Examples.RealForms.RealDualWeights

/-! # The exact real weights for the dual twist -/

open CategoryTheory AlgebraicGeometry WithConv Matrix
open scoped MonoidalCategory MonObj TensorProduct ComplexConjugate

namespace AlgebraicGeometry.GroupScheme.RealForm.DualCyclic

open CyclicOpposition

variable {n : ℕ} [NeZero n]

theorem eval_entry (w : Fin n → ℤ) (t : ℂˣ) (i j : Fin n) :
    (ρ (cocharEval (k := ℂ) (weights ℂ w) t)).val i j =
      if i = j then (t : ℂ) ^ w i else 0 := by
  unfold ρ weights cocharOfWeightsWt
  rw [MonoidHom.comp_apply, kPointsPullHom_cocharEval_cocharRestrict,
    MulEquiv.coe_toMonoidHom]
  unfold cocharEval
  rw [GL.matrix_cocharOfWeights, diagonal_apply]
  split
  · change laurentEvalT ℂ t (AddMonoidAlgebra.single (w i) 1) = _
    rw [laurentEvalT_single, smul_eq_mul, mul_one]
  · rfl

theorem twist_entry (s : Fin n) (w : Fin n → ℤ) (t : ℂˣ) (ht : conj (t : ℂ) = t) (i j : Fin n) :
    (ρ (twist s (cocharEval (k := ℂ) (weights ℂ w) t))).val i j =
      if i = j then (t : ℂ) ^ (-w (i + s)) else 0 :=
  dual_weight_entry (σ := Equiv.addRight s) (twist_eq s) (eval_entry w) t ht i j

variable {R : Type} [CommRing R] [HopfAlgebra ℝ R] {e : (ℂ ⊗[ℝ] R) ≃ₐc[ℂ] D n} {s : Fin n}

theorem rational_weights_iff (ht : ∀ x, Paired e.toBialgHom x (twist s x)) (w : Fin n → ℤ) :
    RationalCochar (k := ℂ) (A₀ := R) ℝ
      (cocharPush (k := ℂ) (B := (ℂ ⊗[ℝ] R)) e.toBialgHom (weights ℂ w)) ↔
      ∀ i, w (i + s) = -w i :=
  rational_dual_weights_iff (σ := Equiv.addRight s) ht injective (twist_eq s) (eval_entry w)

end AlgebraicGeometry.GroupScheme.RealForm.DualCyclic
