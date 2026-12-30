import Papers.OnRelativeCompleteReducibility.Examples.RealForms.UnitaryBlocks
import Papers.OnRelativeCompleteReducibility.Examples.RealForms.RealDualWeights
import Papers.OnRelativeCompleteReducibility.Examples.Components.TwoBlockOvergroups

/-! # A real representative of H and the obstruction at Q -/

open CategoryTheory AlgebraicGeometry WithConv Matrix
open scoped MonoidalCategory MonObj TensorProduct ComplexConjugate

namespace AlgebraicGeometry.GroupScheme.RealForm.UnitaryBlocks

open TwoBlocks

theorem eval_entry (w : Fin 4 → ℤ) (t : ℂˣ) (i j : Fin 4) :
    (ρ (cocharEval (k := ℂ) (TwoBlocks.diagChar ℂ w) t)).val i j =
      if i = j then (t : ℂ) ^ w i else 0 := by
  unfold ρ TwoBlocks.diagChar cocharOfWeightsWt
  rw [MonoidHom.comp_apply, kPointsPullHom_cocharEval_cocharRestrict,
    MulEquiv.coe_toMonoidHom]
  unfold cocharEval
  rw [GL.matrix_cocharOfWeights, diagonal_apply]
  split
  · change laurentEvalT ℂ t (AddMonoidAlgebra.single (w i) 1) = _
    rw [laurentEvalT_single, smul_eq_mul, mul_one]
  · rfl

variable {R : Type} [CommRing R] [HopfAlgebra ℝ R] {e : (ℂ ⊗[ℝ] R) ≃ₐc[ℂ] D}

theorem rational_diag_iff (ht : ∀ x, Paired e.toBialgHom x (twist x)) (w : Fin 4 → ℤ) :
    RationalCochar (k := ℂ) (A₀ := R) ℝ
      (cocharPush (k := ℂ) (B := (ℂ ⊗[ℝ] R)) e.toBialgHom (TwoBlocks.diagChar ℂ w)) ↔
      ∀ i, w (σ i) = -w i :=
  rational_dual_weights_iff (σ := σ) ht injective twist_eq (eval_entry w)

def splitWeights : Fin 4 → ℤ := ![1,-1,0,0]

theorem split_eq : dynamicParabolic ℂ D (TwoBlocks.diagChar ℂ splitWeights) = H ℂ := by
  rw [diagChar_parabolic_eq (show splitWeights 2 = splitWeights 3 by decide)]
  change P ℂ 2 1 = H ℂ
  ext z
  obtain ⟨x, rfl⟩ := (Spec.mapMulEquiv (R := ℂ) (S := D) (T := ℂ)).surjective z
  rw [mem_H, mem_P_nonzero x (.inl (by decide : (2 : ℤ) ≠ 0))]
  norm_num

theorem Q_no_real_rep (ht : ∀ x, Paired e.toBialgHom x (twist x))
    {d : Cocharacter ℂ (Spec[ℂ] D)}
    (hd : RationalCochar (k := ℂ) (A₀ := R) ℝ
      (cocharPush (k := ℂ) (B := (ℂ ⊗[ℝ] R)) e.toBialgHom d)) :
    Q ℂ ≠ dynamicParabolic ℂ D d := by
  intro he
  have hl : Q ℂ ≤ dynamicLevi ℂ D d := by
    rw [he]
    simpa only [inf_top_eq] using dynamicParabolic_inf_le_dynamicLevi_of_isRLevi
      (reductive (k := ℂ)) d (Q := ⊤) (fun _ => Subgroup.mem_top _)
      (by rw [inf_top_eq, ← he]; exact Q_isRLevi)
  obtain ⟨w, rfl⟩ := diagChar_of_Q_le_levi (k := ℂ) hl
  have hw := (rational_diag_iff ht w).mp hd
  have h₀ : w 1 = w 0 := weights_eq_of_Q_le (k := ℂ) he.le σ label_σ 0
  have h₁ : w 1 = -w 0 := hw 0
  have h₂ : w 2 = -w 2 := hw 2
  have h₃ : w 3 = -w 3 := hw 3
  have hz : w = 0 := by
    ext i
    fin_cases i
    · exact show w 0 = 0 by omega
    · exact show w 1 = 0 by omega
    · exact show w 2 = 0 by omega
    · exact show w 3 = 0 by omega
  apply Q_proper (k := ℂ)
  rw [he, hz, diagChar_parabolic_eq (by rfl)]
  exact zero_top

end AlgebraicGeometry.GroupScheme.RealForm.UnitaryBlocks
