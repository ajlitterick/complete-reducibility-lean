import Papers.OnRelativeCompleteReducibility.Examples.RealForms.RealMonomial
import Papers.OnRelativeCompleteReducibility.GL.Weights.WeightOrder
import Papers.OnRelativeCompleteReducibility.Examples.RealForms.RealTransport

/-! # The parabolics of the normaliser of two conjugate lines -/

open CategoryTheory AlgebraicGeometry WithConv Matrix
open scoped MonoidalCategory MonObj TensorProduct ComplexConjugate

namespace AlgebraicGeometry.GroupScheme.RealForm.Monomial

open CyclicOpposition

theorem twist_diagonal (x : CPoint D) :
    (ρ (twist x)).val 0 0 = conj ((ρ x).val 1 1) := by
  rw [twist_eq, swap_inv, Units.val_mul, Units.val_mul, swap_matrix]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, GeneralLinearGroup.map_apply]
  norm_num

theorem twist_off_diagonal (x : CPoint D) :
    (ρ (twist x)).val 0 1 = conj ((ρ x).val 1 0) := by
  rw [twist_eq, swap_inv, Units.val_mul, Units.val_mul, swap_matrix]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, GeneralLinearGroup.map_apply]
  norm_num

theorem eval_diagonal (w : Fin 2 → ℤ) (t : ℂˣ) (i : Fin 2) :
    (ρ (cocharEval (k := ℂ) (weights ℂ w) t)).val i i = (t : ℂ) ^ w i := by
  unfold ρ weights cocharOfWeightsWt
  rw [MonoidHom.comp_apply, kPointsPullHom_cocharEval_cocharRestrict,
    MulEquiv.coe_toMonoidHom]
  unfold cocharEval
  rw [GL.matrix_cocharOfWeights, Matrix.diagonal_apply_eq]
  change laurentEvalT ℂ t (AddMonoidAlgebra.single (w i) 1) = _
  rw [laurentEvalT_single, smul_eq_mul, mul_one]

theorem mem_iff (x : CPoint D) (w : Fin 2 → ℤ) :
    Spec.mapMulEquiv x ∈ dynamicParabolic ℂ D (weights ℂ w) ↔
      GL.ofMatrix ℂ (ρ x) ∈ dynamicParabolic ℂ (GLHopf ℂ _) (GL.cocharOfWeights ℂ w) := by
  rw [mem_parabolic_weights_iff, matrixOf_eq]

/-- The cocharacter of weights 1 and 0 defines the diagonal torus. -/
noncomputable abbrev split := weights ℂ ![1, 0]

theorem mem_split (x : CPoint D) :
    Spec.mapMulEquiv x ∈ dynamicParabolic ℂ D split ↔
      (ρ x).val 0 1 = 0 ∧ (ρ x).val 1 0 = 0 := by
  obtain ⟨d, r, hr⟩ := exists_monomial_of_mem_matrices (mem x)
  rw [mem_iff, hr, GL.monomial_mem_dynamicParabolic_iff,
    GL.monomialMatrix_apply, GL.monomialMatrix_apply]
  change (∀ i, (![1, 0] : Fin 2 → ℤ) (i + r) = (![1, 0] : Fin 2 → ℤ) i) ↔
    (if (0 : Fin 2) + r = 1 then (d 0 : ℂ) else 0) = 0 ∧
    (if (1 : Fin 2) + r = 0 then (d 1 : ℂ) else 0) = 0
  fin_cases r <;> norm_num [Fin.forall_fin_two]

theorem split_ne_top : dynamicParabolic ℂ D split ≠ ⊤ := by
  obtain ⟨x, hx⟩ := exists_of_mem swap_mem
  intro h
  have he := ((mem_split x).mp (h.ge (Subgroup.mem_top _))).1
  rw [hx, swap_matrix] at he
  exact one_ne_zero he

theorem split_stable (x : CPoint D) (hx : Spec.mapMulEquiv x ∈ dynamicParabolic ℂ D split) :
    Spec.mapMulEquiv (twist x) ∈ dynamicParabolic ℂ D split := by
  rw [mem_split] at hx ⊢
  refine ⟨by rw [twist_off_diagonal, hx.2, map_zero], ?_⟩
  rw [twist_eq, swap_inv, Units.val_mul, Units.val_mul, swap_matrix]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, GeneralLinearGroup.map_apply, hx.1]
  norm_num

/-- At a single real argument of infinite multiplicative order the
two weights of a real cocharacter are forced to agree. -/
theorem parabolic_eq_top_of_fixed (c : Cocharacter ℂ (Spec[ℂ] D))
    (h : ∀ t : ℂˣ, conj (t : ℂ) = t → twist (cocharEval (k := ℂ) c t) =
      cocharEval (k := ℂ) c t) : dynamicParabolic ℂ D c = ⊤ := by
  obtain ⟨w, rfl⟩ := exists_weights c
  let t : ℂˣ := Units.mk0 2 (by norm_num)
  have ht : (t : ℂ) = 2 := rfl
  have he := twist_diagonal (cocharEval (k := ℂ) (weights ℂ w) t)
  rw [h t (by rw [ht, map_ofNat]), eval_diagonal, eval_diagonal, ht, map_zpow₀] at he
  have hw : w 0 = w 1 := by
    apply zpow_right_injective₀ (a := (2 : ℝ)) (by norm_num) (by norm_num)
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_zpow, Complex.ofReal_ofNat, map_ofNat] using he
  have hc (i : Fin 2) : w i = w 1 := by fin_cases i; exact hw; rfl
  apply top_unique
  intro p _
  obtain ⟨x, rfl⟩ := (Spec.mapMulEquiv (R := ℂ) (S := D) (T := ℂ)).surjective p
  obtain ⟨d, r, hr⟩ := exists_monomial_of_mem_matrices (mem x)
  rw [mem_iff, hr, GL.monomial_mem_dynamicParabolic_iff]
  exact fun i => (hc _).trans (hc i).symm

end AlgebraicGeometry.GroupScheme.RealForm.Monomial
