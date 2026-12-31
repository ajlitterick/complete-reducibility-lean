import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.AdjointExample.TestMatrices

/-! # Weights in a parabolic containing each conjugated adjoint subgroup -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix TensorProduct
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.AdjointExample

variable {k : Type u} [Field k] [CharP k 2]

theorem upper_entries (t : kˣ) (A : SL k) :
    test t A (upper k) 1 2 = (A.val.val 0 0)^2 ∧
    test t A (upper k) 2 1 = (A.val.val 1 0)^2 ∧
    test t A (upper k) 0 2 = (t : k) * A.val.val 0 0 := by
  simp only [test_val,adj_upper,scalarBlock,inv_two]
  simp [Matrix.mul_apply,Fin.sum_univ_three]
  constructor
  · linear_combination CharTwo.add_self_eq_zero (A.val.val 0 0 * A.val.val 0 1)
  · linear_combination CharTwo.add_self_eq_zero (A.val.val 1 0 * A.val.val 1 1)

theorem lower_entries (t : kˣ) (A : SL k) :
    test t A (lower k) 1 2 = (A.val.val 0 1)^2 ∧
    test t A (lower k) 2 1 = (A.val.val 1 1)^2 ∧
    test t A (lower k) 0 2 = (t : k) * A.val.val 0 1 := by
  simp only [test_val,adj_lower,scalarBlock,inv_two]
  simp [Matrix.mul_apply,Fin.sum_univ_three]
  constructor
  · linear_combination CharTwo.add_self_eq_zero (A.val.val 0 0 * A.val.val 0 1)
  · linear_combination CharTwo.add_self_eq_zero (A.val.val 1 0 * A.val.val 1 1)

/-- The two lower weights must agree and the weight of the distinguished
line is at least their common value. -/
theorem constraints (t : kˣ) (A : SL k) (v : Fin 3 → ℤ)
    (h : ∀ (C : SL k) (i j : Fin 3), v i < v j → test t A C i j = 0) :
    v 1 = v 2 ∧ v 2 ≤ v 0 := by
  obtain ⟨hu,hv,hw⟩ := upper_entries t A
  obtain ⟨hl,hm,hn⟩ := lower_entries t A
  have hd := det_one A
  constructor
  · rcases lt_trichotomy (v 1) (v 2) with hx|hx|hx
    · rw [h _ _ _ hx] at hu hl
      have ha := sq_eq_zero_iff.mp hu.symm
      have hb := sq_eq_zero_iff.mp hl.symm
      simp [ha,hb] at hd
    · exact hx
    · rw [h _ _ _ hx] at hv hm
      have ha := sq_eq_zero_iff.mp hv.symm
      have hb := sq_eq_zero_iff.mp hm.symm
      simp [ha,hb] at hd
  · by_contra! hx
    rw [h _ _ _ hx] at hw hn
    have ha := (mul_eq_zero.mp hw.symm).resolve_left t.ne_zero
    have hb := (mul_eq_zero.mp hn.symm).resolve_left t.ne_zero
    simp [ha,hb] at hd

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.AdjointExample
