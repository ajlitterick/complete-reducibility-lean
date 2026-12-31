import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.AdjointExample.Blocks

/-! # Two test elements in the adjoint copy of SL₂ -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix TensorProduct
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.AdjointExample

variable {k : Type u} [Field k] [CharP k 2]

/-- The standard upper and lower elementary matrices. -/
noncomputable def upper (k : Type u) [Field k] : SL k :=
  ⟨transvectionGL (show (0 : Fin 2) ≠ 1 by decide) 1,
    (mem_slGroup_iff k _).mpr (det_transvectionGL _ _)⟩

noncomputable def lower (k : Type u) [Field k] : SL k :=
  ⟨transvectionGL (show (1 : Fin 2) ≠ 0 by decide) 1,
    (mem_slGroup_iff k _).mpr (det_transvectionGL _ _)⟩

omit [CharP k 2] in
theorem adj_upper : adj (upper k) = !![(1 : k),0,1;0,1,1;0,0,1] := by
  simp [adj,upper,transvectionGL,Matrix.transvection]

omit [CharP k 2] in
theorem adj_lower : adj (lower k) = !![(1 : k),1,0;0,1,0;0,1,1] := by
  simp [adj,lower,transvectionGL,Matrix.transvection]

theorem inv_two (A : SL k) :
    (A⁻¹).val.val = !![A.val.val 1 1,A.val.val 0 1; A.val.val 1 0,A.val.val 0 0] := by
  let a := A.val.val
  let b := !![a 1 1,a 0 1; a 1 0,a 0 0]
  have he : a * b = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,b]
    · exact det_one A
    · rw [mul_comm (a 0 1),CharTwo.add_self_eq_zero]
    · rw [mul_comm (a 1 1),CharTwo.add_self_eq_zero]
    · rw [mul_comm (a 1 1),mul_comm (a 1 0),add_comm]
      exact det_one A
  change (A⁻¹).val.val = b
  have hi : (A⁻¹).val.val * a = 1 := congrArg (fun x : SL k => x.val.val) (inv_mul_cancel A)
  rw [← mul_one (A⁻¹).val.val,← he,← mul_assoc,hi,one_mul]

/-- The first two columns of the actor supply nonzero entries after
conjugation, even though the actor need not preserve the adjoint copy. -/
noncomputable def test (t : kˣ) (A C : SL k) : Matrix (Fin 3) (Fin 3) k :=
  (singleBlock k (t,A) * adjoint k C * (singleBlock k (t,A))⁻¹).val

theorem test_val (t : kˣ) (A C : SL k) :
    test t A C = scalarBlock t A * adj C * scalarBlock t⁻¹ A⁻¹ := by
  rw [test,← map_inv,Units.val_mul,Units.val_mul,singleBlock_val,adjoint_val]
  rfl

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.AdjointExample
