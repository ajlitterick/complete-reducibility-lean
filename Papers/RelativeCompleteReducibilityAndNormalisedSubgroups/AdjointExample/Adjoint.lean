import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.AdjointExample.Parameters

/-! # The two characteristic-two copies of the adjoint group of type A₁ -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix TensorProduct
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.AdjointExample

variable {k : Type u} [Field k] [CharP k 2]

/-- Conjugation on trace-zero matrices `!![x,y;z,x]` in characteristic
two, in the order x,y,z. -/
noncomputable def adj (g : SL k) : Matrix (Fin 3) (Fin 3) k :=
  !![1,g.val.val 0 0 * g.val.val 1 0,g.val.val 0 1 * g.val.val 1 1;
     0,(g.val.val 0 0)^2,(g.val.val 0 1)^2;
     0,(g.val.val 1 0)^2,(g.val.val 1 1)^2]

theorem det_one (g : SL k) :
    g.val.val 0 0 * g.val.val 1 1 + g.val.val 0 1 * g.val.val 1 0 = 1 := by
  have h := (mem_slGroup_iff k _).mp g.property
  rwa [Matrix.det_fin_two,CharTwo.sub_eq_add] at h

omit [CharP k 2] in
theorem adj_one : adj (1 : SL k) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adj]

private theorem cross (g : SL k) (x y : k) :
    (g.val.val 0 0*x + g.val.val 0 1*y) * (g.val.val 1 0*x + g.val.val 1 1*y) =
      x*y + g.val.val 0 0*g.val.val 1 0*x^2 + g.val.val 0 1*g.val.val 1 1*y^2 := by
  linear_combination x*y * det_one g

theorem adj_mul (g h : SL k) : adj (g*h) = adj g * adj h := by
  simp only [adj,Matrix.mul_fin_three,Subgroup.coe_mul,Units.val_mul,Matrix.mul_apply,
    Fin.sum_univ_two,add_pow_char _ _ 2,mul_pow,cross,zero_mul,mul_zero,one_mul,add_zero,zero_add]

/-- A representation given directly by a matrix multiplication formula. -/
def unitsOfMatrices {Γ : Type u} [Group Γ] {n : Type} [Fintype n] [DecidableEq n]
    (F : Γ → Matrix n n k) (h₁ : F 1 = 1) (hm : ∀ g h, F (g*h) = F g * F h) :
    Γ →* Matrix.GeneralLinearGroup n k where
  toFun g := ⟨F g,F g⁻¹,by rw [← hm,mul_inv_cancel,h₁],by rw [← hm,inv_mul_cancel,h₁]⟩
  map_one' := Units.ext h₁
  map_mul' g h := Units.ext (hm g h)

noncomputable def adjoint (k : Type u) [Field k] [CharP k 2] : SL k →* Matrix.GeneralLinearGroup (Fin 3) k :=
  unitsOfMatrices adj adj_one adj_mul

theorem adjoint_val (g : SL k) : (adjoint k g).val = adj g := rfl

theorem regular_adj [IsAlgClosed k] (i j : Fin 3) :
    (special k).Regular fun g => (adjoint k g).val i j := by
  fin_cases i <;> fin_cases j
  · exact (special k).regular_const 1
  · exact (regular_entry k 0 0).mul (regular_entry k 1 0)
  · exact (regular_entry k 0 1).mul (regular_entry k 1 1)
  · exact (special k).regular_const 0
  · exact (regular_entry k 0 0).sq
  · exact (regular_entry k 0 1).sq
  · exact (special k).regular_const 0
  · exact (regular_entry k 1 0).sq
  · exact (regular_entry k 1 1).sq

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.AdjointExample
