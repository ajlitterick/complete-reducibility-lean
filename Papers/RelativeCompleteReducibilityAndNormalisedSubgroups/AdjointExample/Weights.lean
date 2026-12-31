import AlgGroups.Structure.MatrixGroup.GLWeightTorus
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.AdjointExample.Reductive

/-! # The diagonal torus in the actor of BMRT Example 5.7 -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix TensorProduct
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.AdjointExample

open ClassicalRoots

/-- The three independent coordinates are x₁, the SL₂ diagonal in the
first summand and the SL₂ diagonal in the second. -/
def weights : IX → Fin 3 → ℤ
  | .inl i => ![eps 0,eps 1,-eps 1] i
  | .inr i => ![-eps 0,eps 2,-eps 2] i

theorem generates : AddSubgroup.closure (Set.range weights) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rw [← sum_smul_eps v]
  apply AddSubgroup.sum_mem
  intro i _
  apply AddSubgroup.zsmul_mem
  apply AddSubgroup.subset_closure
  fin_cases i
  · exact ⟨.inl 0,rfl⟩
  · exact ⟨.inl 1,rfl⟩
  · exact ⟨.inr 1,rfl⟩

theorem distinct : Function.Injective weights := by
  rintro (i|i) (j|j) <;> fin_cases i <;> fin_cases j <;> decide

variable {k : Type u} [Field k]

noncomputable def diag2 (t : kˣ) : SL k :=
  ⟨Matrix.GeneralLinearGroup.diagonal ![t,t⁻¹],by
    rw [mem_slGroup_iff]
    change (Matrix.diagonal fun i => (![t,t⁻¹] i : kˣ).val).det = 1
    rw [Matrix.det_diagonal,Fin.prod_univ_two]
    simp⟩

theorem diagonal_of_off (A : SL k) (h₁ : A.val.val 0 1 = 0) (h₂ : A.val.val 1 0 = 0) :
    ∃ t : kˣ, A = diag2 t := by
  have hd := (mem_slGroup_iff k _).mp A.property
  rw [Matrix.det_fin_two,h₁,zero_mul,sub_zero] at hd
  let t : kˣ := ⟨A.val.val 0 0,A.val.val 1 1,hd,(mul_comm _ _).trans hd⟩
  refine ⟨t,Subtype.ext (Units.ext ?_)⟩
  change A.val.val = Matrix.diagonal (fun i => (![t,t⁻¹] i : kˣ).val)
  ext i j
  fin_cases i <;> fin_cases j
  · rw [Matrix.diagonal_apply_eq];rfl
  · rw [Matrix.diagonal_apply_ne _ (by decide)];exact h₁
  · rw [Matrix.diagonal_apply_ne _ (by decide)];exact h₂
  · rw [Matrix.diagonal_apply_eq];rfl

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.AdjointExample
