import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.AdjointExample.Relative

/-! # The opposite central weights in the two summands -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix TensorProduct
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.AdjointExample

open «GL»

variable {k : Type u} [Field k] [IsAlgClosed k]
local notation "A₆" => GLHopf k IX
local notation "I" => matrixGroupIdeal k IX (actor k)

/-- Positive on the first distinguished line and negative on the second. -/
def delta : IX → ℤ
  | .inl i => if i = 0 then 1 else 0
  | .inr i => if i = 0 then -1 else 0

theorem delta_factors : CocharFactorsThrough I (cocharOfWeights k delta) := by
  apply cocharFactorsThrough_cocharOfWeights_wt ![1,0,0] _ _ _ actor_torus
  rintro (i|i)
  · change _ = profile ![1,0,0] (.inl i)
    rw [show profile ![1,0,0] (.inl i) = _ from congrFun (profile_left _) i]
    fin_cases i <;> simp [delta]
  · change _ = profile ![1,0,0] (.inr i)
    rw [show profile ![1,0,0] (.inr i) = _ from congrFun (profile_right _) i]
    fin_cases i <;> simp [delta]

omit [IsAlgClosed k] in
theorem actor_le_levi : geom (actor k) ≤ dynamicLevi k A₆ (cocharOfWeights k delta) := by
  rintro _ ⟨_,⟨⟨t,B,C⟩,rfl⟩,rfl⟩
  rw [MulEquiv.coe_toMonoidHom,mem_dynamicLevi_cocharOfWeights_iff,
    actorRep_val,blocks_val,singleBlock_val,singleBlock_val]
  rintro (i|i) (j|j)
  · fin_cases i <;> fin_cases j <;> simp [delta,scalarBlock]
  · simp
  · simp
  · fin_cases i <;> fin_cases j <;> simp [delta,scalarBlock]

variable [CharP k 2]

omit [IsAlgClosed k] in
theorem first_le_parabolic :
    geom (first k) ≤ dynamicParabolic k A₆ (cocharOfWeights k delta) := by
  rintro _ ⟨_,⟨C,rfl⟩,rfl⟩
  rw [MulEquiv.coe_toMonoidHom,mem_dynamicParabolic_cocharOfWeights_iff,firstRep_val,
    blocks_val,adjoint_val]
  rintro (i|i) (j|j)
  · fin_cases i <;> fin_cases j <;> simp [delta,adj]
  · simp
  · simp
  · fin_cases i <;> fin_cases j <;> simp [delta]

omit [IsAlgClosed k] in
theorem first_not_le_levi :
    ¬ geom (first k) ≤ dynamicLevi k A₆ (cocharOfWeights k delta) := by
  intro h
  have hx := h (show ofMatrix k (firstRep k (upper k)) ∈ geom (first k) from
    ⟨_,⟨_,rfl⟩,rfl⟩)
  rw [mem_dynamicLevi_cocharOfWeights_iff,firstRep_val,blocks_val,adjoint_val,adj_upper] at hx
  exact one_ne_zero (hx (.inl 0) (.inl 2) (by decide))

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.AdjointExample
