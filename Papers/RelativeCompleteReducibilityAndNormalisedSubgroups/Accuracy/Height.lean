import ReductiveReps.LowHeight.CoxeterRank
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.SL

/-! # The endpoint p = 2h − 2 for SL₂ -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy

variable {k : Type u} [Field k] [IsAlgClosed k]
local notation "T" => slTorusIdeal k 1

local notation "hr" => isReductive_sl k 2
local notation "ht" => isMaxTorusIdeal_slTorus k 1

private theorem roots :
    ∃ α : CharLattice k T, α ∈ rootSet T (isMaxTorusIdeal_slTorus k 1).isTorus ∧
      ∀ β ∈ rootSet T (isMaxTorusIdeal_slTorus k 1).isTorus, β = α ∨ β = -α := by
  let h := isLinearSplit_sl k 1
  let χ (i : Fin 2) : CharLattice k T := wtChi h.closure_eq _ h.le_wtTorusIdeal i
  refine ⟨χ 0 - χ 1,(h.mem_rootSet_iff _).mpr ⟨0,1,by decide,rfl⟩,?_⟩
  intro β hβ
  obtain ⟨i,j,hij,rfl⟩ := (h.mem_rootSet_iff β).mp hβ
  change χ i - χ j = χ 0 - χ 1 ∨ χ i - χ j = -(χ 0 - χ 1)
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact .inl rfl
  · exact .inr (neg_sub _ _).symm
  · exact (hij rfl).elim

/-- For either positive system the maximum root height paired with the
sum of positive coroots is exactly 2. -/
theorem endpoint (b : (reductiveRootDatum T hr ht).Base) :
    IsGreatest (Set.range fun i : rootSet T (isMaxTorusIdeal_slTorus k 1).isTorus =>
      serreHeight T hr ht b i.val) 2 := by
  obtain ⟨α,hα,h⟩ := roots (k := k)
  have : Nonempty (rootSet T (isMaxTorusIdeal_slTorus k 1).isTorus) := ⟨⟨α,hα⟩⟩
  obtain ⟨i,hi⟩ := b.support_nonempty
  have he : serreHeight T hr ht b i.val = 2 := by
    rw [serreHeight_root,b.height_one_of_mem_support hi,mul_one]
  refine ⟨⟨i,he⟩,?_⟩
  rintro _ ⟨j,rfl⟩
  change serreHeight T hr ht b j.val ≤ 2
  have hp : j.val = i.val ∨ j.val = -i.val := by
    rcases h i.val i.property with h₁|h₁
    · rw [h₁]
      exact h _ j.property
    · rw [h₁,neg_neg]
      exact (h _ j.property).symm
  rcases hp with hp|hp
  · rw [hp,he]
  · have hn : serreHeight T hr ht b (-i.val) = -serreHeight T hr ht b i.val := by
      simp [serreHeight,Finset.sum_neg_distrib]
    rw [hp,hn,he]
    decide

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy
