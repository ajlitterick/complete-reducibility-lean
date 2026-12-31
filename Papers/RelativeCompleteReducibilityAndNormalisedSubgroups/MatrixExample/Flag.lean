import AlgGroups.Structure.Classical.FlagParabolics
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.MatrixExample.Radical

/-! # The isotropic two-step flag in Example 4.10 -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.MatrixExample
open FlagParabolics «GL» Orth

variable {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]

omit [Fintype n] in
theorem line_eq_positive (a b : n) : line k a = levelGE k (flagWeight a b) 1 := by
  rw [line_eq]
  ext v
  rw [mem_levelGE,mem_levelGE]
  apply forall_congr'
  intro i
  unfold lineWeight flagWeight
  split_ifs <;> simp

theorem flag_eq (a b : n) :
    flagParabolic k a b = flagStab {line k a,levelGE k (flagWeight a b) 0} := by
  rw [line_eq_positive a b]
  let w := flagWeight a b
  have hh (i : n) : -1 ≤ w i ∧ w i ≤ 1 := by
    unfold w flagWeight
    split_ifs <;> norm_num
  apply le_antisymm
  · rw [← stable_iff]
    intro W hW x hx v hv
    obtain ⟨g,rfl⟩ := (ofMatrix k).surjective x
    rw [flagParabolic,mem_dynamicParabolic_cocharOfWeights_iff] at hx
    rw [act_matrix]
    have h := (mulVec_levelGE_iff w Set.univ (by simp) g.val).mpr hx
    rcases hW with rfl|rfl
    · exact h 1 trivial v hv
    · exact h 0 trivial v hv
  · unfold flagParabolic
    rw [← flagStab_steps_weights]
    apply flagStab_anti
    intro W hW
    obtain ⟨hb,ht,m,rfl⟩ := (steps_weights w).mp hW
    by_cases hm : m ≤ -1
    · exact (ht (top_unique (fun _ _ => mem_levelGE.mpr fun i hi =>
        (hi.not_ge (hm.trans (hh i).1)).elim))).elim
    by_cases hn : 1 < m
    · apply (hb _).elim
      apply eq_bot_iff.mpr
      intro y hy
      rw [Submodule.mem_bot]
      exact funext fun i => mem_levelGE.mp hy i (lt_of_le_of_lt (hh i).2 hn)
    rcases (show m = 1 ∨ m = 0 by omega) with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl

theorem flag_D {r : ℕ} [NeZero r] :
    flagWeight (.inl (0 : Fin r)) (.inr (0 : Fin r)) = flagNuD r 1 := by
  ext x
  rcases x with i|i
  · simp only [flagWeight,Sum.inl.injEq,Sum.inl_ne_inr,ite_false,flagNuD_inl,flagWt]
    have hz : (0 : Fin r).val = 0 := rfl
    split_ifs <;> first | rfl | omega
  · simp only [flagWeight,Sum.inr.injEq,Sum.inr_ne_inl,ite_false,flagNuD_inr,flagWt]
    have hz : (0 : Fin r).val = 0 := rfl
    split_ifs <;> first | rfl | omega

theorem flag_B {r : ℕ} [NeZero r] :
    flagWeight (some (.inl (0 : Fin r))) (some (.inr (0 : Fin r))) = flagNuB r 1 := by
  ext x
  rcases x with _|x
  · rfl
  · rw [flagNuB_some,← flag_D]
    simp [flagWeight]

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.MatrixExample
