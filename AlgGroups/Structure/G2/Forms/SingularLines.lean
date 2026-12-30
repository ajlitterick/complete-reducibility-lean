import AlgGroups.Structure.G2.Forms.OpenCell

/-! # Normalising split singular lines over any field -/

open Matrix

namespace SplitG2

variable {k : Type*} [Field k]

theorem exists_pivot {x : V k} (hx : q x = 0) (hn : x ≠ 0) :
    ∃ g : Transform k, Preserves g ∧ g x 6 ≠ 0 := by
  by_contra! ht
  have h6 : x 6 = 0 := ht _ preserves_refl
  have h1 : x 1 = 0 := ht _ preserves_cycleA
  have h2 : x 2 = 0 := ht _ (preserves_cycleA.trans preserves_cycleA)
  have h0 : x 0 = 0 := neg_eq_zero.mp (ht _ preserves_swapAB)
  have h5 : x 5 = 0 := neg_eq_zero.mp (ht _ (preserves_cycleA.trans preserves_swapAB))
  have h4 : x 4 = 0 :=
    neg_eq_zero.mp (ht _ ((preserves_cycleA.trans preserves_cycleA).trans preserves_swapAB))
  have h3 : x 3 = 0 := by simpa [q, h6, h1, h2] using hx
  apply hn
  ext i
  fin_cases i <;> simp [h0, h1, h2, h3, h4, h5, h6]

/-- All singular lines are conjugate by explicit form-preserving
operations. No square roots or algebraic closure are used. -/
theorem reduce_line {x : V k} (hx : q x = 0) (hn : x ≠ 0) :
    ∃ g : Transform k, Preserves g ∧ ∃ a : k, a ≠ 0 ∧ g x = a • axis k 0 := by
  obtain ⟨g, hg, h6⟩ := exists_pivot hx hn
  obtain ⟨u, hu, -, he⟩ := reduce_last ((hg.quad _).trans hx) h6
  refine ⟨(g.trans u).trans swapAB, (hg.trans hu).trans preserves_swapAB,
    -g x 6, neg_ne_zero.mpr h6, ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, he, map_smul]
  ext i
  fin_cases i <;> simp [swapAB_apply]

/-- Transitivity on ordered pairs of singular lines paired
nontrivially by the polar form, including in characteristic two. -/
theorem reduce_lines {x y : V k} (hx : q x = 0) (hy : q y = 0) (hb : B x y ≠ 0) :
    ∃ g : Transform k, Preserves g ∧ ∃ a b : k, a ≠ 0 ∧ b ≠ 0 ∧
      g x = a • axis k 0 ∧ g y = b • axis k 6 := by
  have hn : x ≠ 0 := by rintro rfl; simp [B] at hb
  obtain ⟨g, hg, a, ha, he⟩ := reduce_line hx hn
  have h6 : g y 6 ≠ 0 := by
    rw [← hg.pair x y, he, B_comm, B_smul, B_comm, axis_pair] at hb
    exact right_ne_zero_of_mul hb
  obtain ⟨u, hu, hf, hu'⟩ := reduce_last ((hg.quad _).trans hy) h6
  exact ⟨g.trans u, hg.trans hu, a, g y 6, ha, h6,
    by rw [LinearEquiv.trans_apply, he, map_smul, hf], hu'⟩

end SplitG2
