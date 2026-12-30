import AlgGroups.Structure.G2.Roots.QuadricChart
import AlgGroups.Structure.G2.Forms.PairedAxes

/-! # Root operations on paired singular lines -/

open Matrix

namespace SplitG2

variable {k : Type*} [Field k] {S : Subgroup (Transform k)} {x y : V k} {g : Transform k}

/-- A unit parameter in a single positive root suffices to get
a first-coordinate pivot on any nonzero null vector. -/
lemma ContainsRoots.pivot (h : ContainsRoots S) (hq : q x = 0) (hn : x ≠ 0) :
    ∃ u ∈ S, Preserves u ∧ u x 0 ≠ 0 := by
  by_contra! H
  have h0 : x 0 = 0 := H 1 S.one_mem preserves_refl
  have he (d : Direction) : positive d 1 x 0 = 0 :=
    H _ (h d false 1) (preserves_positive d 1)
  have h5 : x 5 = 0 := by simpa [positive,longFirst_apply,h0] using he .longA
  have h4 : x 4 = 0 := by simpa [positive,longSecond_apply,h0] using he .longB
  have h2 : x 2 = 0 := by simpa [positive,shortB_apply,h0] using he .short1
  have h1 : x 1 = 0 := by simpa [positive,shortC_apply,h0] using he .short2
  have h3 : x 3 = 0 := by simpa [q,h0,h4,h5] using hq
  have h6 : x 6 = 0 := by simpa [positive,shortA_apply,h0,h3] using he .short0
  apply hn
  ext i
  fin_cases i <;> simp [h0,h1,h2,h3,h4,h5,h6]

lemma chartWord_axis_zero (p : Fin 5 → k) : chartWord p (axis k 0) = axis k 0 :=
  by rw [axis,chartWord_first]

lemma last_chart (hq : q x = 0) (hn : x 6 ≠ 0) :
    ∃ p : Fin 5 → k, chartWord p (x 6 • axis k 6) = x := by
  let y := (x 6)⁻¹ • x
  have hy : q y = 0 := by unfold y; rw [q_smul,hq,mul_zero]
  have h6 : y 6 = 1 := inv_mul_cancel₀ hn
  refine ⟨parameters y,?_⟩
  rw [map_smul]
  have he := chart_parameters (x := y) hy h6
  unfold chart at he
  rw [axis,he]
  exact smul_inv_smul₀ hn x

lemma first_chart (hq : q x = 0) (hn : x 0 ≠ 0) :
    ∃ p : Fin 5 → k, reverseOp (chartWord p) (x 0 • axis k 0) = x := by
  have hq' : q (swapAB x) = 0 := (preserves_swapAB.quad _).trans hq
  have he : swapAB x 6 = - x 0 := rfl
  obtain ⟨p,hp⟩ := last_chart hq' (he ▸ neg_ne_zero.mpr hn)
  refine ⟨p,?_⟩
  rw [he,neg_smul,← smul_neg] at hp
  rw [reverseOp_apply,map_smul,swap_axis_zero,hp,swap_twice]

private lemma undo {v : Transform k} (h : v x = y) : v⁻¹ y = x :=
  (congrArg v.symm h.symm).trans (v.symm_apply_apply x)

lemma ContainsRoots.reduce_pivot (h : ContainsRoots S) (hq : q x = 0) (hn : x 0 ≠ 0) :
    ∃ u ∈ S, Preserves u ∧ u (x 0 • axis k 0) = x := by
  obtain ⟨p,hp⟩ := first_chart hq hn
  exact ⟨reverseOp (chartWord p),(chartWord_mem h p).2,(chartWord_preserves p).reverseOp,hp⟩

lemma ContainsRoots.reduce_last (h : ContainsRoots S) (hq : q x = 0) (hn : x 6 ≠ 0) :
    ∃ u ∈ S, Preserves u ∧ u (axis k 0) = axis k 0 ∧ u (x 6 • axis k 6) = x := by
  obtain ⟨p,hp⟩ := last_chart hq hn
  exact ⟨chartWord p,(chartWord_mem h p).1,chartWord_preserves p,chartWord_axis_zero p,hp⟩

lemma ContainsRoots.reduce_first (h : ContainsRoots S) (hq : q x = 0) (hn : x ≠ 0) :
    ∃ u ∈ S, Preserves u ∧ ∃ a : k, a ≠ 0 ∧ u x = a • axis k 0 := by
  obtain ⟨v,hv,hp,h0⟩ := h.pivot hq hn
  obtain ⟨r,hr,hrp,he⟩ := h.reduce_pivot ((hp.quad _).trans hq) h0
  refine ⟨_,S.mul_mem (S.inv_mem hr) hv,hrp.inv.mul hp,_,h0,?_⟩
  rw [mul_apply_eq_comp]
  exact undo he

theorem ContainsRoots.reduce_pair (h : ContainsRoots S) (hx : q x = 0) (hy : q y = 0)
    (hb : B x y ≠ 0) :
    ∃ u ∈ S, Preserves u ∧ ∃ a b : k, a ≠ 0 ∧ b ≠ 0 ∧
      u x = a • axis k 0 ∧ u y = b • axis k 6 := by
  have hn : x ≠ 0 := by rintro rfl; simp [B] at hb
  obtain ⟨v,hv,hp,a,ha,he⟩ := h.reduce_first hx hn
  have h6 : v y 6 ≠ 0 := by
    rw [← hp.pair,he,B_comm,B_smul,B_comm,axis_pair] at hb
    exact right_ne_zero_of_mul hb
  obtain ⟨r,hr,hrp,hr0,hq⟩ := h.reduce_last ((hp.quad _).trans hy) h6
  refine ⟨_, S.mul_mem (S.inv_mem hr) hv,hrp.inv.mul hp,
    a,v y 6,ha,h6,?_,?_⟩
  · rw [mul_apply_eq_comp,he,map_smul]
    exact congrArg (a • ·) (undo hr0)
  · rw [mul_apply_eq_comp]
    exact undo hq

end SplitG2
