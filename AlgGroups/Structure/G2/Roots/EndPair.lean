import AlgGroups.Structure.G2.Roots.RootPairs

/-! # The ordered pair stabiliser acts on the middle two-spaces -/

open Matrix

namespace SplitG2

variable {k : Type*} [Field k] {S : Subgroup (Transform k)} {x y : V k} {g : Transform k} {i : Fin 7}

def AxisStable (g : Transform k) (i : Fin 7) : Prop :=
  ∃ a : k, a ≠ 0 ∧ g (axis k i) = a • axis k i

lemma AxisStable.mk (hp : ∀ j, j ≠ i → g (axis k i) j = 0) : AxisStable g i := by
  have he : g (axis k i) = g (axis k i) i • axis k i := by
    ext j
    by_cases h : j = i
    · simp [h]
    · simp [hp j h,h]
  refine ⟨_,?_,he⟩
  intro h
  rw [h,zero_smul] at he
  exact axis_ne_zero _ (g.injective (he.trans (map_zero g).symm))

lemma AxisStable.mul {u : Transform k} (hu : AxisStable u i) (hg : AxisStable g i) :
    AxisStable (u*g) i := by
  obtain ⟨a,ha,ea⟩ := hu
  obtain ⟨b,hb,eb⟩ := hg
  refine ⟨_,mul_ne_zero hb ha,?_⟩
  rw [mul_apply_eq_comp,eb,map_smul,ea,smul_smul]

lemma AxisStable.fixed (he : g (axis k i) = axis k i) : AxisStable g i :=
  ⟨1,one_ne_zero,he.trans (one_smul _ _).symm⟩

lemma AxisStable.pair (hi : AxisStable g i) (hg : Preserves g)
    (hx : B (axis k i) x = 0) : B (axis k i) (g x) = 0 := by
  obtain ⟨a,ha,ea⟩ := hi
  rw [← hg.pair,ea,B_comm,B_smul,B_comm] at hx
  exact (mul_eq_zero.mp hx).resolve_left ha

structure EndPair (g : Transform k) : Prop extends Preserves g where
  first : AxisStable g 0
  last : AxisStable g 6

lemma EndPair.mul {u : Transform k} (hu : EndPair u) (hg : EndPair g) :
    EndPair (u*g) :=
  ⟨hu.toPreserves.mul hg.toPreserves,hu.first.mul hg.first,hu.last.mul hg.last⟩

lemma EndPair.front_three (h : EndPair g) : send g (front k 3) = front k 3 := by
  obtain ⟨a,ha,ea⟩ := h.first
  have h1 : send g (front k 1) = front k 1 :=
    front_one_eq ((finrank_send _ _).trans (dim_front (by decide)))
      (axis_mem_send (axis_mem_front (by decide)) ha ea)
  rw [← delta_front_one,h.toPreserves.send_delta,h1]

lemma EndPair.rear_three (h : EndPair g) : send g (rear k 3) = rear k 3 := by
  obtain ⟨a,ha,ea⟩ := h.last
  have h1 : send g (rear k 1) = rear k 1 :=
    rear_one_eq ((finrank_send _ _).trans (dim_rear (by decide)))
      (axis_mem_send (rear_one_le.mp le_rfl) ha ea)
  have hd : rear k 3 = delta (rear k 1) := by
    rw [rear,← delta_front_one,preserves_swapAB.send_delta]
  rw [hd,h.toPreserves.send_delta,h1]

lemma EndPair.front (h : EndPair g) (hi : i = 1 ∨ i = 2) :
    g (axis k i) 0 = 0 ∧ g (axis k i) 3 = 0 ∧ g (axis k i) 4 = 0 ∧
      g (axis k i) 5 = 0 ∧ g (axis k i) 6 = 0 := by
  refine ⟨?_,mem_front_3.mp (send_le_iff.mp h.front_three.le _
    (axis_mem_front (by rcases hi with rfl | rfl <;> decide)))⟩
  have he := h.last.pair (x := axis k i) h.toPreserves (by
    rcases hi with rfl | rfl <;> simp [B])
  simpa [B] using he

lemma EndPair.rear (h : EndPair g) (hi : i = 4 ∨ i = 5) :
    g (axis k i) 6 = 0 ∧ g (axis k i) 0 = 0 ∧ g (axis k i) 1 = 0 ∧
      g (axis k i) 2 = 0 ∧ g (axis k i) 3 = 0 := by
  refine ⟨?_,mem_rear_3.mp (send_le_iff.mp h.rear_three.le _
    (mem_rear_3.mpr (by rcases hi with rfl | rfl <;> simp)))⟩
  rw [← axis_pair (g (axis k i))]
  exact h.first.pair h.toPreserves (by rcases hi with rfl | rfl <;> simp [B])

theorem EndPair.diagonal (h : EndPair g) (h1 : AxisStable g 1) (h2 : AxisStable g 2) :
    ∀ i, AxisStable g i := by
  have h4 : AxisStable g 4 := by
    obtain ⟨a,b,c,d,e⟩ := h.rear (.inl rfl)
    have f : g (axis k 4) 5 = 0 := by
      simpa [B] using h1.pair (x := axis k 4) h.toPreserves (by simp [B])
    apply AxisStable.mk
    intro j hj
    fin_cases j <;> first | exact a | exact b | exact c | exact d | exact e | exact f | exact (hj rfl).elim
  have h5 : AxisStable g 5 := by
    obtain ⟨a,b,c,d,e⟩ := h.rear (.inr rfl)
    have f : g (axis k 5) 4 = 0 := by
      simpa [B] using h2.pair (x := axis k 5) h.toPreserves (by simp [B])
    apply AxisStable.mk
    intro j hj
    fin_cases j <;> first | exact a | exact b | exact c | exact d | exact e | exact f | exact (hj rfl).elim
  have h3 : AxisStable g 3 := by
    apply AxisStable.mk
    intro j hj
    have hp {l : Fin 7} (hl : AxisStable g l) (he : B (axis k l) (axis k 3) = 0) :=
      hl.pair h.toPreserves he
    fin_cases j
    · simpa [B] using hp h.last (by simp [B])
    · simpa [B] using hp h5 (by simp [B])
    · simpa [B] using hp h4 (by simp [B])
    · exact (hj rfl).elim
    · simpa [B] using hp h2 (by simp [B])
    · simpa [B] using hp h1 (by simp [B])
    · simpa [B] using hp h.first (by simp [B])
  intro j
  fin_cases j
  exacts [h.first,h1,h2,h3,h4,h5,h.last]

end SplitG2
