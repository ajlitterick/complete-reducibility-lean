import AlgGroups.Structure.G2.Roots.EndPair

/-! # Elimination in the Levi of the two end lines -/

open Matrix

namespace SplitG2

variable {k : Type*} [Field k] {S : Subgroup (Transform k)} {x y : V k} {g : Transform k}

/-- Character of the first line on the two-dimensional block. -/
def minor (g : Transform k) : k :=
  g (axis k 1) 1 * g (axis k 2) 2 - g (axis k 1) 2 * g (axis k 2) 1

lemma EndPair.det (h : EndPair g) : g (axis k 0) = minor g • axis k 0 := by
  obtain ⟨s,hs,es⟩ := h.first
  obtain ⟨t,ht,et⟩ := h.last
  have hb := h.pair (axis k 0) (axis k 6)
  rw [es,et] at hb
  simp [B] at hb
  have hf := h.tri (axis k 6) (axis k 1) (axis k 2)
  rw [et] at hf
  obtain ⟨h0,h3,-,-,-⟩ := h.front (.inl rfl)
  simp [f,volume,h0,h3] at hf
  have he : minor g = s := by
    apply mul_left_cancel₀ ht
    rw [mul_comm t s,hb]
    exact hf
  rw [es,he]

lemma EndPair.det_ne (h : EndPair g) : minor g ≠ 0 := by
  intro he
  have ht := h.det
  rw [he,zero_smul] at ht
  exact axis_ne_zero _ (g.injective (ht.trans (map_zero g).symm))

lemma endPair_up (t : k) : EndPair (up t) := by
  refine ⟨preserves_up t,AxisStable.fixed ?_,AxisStable.fixed ?_⟩ <;>
    ext i <;> fin_cases i <;> simp [up_apply]

lemma endPair_down (t : k) : EndPair (down t) := by
  refine ⟨preserves_down t,AxisStable.fixed ?_,AxisStable.fixed ?_⟩ <;>
    ext i <;> fin_cases i <;> simp [down_apply]

lemma EndPair.pivot (h : EndPair g) :
    ∃ t : k, (up t * g) (axis k 1) 1 ≠ 0 := by
  by_cases he : g (axis k 1) 1 = 0
  · refine ⟨1,?_⟩
    simp [mul_apply_eq_comp,up_apply,he]
    intro hz
    exact h.det_ne (by simp [minor,he,hz])
  exact ⟨0,by simpa [mul_apply_eq_comp,up_apply]⟩

lemma EndPair.clear_first (h : EndPair g) (hp : g (axis k 1) 1 ≠ 0) :
    ∃ t : k, AxisStable (down t * g) 1 := by
  obtain ⟨a,b,c,d,e⟩ := h.front (.inl rfl)
  refine ⟨-(g (axis k 1) 2 / g (axis k 1) 1),_,hp,?_⟩
  rw [mul_apply_eq_comp]
  ext i
  fin_cases i <;> simp [down_apply,a,b,c,d,e, div_mul_cancel₀ _ hp]

lemma EndPair.clear_second (h : EndPair g) (h1 : AxisStable g 1) :
    ∃ t : k, ∀ i, AxisStable (up t * g) i := by
  have hp : g (axis k 2) 2 ≠ 0 := by
    obtain ⟨r,_,hr⟩ := h1
    intro hz
    exact h.det_ne (by simp [minor,hz,hr])
  let t := -(g (axis k 2) 1 / g (axis k 2) 2)
  refine ⟨t,((endPair_up t).mul h).diagonal
    (AxisStable.mul (AxisStable.fixed ?_) h1) ⟨_,hp,?_⟩⟩
  · ext j
    fin_cases j <;> simp [up_apply]
  · obtain ⟨a,b,c,d,e⟩ := h.front (.inr rfl)
    rw [mul_apply_eq_comp]
    ext i
    fin_cases i <;> simp [up_apply,t,a,b,c,d,e, div_mul_cancel₀ _ hp]

theorem EndPair.eliminate (h : EndPair g) :
    ∃ a b c : k, ∀ i, AxisStable (up c * (down b * (up a * g))) i := by
  obtain ⟨a,ha⟩ := h.pivot
  have hu := (endPair_up a).mul h
  obtain ⟨b,hb⟩ := hu.clear_first ha
  exact ⟨a,b,((endPair_down b).mul hu).clear_second hb⟩

end SplitG2
