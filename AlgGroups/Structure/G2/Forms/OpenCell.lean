import AlgGroups.Structure.G2.Forms.Long
import AlgGroups.Structure.G2.Forms.Short
import AlgGroups.Structure.G2.Forms.Symmetries

/-! # The open cell of the split singular quadric -/

open Matrix

namespace SplitG2

variable {k : Type*} [Field k]

def axis (k : Type*) [Field k] (i : Fin 7) : V k := Pi.single i 1

@[simp] lemma axis_apply (i j : Fin 7) : axis k i j = if j = i then 1 else 0 :=
  Pi.single_apply _ _ _

@[simp] lemma axis_ne_zero (i : Fin 7) : axis k i ≠ 0 := by
  intro h
  simpa using congrFun h i

lemma axis_pair (x : V k) : B (axis k 0) x = x 6 := by
  simp [B]

/-- Bring a singular vector with nonzero b₀ to the last coordinate
without moving the first basis vector. -/
def ReducibleAtLast (x : V k) : Prop :=
  ∃ g : Transform k, Preserves g ∧ g (axis k 0) = axis k 0 ∧ g x = x 6 • axis k 6

lemma ReducibleAtLast.step {x : V k} {g : Transform k} (h : ReducibleAtLast (g x))
    (hg : Preserves g) (he : g (axis k 0) = axis k 0) :
    ReducibleAtLast x := by
  obtain ⟨f, hf, ha, hfx⟩ := h
  have hs : g x 6 = x 6 := by
    rw [← axis_pair (g x), ← he, hg.pair, axis_pair]
  exact ⟨g.trans f, hg.trans hf, by rw [LinearEquiv.trans_apply, he, ha],
    hfx.trans (by rw [hs])⟩

private lemma clear_two {x : V k} (hx : q x = 0) (hb : x 6 ≠ 0)
    (ha : x 4 = 0) (hc : x 5 = 0) (hd : x 3 = 0) : ReducibleAtLast x := by
  have he : x 0 = 0 := by
    have h : x 0 * x 6 = 0 := by simpa [q, ha, hc, hd] using hx
    exact (mul_eq_zero.mp h).resolve_right hb
  let g := (longFirst (x 1 / x 6)).trans (longSecond (x 2 / x 6))
  refine ⟨g, (preserves_longFirst _).trans (preserves_longSecond _), ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [g, longFirst_apply, longSecond_apply]
  · ext i
    fin_cases i <;> simp [g, longFirst_apply, longSecond_apply, he, ha, hc, hd, div_mul_cancel₀ _ hb]

private lemma clear_middle {x : V k} (hx : q x = 0) (hb : x 6 ≠ 0)
    (ha : x 4 = 0) (hc : x 5 = 0) : ReducibleAtLast x := by
  let t := -(x 3 / x 6)
  refine ReducibleAtLast.step ?_ (preserves_shortA t) ?_
  · exact clear_two (((preserves_shortA t).quad x).trans hx) hb ha hc (by
      simp [shortA_apply, t, div_mul_cancel₀ _ hb])
  · ext i
    fin_cases i <;> simp [shortA_apply]

private lemma clear_fifth {x : V k} (hx : q x = 0) (hb : x 6 ≠ 0)
    (ha : x 4 = 0) : ReducibleAtLast x := by
  let t := x 5 / x 6
  refine ReducibleAtLast.step ?_ (preserves_shortC t) ?_
  · exact clear_middle (((preserves_shortC t).quad x).trans hx) hb ha (by
      simp [shortC_apply, t, div_mul_cancel₀ _ hb])
  · ext i
    fin_cases i <;> simp [shortC_apply]

theorem reduce_last {x : V k} (hx : q x = 0) (hb : x 6 ≠ 0) : ReducibleAtLast x := by
  let t := -(x 4 / x 6)
  refine ReducibleAtLast.step ?_ (preserves_shortB t) ?_
  · exact clear_fifth (((preserves_shortB t).quad x).trans hx) hb (by
      simp [shortB_apply, t, div_mul_cancel₀ _ hb])
  · ext i
    fin_cases i <;> simp [shortB_apply]

end SplitG2
