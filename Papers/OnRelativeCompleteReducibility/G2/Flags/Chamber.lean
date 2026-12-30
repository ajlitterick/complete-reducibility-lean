import Papers.OnRelativeCompleteReducibility.G2.Flags.Weights

/-! # Moving split weights into the dominant chamber -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme AlgebraicGeometry.GroupScheme.«GL»
open scoped MonoidalCategory MonObj

universe u

namespace SplitG2

variable {k : Type u} [Field k]

variable {s t a b c d : ℤ}

/-- A change of coordinates, preserving the two forms, which
intertwines the specified diagonal actions. -/
def WeightChange (k : Type u) [Field k] (s t a b : ℤ) : Prop :=
  ∃ g : Transform k, Preserves g ∧ ∀ (z : kˣ) (x : V k),
    g (scale (fun i => z ^ (weights s t i)) x) =
      scale (fun i => z ^ (weights a b i)) (g x)

lemma WeightChange.refl : WeightChange k s t s t :=
  ⟨_,preserves_refl,fun _ _ => rfl⟩

lemma WeightChange.trans (h : WeightChange k s t a b) (h' : WeightChange k a b c d) :
    WeightChange k s t c d := by
  obtain ⟨g,hg,he⟩ := h
  obtain ⟨u,hu,hf⟩ := h'
  exact ⟨g.trans u, hg.trans hu, fun z x => by simp only [LinearEquiv.trans_apply, he, hf]⟩

lemma weight_cycle (k : Type u) [Field k] (s t : ℤ) : WeightChange k s t (-t) (s-t) := by
  refine ⟨_,preserves_cycleA,fun z x => ?_⟩
  ext i
  fin_cases i <;> simp [cycleA_apply, scale_apply, weights, neg_sub,
    show -t - (s-t) = -s by omega, show s-t - -t = s by omega]

lemma weight_neg (k : Type u) [Field k] (s t : ℤ) : WeightChange k s t (-s) (-t) := by
  refine ⟨_,preserves_swapAB,fun z x => ?_⟩
  ext i
  fin_cases i <;> simp [swapAB_apply, scale_apply, weights,
    show -s - -t = t-s by omega, show -t - -s = s-t by omega]

lemma weight_mirror (k : Type u) [Field k] (s t : ℤ) : WeightChange k s t s (s-t) := by
  refine ⟨_,preserves_mirror,fun z x => ?_⟩
  ext i
  fin_cases i <;> simp [mirror_apply, scale_apply, weights]

/-- No enumeration of all weak orders. A cyclic permutation and
simultaneous negation first put the largest weight in slot zero. -/
lemma weight_max_first (k : Type u) [Field k] (s t : ℤ) :
    ∃ a b, WeightChange k s t a b ∧ 0 ≤ b ∧ b ≤ a := by
  have hx : WeightChange k s t (t-s) (-s) := by
    simpa only [neg_sub, show -t - (s-t) = -s by omega] using
      (weight_cycle k s t).trans (weight_cycle k (-t) (s-t))
  have hy := hx.trans (weight_neg k _ _)
  have hz := (weight_cycle k s t).trans (weight_neg k _ _)
  rcases show (0 ≤ t ∧ t ≤ s) ∨ (0 ≤ s-t ∧ s-t ≤ -t) ∨ (0 ≤ -s ∧ -s ≤ t-s) ∨
      (0 ≤ -t ∧ -t ≤ -s) ∨ (0 ≤ -(s-t) ∧ -(s-t) ≤ - -t) ∨
      (0 ≤ - -s ∧ - -s ≤ -(t-s)) from by omega with h | h | h | h | h | h
  · exact ⟨_,_,.refl,h⟩
  · exact ⟨_,_,weight_cycle k _ _,h⟩
  · exact ⟨_,_,hx,h⟩
  · exact ⟨_,_,weight_neg k _ _,h⟩
  · exact ⟨_,_,hz,h⟩
  · exact ⟨_,_,hy,h⟩

theorem weight_chamber (k : Type u) [Field k] (s t : ℤ) :
    ∃ a b, WeightChange k s t a b ∧ 0 ≤ a-b ∧ a-b ≤ b := by
  obtain ⟨a,b,h,h0,h1⟩ := weight_max_first k s t
  by_cases he : a-b ≤ b
  · exact ⟨_,_,h,by omega,he⟩
  · exact ⟨_,_,h.trans (weight_mirror k _ _),by omega,by omega⟩

end SplitG2
