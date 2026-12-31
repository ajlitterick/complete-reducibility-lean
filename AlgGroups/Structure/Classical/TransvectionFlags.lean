import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
import AlgGroups.Structure.Classical.FlagParabolics

/-! # Recovering the weight flag from elementary transvections -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open FlagParabolics

section

variable {R : Type u} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]

/-- An elementary matrix detects the order of its two weights. -/
theorem transvection_mem_parabolic_iff (w : n → ℤ) {i j : n} (hij : i ≠ j) {a : R} (ha : a ≠ 0) :
    ofMatrix R (Matrix.GeneralLinearGroup.transvection i j hij a) ∈
      dynamicParabolic R (GLHopf R n) (cocharOfWeights R w) ↔ w j ≤ w i := by
  rw [mem_dynamicParabolic_cocharOfWeights_iff]
  constructor
  · intro h
    by_contra! hl
    have hz : Matrix.transvection i j a i j = 0 := h i j hl
    simp [Matrix.transvection, Matrix.one_apply_ne hij, ha] at hz
  · intro h x y hxy
    change Matrix.transvection i j a x y = 0
    rw [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne (ne_of_apply_ne _ hxy.ne),
      zero_add, Matrix.single_apply]
    split
    · grind
    · rfl

end

variable {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]

private lemma expand_vec (v : n → k) : ∑ i, v i • Pi.single i (1 : k) = v := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

/-- It suffices to test the elementary transvections with parameter one.
No hypothesis on the number of units is needed. -/
theorem level_of_transvections (w : n → ℤ) (W : Submodule k (n → k))
    (h : ∀ i j, i ≠ j → w j ≤ w i → ∀ v ∈ W, (Matrix.transvection i j 1).mulVec v ∈ W) :
    ∃ m : ℤ, W = levelGE k w m := by
  classical
  let s := Finset.univ.filter fun j => ∃ v ∈ W, v j ≠ 0
  have hs (j) : j ∈ s ↔ ∃ v ∈ W, v j ≠ 0 := by simp [s]
  by_cases hn : s.Nonempty
  · obtain ⟨j, hj, hmin⟩ := s.exists_min_image w hn
    obtain ⟨v, hv, hjv⟩ := (hs j).mp hj
    have hle : W ≤ levelGE k w (w j) := by
      intro x hx i hi
      exact Classical.byContradiction fun hne => hi.not_ge (hmin i ((hs i).mpr ⟨x, hx, hne⟩))
    have he (i) (hne : i ≠ j) (hi : w j ≤ w i) : Pi.single i (1 : k) ∈ W := by
      have ht := W.sub_mem (h i j hne hi v hv) hv
      rw [Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec,
        Matrix.single_mulVec_eq, one_mul, add_sub_cancel_left] at ht
      simpa only [inv_smul_smul₀ hjv] using W.smul_mem (v j)⁻¹ ht
    have hrest (x : n → k) (hx : x ∈ levelGE k w (w j)) :
        ∑ i ∈ Finset.univ.erase j, x i • Pi.single i (1 : k) ∈ W := by
      apply W.sum_mem
      intro i hi
      by_cases hw : w j ≤ w i
      · exact W.smul_mem _ (he i (Finset.mem_erase.mp hi).1 hw)
      · rw [mem_levelGE.mp hx i (lt_of_not_ge hw), zero_smul]
        exact W.zero_mem
    have splitVec (x : n → k) :
        ∑ i ∈ Finset.univ.erase j, x i • Pi.single i (1 : k) + x j • Pi.single j (1 : k) = x :=
      (Finset.sum_erase_add _ (fun i => x i • Pi.single i (1 : k))
        (Finset.mem_univ j)).trans (expand_vec x)
    have hj' : Pi.single j (1 : k) ∈ W := by
      have ht := W.sub_mem hv (hrest v (hle hv))
      have hvj := sub_eq_of_eq_add' (splitVec v).symm
      rw [hvj] at ht
      simpa only [inv_smul_smul₀ hjv] using W.smul_mem (v j)⁻¹ ht
    refine ⟨w j, le_antisymm hle ?_⟩
    intro x hx
    exact (splitVec x) ▸ W.add_mem (hrest x hx) (W.smul_mem (x j) hj')
  · obtain ⟨b, hb⟩ := (Set.finite_range w).bddAbove
    refine ⟨b + 1, le_antisymm ?_ ?_⟩
    · intro x hx i _
      exact Classical.byContradiction fun hne => hn ⟨i, (hs i).mpr ⟨x, hx, hne⟩⟩
    · intro x hx
      have he : x = 0 := funext fun i => mem_levelGE.mp hx i
        (lt_of_le_of_lt (hb (Set.mem_range_self i)) (by omega))
      exact he.symm ▸ W.zero_mem

theorem invariant_iff_level (w : n → ℤ) (W : Submodule k (n → k)) :
    (∀ g : Matrix.GeneralLinearGroup n k, ofMatrix k g ∈
      dynamicParabolic k _ (cocharOfWeights k w) →
        ∀ v ∈ W, g.val.mulVec v ∈ W) ↔ ∃ m : ℤ, W = levelGE k w m := by
  constructor
  · intro h
    exact level_of_transvections w W fun i j hij hw =>
      h _ ((transvection_mem_parabolic_iff w hij one_ne_zero).mpr hw)
  · rintro ⟨m, rfl⟩ g hg
    exact (mulVec_levelGE_iff w Set.univ (by simp) g.val).mpr
      ((mem_dynamicParabolic_cocharOfWeights_iff k w g).mp hg) m trivial

end AlgebraicGeometry.GroupScheme.«GL»
