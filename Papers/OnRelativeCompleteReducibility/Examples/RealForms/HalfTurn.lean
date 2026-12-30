import Papers.OnRelativeCompleteReducibility.Examples.RealForms.RealCyclicWeights

/-! # The half-turn on the cyclic group of order eight -/

open CategoryTheory AlgebraicGeometry WithConv Matrix
open scoped MonoidalCategory MonObj TensorProduct ComplexConjugate

namespace AlgebraicGeometry.GroupScheme.RealForm.DualCyclic

open CyclicOpposition

def balanced (w : Fin 8 → ℤ) : Prop := ∀ i, w (i + 4) = -w i

/-- Any nonzero translation of the cycle generates a subgroup
containing the half-turn. -/
theorem half_turn_generated : ∀ r : Fin 8, r ≠ 0 → ∃ j : Fin 8, j.val • r = 4 := by
  decide

/-- A nonzero balanced weight has trivial stabiliser. -/
theorem balanced.no_period {w : Fin 8 → ℤ} (hw : balanced w) (hn : w ≠ 0)
    {r : Fin 8} (h : ∀ i, w (i + r) = w i) : r = 0 := by
  by_contra hr
  obtain ⟨j, hj⟩ := half_turn_generated r hr
  have hm (m : ℕ) (i : Fin 8) : w (i + m • r) = w i := by
    induction m with
    | zero => simp
    | succ l ih => rw [succ_nsmul, ← add_assoc, h, ih]
  apply hn
  ext i
  have he := hm j.val i
  rw [hj, hw i] at he
  change w i = 0
  omega

theorem balanced.mem_iff {w : Fin 8 → ℤ} (hw : balanced w) (hn : w ≠ 0) (p : Params ℂ) :
    p ∈ parabolic ℂ w ↔ p.2 = 0 := by
  rw [mem_parabolic_iff]
  exact ⟨hw.no_period hn, fun h i => by rw [h, add_zero]⟩

def testWeights : Fin 8 → ℤ := ![1, 0, 0, 0, -1, 0, 0, 0]

theorem test_balanced : balanced testWeights := by unfold balanced; decide

theorem test_ne_zero : testWeights ≠ 0 :=
  fun h => one_ne_zero (congrFun h 0 : (1 : ℤ) = 0)

theorem parabolic_test_eq {w : Fin 8 → ℤ} (hw : balanced w) (hn : w ≠ 0) :
    P ℂ w = P ℂ testWeights := by
  have he : parabolic ℂ w = parabolic ℂ testWeights :=
    Set.ext fun p => (hw.mem_iff hn p).trans (test_balanced.mem_iff test_ne_zero p).symm
  exact le_antisymm ((P_le_iff _ _).mpr he.le) ((P_le_iff _ _).mpr he.ge)

theorem test_le_four : P ℂ testWeights ≤ P ℂ four := by
  apply (P_le_iff _ _).mpr
  intro p hp
  rw [test_balanced.mem_iff test_ne_zero] at hp
  rw [mem_parabolic_iff, hp]
  simp

theorem test_lt_two : P ℂ testWeights < P ℂ two :=
  test_le_four.trans_lt P_four_lt_two

theorem zero_top : P ℂ 0 = ⊤ := by
  apply (P_eq_top_iff _).mpr
  exact Set.eq_univ_of_forall fun _ => (mem_parabolic_iff _ _).mpr fun _ => rfl

end AlgebraicGeometry.GroupScheme.RealForm.DualCyclic
