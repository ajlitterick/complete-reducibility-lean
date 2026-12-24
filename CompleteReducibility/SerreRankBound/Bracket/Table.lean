/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.E8Large

/-!
# Pairs of roots of `E₈` for the characteristic `17`

* `table17`: the pairs of positive roots `l₀ ≤ l₁` of `E₈` whose heights differ by at least `15` and which have equal coefficients at two simple roots `α_j`, `α_g`, with a positive coefficient at
  `α_j`. There are `13` triples `(j, g, l₀)`.
-/

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1

set_option maxRecDepth 100000

/-- The cases: the simple root `j` outside the Levi subgroup, the simple root `g` with a large value, and the first root of the chain. -/
def cases17 : List (Fin 8 × Fin 8 × List ℕ) :=
  [(0, 7, [1, 0, 0, 0, 0, 0, 0, 0]), (0, 7, [1, 0, 1, 1, 1, 1, 1, 1]), (6, 7, [0, 0, 0, 0, 0, 0, 1, 0]), (6, 7, [0, 0, 0, 0, 0, 0, 1, 1]), (6, 7, [0, 0, 0, 0, 0, 1, 1, 0]),
   (6, 7, [0, 0, 0, 0, 0, 1, 1, 1]), (6, 7, [0, 1, 1, 2, 2, 2, 2, 1]), (6, 7, [1, 1, 1, 2, 2, 2, 2, 1]), (7, 0, [1, 0, 1, 1, 1, 1, 1, 1]), (7, 6, [0, 0, 0, 0, 0, 0, 1, 1]),
   (7, 6, [0, 0, 0, 0, 0, 1, 1, 1]), (7, 6, [0, 1, 1, 2, 2, 2, 2, 1]), (7, 6, [1, 1, 1, 2, 2, 2, 2, 1])]

/-- The number of equal entries of two vectors. -/
def eqs : List ℕ → List ℕ → ℕ
  | a :: l, b :: m => bif Nat.beq a b then eqs l m + 1 else eqs l m
  | _, _ => 0

theorem card_le_eqs : ∀ {r : ℕ} {l m : List ℕ}, l.length = r → m.length = r → (Finset.univ.filter fun s : Fin r => l.getD s 0 = m.getD s 0).card ≤ eqs l m
  | 0, _, _, _, _ => by simp
  | r + 1, a :: l, b :: m, hl, hm => by
    have h := card_le_eqs (Nat.succ.inj hl) (Nat.succ.inj hm)
    rw [Fin.card_filter_univ_succ, eqs]
    by_cases h1 : a = b
    · rw [show Nat.beq a b = true from Nat.beq_eq ▸ h1]
      simpa [h1] using h
    · rw [show Nat.beq a b = false from by rwa [← Bool.not_eq_true, Nat.beq_eq]]
      simpa [h1] using h

/-- Two vectors with two equal entries. -/
theorem two_le_eqs {r : ℕ} {l m : List ℕ} (hl : l.length = r) (hm : m.length = r) {j g : Fin r} (hjg : j ≠ g) (hj : l.getD j 0 = m.getD j 0) (hg : l.getD g 0 = m.getD g 0) :
    2 ≤ eqs l m :=
  (Finset.one_lt_card.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, g, Finset.mem_filter.2 ⟨Finset.mem_univ _, hg⟩, hjg⟩).trans_le (card_le_eqs hl hm)

set_option synthInstance.maxSize 1000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- There are no other cases, and every other coefficient grows by more than the difference of the height and `15`. -/
theorem table17 : ∀ l₀ ∈ posE8, ∀ l₁ ∈ posE8, l₀.sum + 15 ≤ l₁.sum → (∀ s : Fin 8, l₀.getD s 0 ≤ l₁.getD s 0) → ∀ j g : Fin 8, g ≠ j → l₀.getD j 0 = l₁.getD j 0 →
    l₀.getD g 0 = l₁.getD g 0 → 0 < l₀.getD j 0 → (j, g, l₀) ∈ cases17 ∧ ∀ s : Fin 8, s ≠ j → s ≠ g → l₁.sum + l₀.getD s 0 < l₀.sum + 15 + l₁.getD s 0 := by
  have h : (posE8.all fun l₀ => posE8.all fun l₁ => !Nat.ble (l₀.sum + 15) l₁.sum || Nat.ble (eqs l₀ l₁) 1 || decide ((∀ s : Fin 8, l₀.getD s 0 ≤ l₁.getD s 0) →
      ∀ j : Fin 8, l₀.getD j 0 = l₁.getD j 0 → 0 < l₀.getD j 0 → ∀ g : Fin 8, l₀.getD g 0 = l₁.getD g 0 → g ≠ j →
        (j, g, l₀) ∈ cases17 ∧ ∀ s : Fin 8, s ≠ j → s ≠ g → l₁.sum + l₀.getD s 0 < l₀.sum + 15 + l₁.getD s 0)) = true := by decide +kernel
  have h8 : ∀ l ∈ posE8, l.length = 8 := by decide +kernel
  intro l₀ h₀ l₁ h₁ hs hle j g hjg hj hg h0
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 h _ h₀) _ h₁
  have h2 := two_le_eqs (h8 _ h₀) (h8 _ h₁) hjg hg hj
  rw [show Nat.ble (l₀.sum + 15) l₁.sum = true from Nat.ble_eq ▸ hs, show Nat.ble (eqs l₀ l₁) 1 = false from by rw [← Bool.not_eq_true, Nat.ble_eq]; omega, Bool.not_true, Bool.false_or,
    Bool.false_or, decide_eq_true_eq] at h1
  exact h1 hle j hj h0 g hg hjg

end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
