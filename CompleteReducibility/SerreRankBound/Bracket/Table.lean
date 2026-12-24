/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.E8Large

/-!
# Pairs of roots of `E₈` for the characteristic `17`

* `table17`: the pairs of positive roots `l₀ ≤ l₁` of `E₈` whose heights differ by at least `15` and which have equal coefficients at two simple roots `α_j`, `α_g`, with a positive coefficient at
  `α_j`. There are `13` triples `(j, g, l₀)`. The kernel needs about a minute for this check.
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

set_option synthInstance.maxSize 1000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- There are no other cases, and every other coefficient grows by more than the difference of the height and `15`. -/
theorem table17 : ∀ l₀ ∈ posE8, ∀ l₁ ∈ posE8, l₀.sum + 15 ≤ l₁.sum → (∀ s : Fin 8, l₀.getD s 0 ≤ l₁.getD s 0) → ∀ j g : Fin 8, g ≠ j → l₀.getD j 0 = l₁.getD j 0 →
    l₀.getD g 0 = l₁.getD g 0 → 0 < l₀.getD j 0 → (j, g, l₀) ∈ cases17 ∧ ∀ s : Fin 8, s ≠ j → s ≠ g → l₁.sum + l₀.getD s 0 < l₀.sum + 15 + l₁.getD s 0 := by decide +kernel

end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
