/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import Mathlib.Tactic.IntervalCases
import CompleteReducibility.SerreRankBound.E8Thirteen.LayerCheck

/-! # Type E₈ in characteristic 13 for `j = 0`, `g = 6`, `m = 1`, `m₂ = 1` -/

set_option maxRecDepth 1000000
set_option linter.style.longLine false

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1

/-- The roots. -/
def roots13_2 : List (List ℕ) :=
  [[1, 0, 1, 1, 1, 1, 1, 0], [1, 0, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 0], [1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 2, 1, 1, 1, 0], [1, 1, 1, 2, 1, 1, 1, 1],
   [1, 1, 1, 2, 2, 1, 1, 0], [1, 1, 2, 2, 1, 1, 1, 0], [1, 1, 1, 2, 2, 1, 1, 1], [1, 1, 1, 2, 2, 2, 1, 0], [1, 1, 2, 2, 1, 1, 1, 1], [1, 1, 2, 2, 2, 1, 1, 0],
   [1, 1, 1, 2, 2, 2, 1, 1], [1, 1, 2, 2, 2, 1, 1, 1], [1, 1, 2, 2, 2, 2, 1, 0], [1, 1, 2, 3, 2, 1, 1, 0], [1, 1, 2, 2, 2, 2, 1, 1], [1, 1, 2, 3, 2, 1, 1, 1],
   [1, 1, 2, 3, 2, 2, 1, 0], [1, 2, 2, 3, 2, 1, 1, 0], [1, 1, 2, 3, 2, 2, 1, 1], [1, 1, 2, 3, 3, 2, 1, 0], [1, 2, 2, 3, 2, 1, 1, 1], [1, 2, 2, 3, 2, 2, 1, 0],
   [1, 1, 2, 3, 3, 2, 1, 1], [1, 2, 2, 3, 2, 2, 1, 1], [1, 2, 2, 3, 3, 2, 1, 0], [1, 2, 2, 3, 3, 2, 1, 1], [1, 2, 2, 4, 3, 2, 1, 0], [1, 2, 2, 4, 3, 2, 1, 1],
   [1, 2, 3, 4, 3, 2, 1, 0], [1, 2, 3, 4, 3, 2, 1, 1]]

/-- The states after 0 steps. -/
def layer13_2_0 : Layer :=
  [([1, 0, 1, 1, 1, 1, 1, 0], [1, 0, 1, 1, 1, 1, 1, 0], [65535])]

/-- The states after 1 steps. -/
def layer13_2_1 : Layer :=
  [([1, 0, 1, 1, 1, 1, 1, 0], [1, 0, 1, 1, 1, 1, 1, 1], [49151]),
   ([1, 0, 1, 1, 1, 1, 1, 0], [1, 1, 1, 1, 1, 1, 1, 0], [65531])]

/-- The states after 2 steps. -/
def layer13_2_2 : Layer :=
  [([1, 0, 1, 1, 1, 1, 1, 0], [1, 1, 1, 1, 1, 1, 1, 1], [49147]),
   ([1, 0, 1, 1, 1, 1, 1, 0], [1, 1, 1, 2, 1, 1, 1, 0], [65467])]

/-- The states after 3 steps. -/
def layer13_2_3 : Layer :=
  [([1, 0, 1, 1, 1, 1, 1, 0], [1, 1, 1, 2, 1, 1, 1, 1], [49083]),
   ([1, 0, 1, 1, 1, 1, 1, 0], [1, 1, 1, 2, 2, 1, 1, 0], [65211]),
   ([1, 0, 1, 1, 1, 1, 1, 0], [1, 1, 2, 2, 1, 1, 1, 0], [65451])]

/-- The states after 4 steps. -/
def layer13_2_4 : Layer :=
  [([1, 0, 1, 1, 1, 1, 1, 0], [1, 1, 1, 2, 2, 1, 1, 1], [48827]),
   ([1, 0, 1, 1, 1, 1, 1, 0], [1, 1, 2, 2, 1, 1, 1, 1], [49067]),
   ([1, 0, 1, 1, 1, 1, 1, 0], [1, 1, 1, 2, 2, 2, 1, 0], [64187]),
   ([1, 0, 1, 1, 1, 1, 1, 0], [1, 1, 2, 2, 2, 1, 1, 0], [65195])]

/-- The states after 5 steps. -/
def layer13_2_5 : Layer :=
  [([1, 0, 1, 1, 1, 1, 1, 0], [1, 1, 1, 2, 2, 2, 1, 1], [47803]),
   ([1, 0, 1, 1, 1, 1, 1, 0], [1, 1, 2, 2, 2, 1, 1, 1], [48811]),
   ([1, 0, 1, 1, 1, 1, 1, 0], [1, 1, 2, 2, 2, 2, 1, 0], [64171]),
   ([1, 0, 1, 1, 1, 1, 1, 0], [1, 1, 2, 3, 2, 1, 1, 0], [65195])]

/-- The states after 6 steps. -/
def layer13_2_6 : Layer :=
  [([1, 0, 1, 1, 1, 1, 1, 0], [1, 1, 2, 2, 2, 2, 1, 1], [47787]),
   ([1, 0, 1, 1, 1, 1, 1, 0], [1, 1, 2, 3, 2, 1, 1, 1], [48811]),
   ([1, 0, 1, 1, 1, 1, 1, 0], [1, 1, 2, 3, 2, 2, 1, 0], [64171]),
   ([1, 0, 1, 1, 1, 1, 1, 0], [1, 2, 2, 3, 2, 1, 1, 0], [65195])]

/-- The states after 7 steps. -/
def layer13_2_7 : Layer :=
  [([1, 0, 1, 1, 1, 1, 1, 0], [1, 1, 2, 3, 2, 2, 1, 1], [47787]),
   ([1, 0, 1, 1, 1, 1, 1, 0], [1, 2, 2, 3, 2, 1, 1, 1], [48811]),
   ([1, 0, 1, 1, 1, 1, 1, 0], [1, 1, 2, 3, 3, 2, 1, 0], [64171]),
   ([1, 0, 1, 1, 1, 1, 1, 0], [1, 2, 2, 3, 2, 2, 1, 0], [64171])]

/-- The states after 8 steps. -/
def layer13_2_8 : Layer :=
  [([1, 0, 1, 1, 1, 1, 1, 0], [1, 1, 2, 3, 3, 2, 1, 1], [47787]),
   ([1, 0, 1, 1, 1, 1, 1, 0], [1, 2, 2, 3, 2, 2, 1, 1], [47787]),
   ([1, 0, 1, 1, 1, 1, 1, 0], [1, 2, 2, 3, 3, 2, 1, 0], [64171])]

/-- The states after 9 steps. -/
def layer13_2_9 : Layer :=
  [([1, 0, 1, 1, 1, 1, 1, 0], [1, 2, 2, 3, 3, 2, 1, 1], [47787]),
   ([1, 0, 1, 1, 1, 1, 1, 0], [1, 2, 2, 4, 3, 2, 1, 0], [64171])]

/-- The states after 10 steps. -/
def layer13_2_10 : Layer :=
  [([1, 0, 1, 1, 1, 1, 1, 0], [1, 2, 2, 4, 3, 2, 1, 1], [47787]),
   ([1, 0, 1, 1, 1, 1, 1, 0], [1, 2, 3, 4, 3, 2, 1, 0], [64171])]

/-- The states after 11 steps. -/
def layer13_2_11 : Layer :=
  [([1, 0, 1, 1, 1, 1, 1, 0], [1, 2, 3, 4, 3, 2, 1, 1], [47787])]

/-- The table. -/
def tab13_2 (s : ℕ) : Layer := [layer13_2_0, layer13_2_1, layer13_2_2, layer13_2_3, layer13_2_4, layer13_2_5, layer13_2_6, layer13_2_7, layer13_2_8, layer13_2_9, layer13_2_10, layer13_2_11].getD s []

/-- The states at the end. -/
def fin13_2 : List (List ℕ × ℕ) :=
  [([1, 0, 1, 1, 1, 1, 1, 0], 47787)]

theorem closed13_2_0 : chkS roots13_2 10 17 layer13_2_0 layer13_2_1 = true := by decide +kernel
theorem closed13_2_1 : chkS roots13_2 9 17 layer13_2_1 layer13_2_2 = true := by decide +kernel
theorem closed13_2_2 : chkS roots13_2 8 17 layer13_2_2 layer13_2_3 = true := by decide +kernel
theorem closed13_2_3 : chkS roots13_2 7 17 layer13_2_3 layer13_2_4 = true := by decide +kernel
theorem closed13_2_4 : chkS roots13_2 6 17 layer13_2_4 layer13_2_5 = true := by decide +kernel
theorem closed13_2_5 : chkS roots13_2 5 17 layer13_2_5 layer13_2_6 = true := by decide +kernel
theorem closed13_2_6 : chkS roots13_2 4 17 layer13_2_6 layer13_2_7 = true := by decide +kernel
theorem closed13_2_7 : chkS roots13_2 3 17 layer13_2_7 layer13_2_8 = true := by decide +kernel
theorem closed13_2_8 : chkS roots13_2 2 17 layer13_2_8 layer13_2_9 = true := by decide +kernel
theorem closed13_2_9 : chkS roots13_2 1 17 layer13_2_9 layer13_2_10 = true := by decide +kernel
theorem closed13_2_10 : chkS roots13_2 0 17 layer13_2_10 layer13_2_11 = true := by decide +kernel

theorem closed13_2 : ∀ s < 11, chkS roots13_2 (13 - 2 - 1 - s) 17 (tab13_2 s) (tab13_2 (s + 1)) = true := by
  intro s hs
  interval_cases s
  exacts [closed13_2_0, closed13_2_1, closed13_2_2, closed13_2_3, closed13_2_4, closed13_2_5, closed13_2_6, closed13_2_7, closed13_2_8, closed13_2_9, closed13_2_10]

end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
