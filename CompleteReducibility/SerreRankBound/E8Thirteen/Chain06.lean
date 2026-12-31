/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import Mathlib.Tactic.IntervalCases
import CompleteReducibility.SerreRankBound.E8Thirteen.LayerCheck

/-! # Type E₈ in characteristic 13 for `j = 6`, `g = 0`, `m = 1`, `m₂ = 1` -/

set_option maxRecDepth 1000000
set_option linter.style.longLine false

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1

/-- The roots. -/
def roots13_6 : List (List ℕ) :=
  [[1, 0, 1, 1, 1, 1, 1, 0], [1, 0, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 0], [1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 2, 1, 1, 1, 0], [1, 1, 1, 2, 1, 1, 1, 1],
   [1, 1, 1, 2, 2, 1, 1, 0], [1, 1, 2, 2, 1, 1, 1, 0], [1, 1, 1, 2, 2, 1, 1, 1], [1, 1, 1, 2, 2, 2, 1, 0], [1, 1, 2, 2, 1, 1, 1, 1], [1, 1, 2, 2, 2, 1, 1, 0],
   [1, 1, 1, 2, 2, 2, 1, 1], [1, 1, 2, 2, 2, 1, 1, 1], [1, 1, 2, 2, 2, 2, 1, 0], [1, 1, 2, 3, 2, 1, 1, 0], [1, 1, 2, 2, 2, 2, 1, 1], [1, 1, 2, 3, 2, 1, 1, 1],
   [1, 1, 2, 3, 2, 2, 1, 0], [1, 2, 2, 3, 2, 1, 1, 0], [1, 1, 2, 3, 2, 2, 1, 1], [1, 1, 2, 3, 3, 2, 1, 0], [1, 2, 2, 3, 2, 1, 1, 1], [1, 2, 2, 3, 2, 2, 1, 0],
   [1, 1, 2, 3, 3, 2, 1, 1], [1, 2, 2, 3, 2, 2, 1, 1], [1, 2, 2, 3, 3, 2, 1, 0], [1, 2, 2, 3, 3, 2, 1, 1], [1, 2, 2, 4, 3, 2, 1, 0], [1, 2, 2, 4, 3, 2, 1, 1],
   [1, 2, 3, 4, 3, 2, 1, 0], [1, 2, 3, 4, 3, 2, 1, 1]]

/-- The states after 0 steps. -/
def layer13_6_0 : Layer :=
  [([1, 0, 1, 1, 1, 1, 1, 0], [1, 0, 1, 1, 1, 1, 1, 0], [65535])]

/-- The states after 1 steps. -/
def layer13_6_1 : Layer :=
  [([1, 0, 1, 1, 1, 1, 1, 0], [1, 0, 1, 1, 1, 1, 1, 1], [49151]),
   ([1, 0, 1, 1, 1, 1, 1, 0], [1, 1, 1, 1, 1, 1, 1, 0], [65531])]

/-- The states after 2 steps. -/
def layer13_6_2 : Layer :=
  [([1, 0, 1, 1, 1, 1, 1, 0], [1, 1, 1, 1, 1, 1, 1, 1], [49147]),
   ([1, 0, 1, 1, 1, 1, 1, 0], [1, 1, 1, 2, 1, 1, 1, 0], [65467])]

/-- The states after 3 steps. -/
def layer13_6_3 : Layer :=
  [([1, 0, 1, 1, 1, 1, 1, 0], [1, 1, 1, 2, 1, 1, 1, 1], [49083]),
   ([1, 0, 1, 1, 1, 1, 1, 0], [1, 1, 1, 2, 2, 1, 1, 0], [65211]),
   ([1, 0, 1, 1, 1, 1, 1, 0], [1, 1, 2, 2, 1, 1, 1, 0], [65451])]

/-- The states after 4 steps. -/
def layer13_6_4 : Layer :=
  [([1, 0, 1, 1, 1, 1, 1, 0], [1, 1, 1, 2, 2, 1, 1, 1], [48827]),
   ([1, 0, 1, 1, 1, 1, 1, 0], [1, 1, 2, 2, 1, 1, 1, 1], [49067]),
   ([1, 0, 1, 1, 1, 1, 1, 0], [1, 1, 1, 2, 2, 2, 1, 0], [64187]),
   ([1, 0, 1, 1, 1, 1, 1, 0], [1, 1, 2, 2, 2, 1, 1, 0], [65195])]

/-- The states after 5 steps. -/
def layer13_6_5 : Layer :=
  [([1, 0, 1, 1, 1, 1, 1, 0], [1, 1, 1, 2, 2, 2, 1, 1], [47803]),
   ([1, 0, 1, 1, 1, 1, 1, 0], [1, 1, 2, 2, 2, 1, 1, 1], [48811]),
   ([1, 0, 1, 1, 1, 1, 1, 0], [1, 1, 2, 2, 2, 2, 1, 0], [64171]),
   ([1, 0, 1, 1, 1, 1, 1, 0], [1, 1, 2, 3, 2, 1, 1, 0], [65195])]

/-- The states after 6 steps. -/
def layer13_6_6 : Layer :=
  [([1, 0, 1, 1, 1, 1, 1, 0], [1, 1, 2, 2, 2, 2, 1, 1], [47787]),
   ([1, 0, 1, 1, 1, 1, 1, 0], [1, 1, 2, 3, 2, 1, 1, 1], [48811]),
   ([1, 0, 1, 1, 1, 1, 1, 0], [1, 1, 2, 3, 2, 2, 1, 0], [64171]),
   ([1, 0, 1, 1, 1, 1, 1, 0], [1, 2, 2, 3, 2, 1, 1, 0], [65195])]

/-- The states after 7 steps. -/
def layer13_6_7 : Layer :=
  [([1, 0, 1, 1, 1, 1, 1, 0], [1, 1, 2, 3, 2, 2, 1, 1], [47787]),
   ([1, 0, 1, 1, 1, 1, 1, 0], [1, 2, 2, 3, 2, 1, 1, 1], [48811]),
   ([1, 0, 1, 1, 1, 1, 1, 0], [1, 1, 2, 3, 3, 2, 1, 0], [64171]),
   ([1, 0, 1, 1, 1, 1, 1, 0], [1, 2, 2, 3, 2, 2, 1, 0], [64171])]

/-- The states after 8 steps. -/
def layer13_6_8 : Layer :=
  [([1, 0, 1, 1, 1, 1, 1, 0], [1, 1, 2, 3, 3, 2, 1, 1], [47787]),
   ([1, 0, 1, 1, 1, 1, 1, 0], [1, 2, 2, 3, 2, 2, 1, 1], [47787]),
   ([1, 0, 1, 1, 1, 1, 1, 0], [1, 2, 2, 3, 3, 2, 1, 0], [64171])]

/-- The states after 9 steps. -/
def layer13_6_9 : Layer :=
  [([1, 0, 1, 1, 1, 1, 1, 0], [1, 2, 2, 3, 3, 2, 1, 1], [47787]),
   ([1, 0, 1, 1, 1, 1, 1, 0], [1, 2, 2, 4, 3, 2, 1, 0], [64171])]

/-- The states after 10 steps. -/
def layer13_6_10 : Layer :=
  [([1, 0, 1, 1, 1, 1, 1, 0], [1, 2, 2, 4, 3, 2, 1, 1], [47787]),
   ([1, 0, 1, 1, 1, 1, 1, 0], [1, 2, 3, 4, 3, 2, 1, 0], [64171])]

/-- The states after 11 steps. -/
def layer13_6_11 : Layer :=
  [([1, 0, 1, 1, 1, 1, 1, 0], [1, 2, 3, 4, 3, 2, 1, 1], [47787])]

/-- The table. -/
def tab13_6 (s : ℕ) : Layer := [layer13_6_0, layer13_6_1, layer13_6_2, layer13_6_3, layer13_6_4, layer13_6_5, layer13_6_6, layer13_6_7, layer13_6_8, layer13_6_9, layer13_6_10, layer13_6_11].getD s []

/-- The states at the end. -/
def fin13_6 : List (List ℕ × ℕ) :=
  [([1, 0, 1, 1, 1, 1, 1, 0], 47787)]

theorem closed13_6_0 : chkS roots13_6 10 17 layer13_6_0 layer13_6_1 = true := by decide +kernel
theorem closed13_6_1 : chkS roots13_6 9 17 layer13_6_1 layer13_6_2 = true := by decide +kernel
theorem closed13_6_2 : chkS roots13_6 8 17 layer13_6_2 layer13_6_3 = true := by decide +kernel
theorem closed13_6_3 : chkS roots13_6 7 17 layer13_6_3 layer13_6_4 = true := by decide +kernel
theorem closed13_6_4 : chkS roots13_6 6 17 layer13_6_4 layer13_6_5 = true := by decide +kernel
theorem closed13_6_5 : chkS roots13_6 5 17 layer13_6_5 layer13_6_6 = true := by decide +kernel
theorem closed13_6_6 : chkS roots13_6 4 17 layer13_6_6 layer13_6_7 = true := by decide +kernel
theorem closed13_6_7 : chkS roots13_6 3 17 layer13_6_7 layer13_6_8 = true := by decide +kernel
theorem closed13_6_8 : chkS roots13_6 2 17 layer13_6_8 layer13_6_9 = true := by decide +kernel
theorem closed13_6_9 : chkS roots13_6 1 17 layer13_6_9 layer13_6_10 = true := by decide +kernel
theorem closed13_6_10 : chkS roots13_6 0 17 layer13_6_10 layer13_6_11 = true := by decide +kernel

theorem closed13_6 : ∀ s < 11, chkS roots13_6 (13 - 2 - 1 - s) 17 (tab13_6 s) (tab13_6 (s + 1)) = true := by
  intro s hs
  interval_cases s
  exacts [closed13_6_0, closed13_6_1, closed13_6_2, closed13_6_3, closed13_6_4, closed13_6_5, closed13_6_6, closed13_6_7, closed13_6_8, closed13_6_9, closed13_6_10]

end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
