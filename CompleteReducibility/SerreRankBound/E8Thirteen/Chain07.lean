/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import Mathlib.Tactic.IntervalCases
import CompleteReducibility.SerreRankBound.E8Thirteen.LayerCheck

/-! # Type E₈ in characteristic 13 for `j = 6`, `g = 5`, `m = 1`, `m₂ = 1` -/

set_option maxRecDepth 1000000
set_option linter.style.longLine false

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1

/-- The roots. -/
def roots13_7 : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 1, 1, 0], [0, 0, 0, 0, 0, 1, 1, 1], [0, 0, 0, 0, 1, 1, 1, 0], [0, 0, 0, 0, 1, 1, 1, 1], [0, 0, 0, 1, 1, 1, 1, 0], [0, 0, 0, 1, 1, 1, 1, 1],
   [0, 0, 1, 1, 1, 1, 1, 0], [0, 1, 0, 1, 1, 1, 1, 0], [0, 0, 1, 1, 1, 1, 1, 1], [0, 1, 0, 1, 1, 1, 1, 1], [0, 1, 1, 1, 1, 1, 1, 0], [1, 0, 1, 1, 1, 1, 1, 0],
   [0, 1, 1, 1, 1, 1, 1, 1], [0, 1, 1, 2, 1, 1, 1, 0], [1, 0, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 0], [0, 1, 1, 2, 1, 1, 1, 1], [0, 1, 1, 2, 2, 1, 1, 0],
   [1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 2, 1, 1, 1, 0], [0, 1, 1, 2, 2, 1, 1, 1], [1, 1, 1, 2, 1, 1, 1, 1], [1, 1, 1, 2, 2, 1, 1, 0], [1, 1, 2, 2, 1, 1, 1, 0],
   [1, 1, 1, 2, 2, 1, 1, 1], [1, 1, 2, 2, 1, 1, 1, 1], [1, 1, 2, 2, 2, 1, 1, 0], [1, 1, 2, 2, 2, 1, 1, 1], [1, 1, 2, 3, 2, 1, 1, 0], [1, 1, 2, 3, 2, 1, 1, 1],
   [1, 2, 2, 3, 2, 1, 1, 0], [1, 2, 2, 3, 2, 1, 1, 1]]

/-- The states after 0 steps. -/
def layer13_7_0 : Layer :=
  [([0, 0, 0, 0, 0, 1, 1, 0], [0, 0, 0, 0, 0, 1, 1, 0], [65535])]

/-- The states after 1 steps. -/
def layer13_7_1 : Layer :=
  [([0, 0, 0, 0, 0, 1, 1, 0], [0, 0, 0, 0, 0, 1, 1, 1], [49151]),
   ([0, 0, 0, 0, 0, 1, 1, 0], [0, 0, 0, 0, 1, 1, 1, 0], [65279])]

/-- The states after 2 steps. -/
def layer13_7_2 : Layer :=
  [([0, 0, 0, 0, 0, 1, 1, 0], [0, 0, 0, 0, 1, 1, 1, 1], [48895]),
   ([0, 0, 0, 0, 0, 1, 1, 0], [0, 0, 0, 1, 1, 1, 1, 0], [65215])]

/-- The states after 3 steps. -/
def layer13_7_3 : Layer :=
  [([0, 0, 0, 0, 0, 1, 1, 0], [0, 0, 0, 1, 1, 1, 1, 1], [48831]),
   ([0, 0, 0, 0, 0, 1, 1, 0], [0, 0, 1, 1, 1, 1, 1, 0], [65199]),
   ([0, 0, 0, 0, 0, 1, 1, 0], [0, 1, 0, 1, 1, 1, 1, 0], [65211])]

/-- The states after 4 steps. -/
def layer13_7_4 : Layer :=
  [([0, 0, 0, 0, 0, 1, 1, 0], [0, 0, 1, 1, 1, 1, 1, 1], [48815]),
   ([0, 0, 0, 0, 0, 1, 1, 0], [0, 1, 0, 1, 1, 1, 1, 1], [48827]),
   ([0, 0, 0, 0, 0, 1, 1, 0], [0, 1, 1, 1, 1, 1, 1, 0], [65195]),
   ([0, 0, 0, 0, 0, 1, 1, 0], [1, 0, 1, 1, 1, 1, 1, 0], [65198])]

/-- The states after 5 steps. -/
def layer13_7_5 : Layer :=
  [([0, 0, 0, 0, 0, 1, 1, 0], [0, 1, 1, 1, 1, 1, 1, 1], [48811]),
   ([0, 0, 0, 0, 0, 1, 1, 0], [1, 0, 1, 1, 1, 1, 1, 1], [48814]),
   ([0, 0, 0, 0, 0, 1, 1, 0], [0, 1, 1, 2, 1, 1, 1, 0], [65195]),
   ([0, 0, 0, 0, 0, 1, 1, 0], [1, 1, 1, 1, 1, 1, 1, 0], [65194])]

/-- The states after 6 steps. -/
def layer13_7_6 : Layer :=
  [([0, 0, 0, 0, 0, 1, 1, 0], [0, 1, 1, 2, 1, 1, 1, 1], [48811]),
   ([0, 0, 0, 0, 0, 1, 1, 0], [1, 1, 1, 1, 1, 1, 1, 1], [48810]),
   ([0, 0, 0, 0, 0, 1, 1, 0], [0, 1, 1, 2, 2, 1, 1, 0], [65195]),
   ([0, 0, 0, 0, 0, 1, 1, 0], [1, 1, 1, 2, 1, 1, 1, 0], [65194])]

/-- The states after 7 steps. -/
def layer13_7_7 : Layer :=
  [([0, 0, 0, 0, 0, 1, 1, 0], [0, 1, 1, 2, 2, 1, 1, 1], [48811]),
   ([0, 0, 0, 0, 0, 1, 1, 0], [1, 1, 1, 2, 1, 1, 1, 1], [48810]),
   ([0, 0, 0, 0, 0, 1, 1, 0], [1, 1, 1, 2, 2, 1, 1, 0], [65194]),
   ([0, 0, 0, 0, 0, 1, 1, 0], [1, 1, 2, 2, 1, 1, 1, 0], [65194])]

/-- The states after 8 steps. -/
def layer13_7_8 : Layer :=
  [([0, 0, 0, 0, 0, 1, 1, 0], [1, 1, 1, 2, 2, 1, 1, 1], [48810]),
   ([0, 0, 0, 0, 0, 1, 1, 0], [1, 1, 2, 2, 1, 1, 1, 1], [48810]),
   ([0, 0, 0, 0, 0, 1, 1, 0], [1, 1, 2, 2, 2, 1, 1, 0], [65194])]

/-- The states after 9 steps. -/
def layer13_7_9 : Layer :=
  [([0, 0, 0, 0, 0, 1, 1, 0], [1, 1, 2, 2, 2, 1, 1, 1], [48810]),
   ([0, 0, 0, 0, 0, 1, 1, 0], [1, 1, 2, 3, 2, 1, 1, 0], [65194])]

/-- The states after 10 steps. -/
def layer13_7_10 : Layer :=
  [([0, 0, 0, 0, 0, 1, 1, 0], [1, 1, 2, 3, 2, 1, 1, 1], [48810]),
   ([0, 0, 0, 0, 0, 1, 1, 0], [1, 2, 2, 3, 2, 1, 1, 0], [65194])]

/-- The states after 11 steps. -/
def layer13_7_11 : Layer :=
  [([0, 0, 0, 0, 0, 1, 1, 0], [1, 2, 2, 3, 2, 1, 1, 1], [48810])]

/-- The table. -/
def tab13_7 (s : ℕ) : Layer := [layer13_7_0, layer13_7_1, layer13_7_2, layer13_7_3, layer13_7_4, layer13_7_5, layer13_7_6, layer13_7_7, layer13_7_8, layer13_7_9, layer13_7_10, layer13_7_11].getD s []

/-- The states at the end. -/
def fin13_7 : List (List ℕ × ℕ) :=
  [([0, 0, 0, 0, 0, 1, 1, 0], 48810)]

theorem closed13_7_0 : chkS roots13_7 10 13 layer13_7_0 layer13_7_1 = true := by decide +kernel
theorem closed13_7_1 : chkS roots13_7 9 13 layer13_7_1 layer13_7_2 = true := by decide +kernel
theorem closed13_7_2 : chkS roots13_7 8 13 layer13_7_2 layer13_7_3 = true := by decide +kernel
theorem closed13_7_3 : chkS roots13_7 7 13 layer13_7_3 layer13_7_4 = true := by decide +kernel
theorem closed13_7_4 : chkS roots13_7 6 13 layer13_7_4 layer13_7_5 = true := by decide +kernel
theorem closed13_7_5 : chkS roots13_7 5 13 layer13_7_5 layer13_7_6 = true := by decide +kernel
theorem closed13_7_6 : chkS roots13_7 4 13 layer13_7_6 layer13_7_7 = true := by decide +kernel
theorem closed13_7_7 : chkS roots13_7 3 13 layer13_7_7 layer13_7_8 = true := by decide +kernel
theorem closed13_7_8 : chkS roots13_7 2 13 layer13_7_8 layer13_7_9 = true := by decide +kernel
theorem closed13_7_9 : chkS roots13_7 1 13 layer13_7_9 layer13_7_10 = true := by decide +kernel
theorem closed13_7_10 : chkS roots13_7 0 13 layer13_7_10 layer13_7_11 = true := by decide +kernel

theorem closed13_7 : ∀ s < 11, chkS roots13_7 (13 - 2 - 1 - s) 13 (tab13_7 s) (tab13_7 (s + 1)) = true := by
  intro s hs
  interval_cases s
  exacts [closed13_7_0, closed13_7_1, closed13_7_2, closed13_7_3, closed13_7_4, closed13_7_5, closed13_7_6, closed13_7_7, closed13_7_8, closed13_7_9, closed13_7_10]

end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
