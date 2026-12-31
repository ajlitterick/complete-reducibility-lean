/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import Mathlib.Tactic.IntervalCases
import CompleteReducibility.SerreRankBound.E8Thirteen.LayerCheck

/-! # Type E₈ in characteristic 13 for `j = 5`, `g = 7`, `m = 1`, `m₂ = 0` -/

set_option maxRecDepth 1000000
set_option linter.style.longLine false

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1

/-- The roots. -/
def roots13_5 : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1, 1, 0], [0, 0, 0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 1, 1, 1, 0], [0, 0, 0, 1, 1, 1, 0, 0], [0, 0, 0, 1, 1, 1, 1, 0],
   [0, 0, 1, 1, 1, 1, 0, 0], [0, 1, 0, 1, 1, 1, 0, 0], [0, 0, 1, 1, 1, 1, 1, 0], [0, 1, 0, 1, 1, 1, 1, 0], [0, 1, 1, 1, 1, 1, 0, 0], [1, 0, 1, 1, 1, 1, 0, 0],
   [0, 1, 1, 1, 1, 1, 1, 0], [0, 1, 1, 2, 1, 1, 0, 0], [1, 0, 1, 1, 1, 1, 1, 0], [1, 1, 1, 1, 1, 1, 0, 0], [0, 1, 1, 2, 1, 1, 1, 0], [0, 1, 1, 2, 2, 1, 0, 0],
   [1, 1, 1, 1, 1, 1, 1, 0], [1, 1, 1, 2, 1, 1, 0, 0], [0, 1, 1, 2, 2, 1, 1, 0], [1, 1, 1, 2, 1, 1, 1, 0], [1, 1, 1, 2, 2, 1, 0, 0], [1, 1, 2, 2, 1, 1, 0, 0],
   [1, 1, 1, 2, 2, 1, 1, 0], [1, 1, 2, 2, 1, 1, 1, 0], [1, 1, 2, 2, 2, 1, 0, 0], [1, 1, 2, 2, 2, 1, 1, 0], [1, 1, 2, 3, 2, 1, 0, 0], [1, 1, 2, 3, 2, 1, 1, 0],
   [1, 2, 2, 3, 2, 1, 0, 0], [1, 2, 2, 3, 2, 1, 1, 0]]

/-- The states after 0 steps. -/
def layer13_5_0 : Layer :=
  [([0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0], [65535])]

/-- The states after 1 steps. -/
def layer13_5_1 : Layer :=
  [([0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1, 1, 0], [61439]),
   ([0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 1, 0, 0], [65279])]

/-- The states after 2 steps. -/
def layer13_5_2 : Layer :=
  [([0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 1, 1, 0], [61183]),
   ([0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 1, 1, 0, 0], [65215])]

/-- The states after 3 steps. -/
def layer13_5_3 : Layer :=
  [([0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 1, 1, 1, 0], [61119]),
   ([0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 1, 1, 1, 1, 0, 0], [65199]),
   ([0, 0, 0, 0, 0, 1, 0, 0], [0, 1, 0, 1, 1, 1, 0, 0], [65211])]

/-- The states after 4 steps. -/
def layer13_5_4 : Layer :=
  [([0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 1, 1, 1, 1, 1, 0], [61103]),
   ([0, 0, 0, 0, 0, 1, 0, 0], [0, 1, 0, 1, 1, 1, 1, 0], [61115]),
   ([0, 0, 0, 0, 0, 1, 0, 0], [0, 1, 1, 1, 1, 1, 0, 0], [65195]),
   ([0, 0, 0, 0, 0, 1, 0, 0], [1, 0, 1, 1, 1, 1, 0, 0], [65198])]

/-- The states after 5 steps. -/
def layer13_5_5 : Layer :=
  [([0, 0, 0, 0, 0, 1, 0, 0], [0, 1, 1, 1, 1, 1, 1, 0], [61099]),
   ([0, 0, 0, 0, 0, 1, 0, 0], [1, 0, 1, 1, 1, 1, 1, 0], [61102]),
   ([0, 0, 0, 0, 0, 1, 0, 0], [0, 1, 1, 2, 1, 1, 0, 0], [65195]),
   ([0, 0, 0, 0, 0, 1, 0, 0], [1, 1, 1, 1, 1, 1, 0, 0], [65194])]

/-- The states after 6 steps. -/
def layer13_5_6 : Layer :=
  [([0, 0, 0, 0, 0, 1, 0, 0], [0, 1, 1, 2, 1, 1, 1, 0], [61099]),
   ([0, 0, 0, 0, 0, 1, 0, 0], [1, 1, 1, 1, 1, 1, 1, 0], [61098]),
   ([0, 0, 0, 0, 0, 1, 0, 0], [0, 1, 1, 2, 2, 1, 0, 0], [65195]),
   ([0, 0, 0, 0, 0, 1, 0, 0], [1, 1, 1, 2, 1, 1, 0, 0], [65194])]

/-- The states after 7 steps. -/
def layer13_5_7 : Layer :=
  [([0, 0, 0, 0, 0, 1, 0, 0], [0, 1, 1, 2, 2, 1, 1, 0], [61099]),
   ([0, 0, 0, 0, 0, 1, 0, 0], [1, 1, 1, 2, 1, 1, 1, 0], [61098]),
   ([0, 0, 0, 0, 0, 1, 0, 0], [1, 1, 1, 2, 2, 1, 0, 0], [65194]),
   ([0, 0, 0, 0, 0, 1, 0, 0], [1, 1, 2, 2, 1, 1, 0, 0], [65194])]

/-- The states after 8 steps. -/
def layer13_5_8 : Layer :=
  [([0, 0, 0, 0, 0, 1, 0, 0], [1, 1, 1, 2, 2, 1, 1, 0], [61098]),
   ([0, 0, 0, 0, 0, 1, 0, 0], [1, 1, 2, 2, 1, 1, 1, 0], [61098]),
   ([0, 0, 0, 0, 0, 1, 0, 0], [1, 1, 2, 2, 2, 1, 0, 0], [65194])]

/-- The states after 9 steps. -/
def layer13_5_9 : Layer :=
  [([0, 0, 0, 0, 0, 1, 0, 0], [1, 1, 2, 2, 2, 1, 1, 0], [61098]),
   ([0, 0, 0, 0, 0, 1, 0, 0], [1, 1, 2, 3, 2, 1, 0, 0], [65194])]

/-- The states after 10 steps. -/
def layer13_5_10 : Layer :=
  [([0, 0, 0, 0, 0, 1, 0, 0], [1, 1, 2, 3, 2, 1, 1, 0], [61098]),
   ([0, 0, 0, 0, 0, 1, 0, 0], [1, 2, 2, 3, 2, 1, 0, 0], [65194])]

/-- The states after 11 steps. -/
def layer13_5_11 : Layer :=
  [([0, 0, 0, 0, 0, 1, 0, 0], [1, 2, 2, 3, 2, 1, 1, 0], [61098])]

/-- The table. -/
def tab13_5 (s : ℕ) : Layer := [layer13_5_0, layer13_5_1, layer13_5_2, layer13_5_3, layer13_5_4, layer13_5_5, layer13_5_6, layer13_5_7, layer13_5_8, layer13_5_9, layer13_5_10, layer13_5_11].getD s []

/-- The states at the end. -/
def fin13_5 : List (List ℕ × ℕ) :=
  [([0, 0, 0, 0, 0, 1, 0, 0], 61098)]

theorem closed13_5_0 : chkS roots13_5 10 12 layer13_5_0 layer13_5_1 = true := by decide +kernel
theorem closed13_5_1 : chkS roots13_5 9 12 layer13_5_1 layer13_5_2 = true := by decide +kernel
theorem closed13_5_2 : chkS roots13_5 8 12 layer13_5_2 layer13_5_3 = true := by decide +kernel
theorem closed13_5_3 : chkS roots13_5 7 12 layer13_5_3 layer13_5_4 = true := by decide +kernel
theorem closed13_5_4 : chkS roots13_5 6 12 layer13_5_4 layer13_5_5 = true := by decide +kernel
theorem closed13_5_5 : chkS roots13_5 5 12 layer13_5_5 layer13_5_6 = true := by decide +kernel
theorem closed13_5_6 : chkS roots13_5 4 12 layer13_5_6 layer13_5_7 = true := by decide +kernel
theorem closed13_5_7 : chkS roots13_5 3 12 layer13_5_7 layer13_5_8 = true := by decide +kernel
theorem closed13_5_8 : chkS roots13_5 2 12 layer13_5_8 layer13_5_9 = true := by decide +kernel
theorem closed13_5_9 : chkS roots13_5 1 12 layer13_5_9 layer13_5_10 = true := by decide +kernel
theorem closed13_5_10 : chkS roots13_5 0 12 layer13_5_10 layer13_5_11 = true := by decide +kernel

theorem closed13_5 : ∀ s < 11, chkS roots13_5 (13 - 2 - 1 - s) 12 (tab13_5 s) (tab13_5 (s + 1)) = true := by
  intro s hs
  interval_cases s
  exacts [closed13_5_0, closed13_5_1, closed13_5_2, closed13_5_3, closed13_5_4, closed13_5_5, closed13_5_6, closed13_5_7, closed13_5_8, closed13_5_9, closed13_5_10]

end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
