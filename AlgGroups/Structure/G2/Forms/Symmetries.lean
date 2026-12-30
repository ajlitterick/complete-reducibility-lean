import AlgGroups.Structure.G2.Forms.Basic
import Mathlib.Tactic.FinCases

/-! # Basic transformations preserving the two split forms -/

open Matrix

namespace SplitG2

variable {R : Type*} [CommRing R]

def cycleA : Transform R where
  toFun := fun x => ![x 5, x 2, x 6, x 3, x 0, x 4, x 1]
  invFun := fun x => ![x 4, x 6, x 1, x 3, x 5, x 0, x 2]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' r x := by ext i; fin_cases i <;> simp

lemma cycleA_apply (x : V R) : cycleA x =
    ![x 5, x 2, x 6, x 3, x 0, x 4, x 1] := rfl

set_option maxHeartbeats 700000 in
theorem preserves_cycleA : Preserves (cycleA (R := R)) := by
  constructor
  · intro x
    simp [q, cycleA_apply]
    ring
  · intro x y z
    simp [f, volume, cycleA_apply]
    ring

def swapAB : Transform R where
  toFun := fun x => ![-x 6, -x 5, -x 4, -x 3, -x 2, -x 1, -x 0]
  invFun := fun x => ![-x 6, -x 5, -x 4, -x 3, -x 2, -x 1, -x 0]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp

lemma swapAB_apply (x : V R) : swapAB x =
    ![-x 6, -x 5, -x 4, -x 3, -x 2, -x 1, -x 0] := rfl

set_option maxHeartbeats 700000 in
theorem preserves_swapAB : Preserves (swapAB (R := R)) := by
  constructor
  · intro x
    simp [q, swapAB_apply]
    ring
  · intro x y z
    simp [f, volume, swapAB_apply]
    ring

def mirror : Transform R where
  toFun := fun x => ![x 0, x 2, -x 1, x 3, -x 5, x 4, x 6]
  invFun := fun x => ![x 0, -x 2, x 1, x 3, x 5, -x 4, x 6]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp

lemma mirror_apply (x : V R) : mirror x =
    ![x 0, x 2, -x 1, x 3, -x 5, x 4, x 6] := rfl

set_option maxHeartbeats 700000 in
theorem preserves_mirror : Preserves (mirror (R := R)) := by
  constructor
  · intro x
    simp [q, mirror_apply]
    ring
  · intro x y z
    simp [f, volume, mirror_apply]
    ring

end SplitG2
