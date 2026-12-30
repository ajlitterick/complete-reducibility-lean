import AlgGroups.Structure.G2.Forms.Basic
import Mathlib.Tactic.FinCases

/-! # Basic transformations preserving the two split forms -/

open Matrix

namespace SplitG2

variable {R : Type*} [CommRing R]

def shortA (t : R) : Transform R where
  toFun := fun x => ![x 0-t*x 3-t*x 3-t*t*x 6, x 1+t*x 4, x 2-t*x 5, x 3+t*x 6, x 4, x 5, x 6]
  invFun := fun x => ![x 0-(-t)*x 3-(-t)*x 3-(-t)*(-t)*x 6, x 1+(-t)*x 4, x 2-(-t)*x 5, x 3+(-t)*x 6, x 4, x 5, x 6]
  left_inv x := by ext i; fin_cases i <;> simp; ring
  right_inv x := by ext i; fin_cases i <;> simp; ring
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring

lemma shortA_apply (t : R) (x : V R) : shortA t x =
    ![x 0-t*x 3-t*x 3-t*t*x 6, x 1+t*x 4, x 2-t*x 5, x 3+t*x 6, x 4, x 5, x 6] := rfl

set_option maxHeartbeats 700000 in
theorem preserves_shortA (t : R) : Preserves (shortA t) := by
  constructor
  · intro x
    simp [q, shortA_apply]
    ring
  · intro x y z
    simp [f, volume, shortA_apply]
    ring

def shortB (t : R) : Transform R where
  toFun := fun x => ![x 0-t*x 2, x 1-t*x 3-t*x 3-t*t*x 5, x 2, x 3+t*x 5, x 4+t*x 6, x 5, x 6]
  invFun := fun x => ![x 0-(-t)*x 2, x 1-(-t)*x 3-(-t)*x 3-(-t)*(-t)*x 5, x 2, x 3+(-t)*x 5, x 4+(-t)*x 6, x 5, x 6]
  left_inv x := by ext i; fin_cases i <;> simp; ring
  right_inv x := by ext i; fin_cases i <;> simp; ring
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring

lemma shortB_apply (t : R) (x : V R) : shortB t x =
    ![x 0-t*x 2, x 1-t*x 3-t*x 3-t*t*x 5, x 2, x 3+t*x 5, x 4+t*x 6, x 5, x 6] := rfl

set_option maxHeartbeats 700000 in
theorem preserves_shortB (t : R) : Preserves (shortB t) := by
  constructor
  · intro x
    simp [q, shortB_apply]
    ring
  · intro x y z
    simp [f, volume, shortB_apply]
    ring

def shortC (t : R) : Transform R where
  toFun := fun x => ![x 0+t*x 1, x 1, x 2-t*x 3-t*x 3-t*t*x 4, x 3+t*x 4, x 4, x 5-t*x 6, x 6]
  invFun := fun x => ![x 0+(-t)*x 1, x 1, x 2-(-t)*x 3-(-t)*x 3-(-t)*(-t)*x 4, x 3+(-t)*x 4, x 4, x 5-(-t)*x 6, x 6]
  left_inv x := by ext i; fin_cases i <;> simp; ring
  right_inv x := by ext i; fin_cases i <;> simp; ring
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring

lemma shortC_apply (t : R) (x : V R) : shortC t x =
    ![x 0+t*x 1, x 1, x 2-t*x 3-t*x 3-t*t*x 4, x 3+t*x 4, x 4, x 5-t*x 6, x 6] := rfl

set_option maxHeartbeats 700000 in
theorem preserves_shortC (t : R) : Preserves (shortC t) := by
  constructor
  · intro x
    simp [q, shortC_apply]
    ring
  · intro x y z
    simp [f, volume, shortC_apply]
    ring

end SplitG2
