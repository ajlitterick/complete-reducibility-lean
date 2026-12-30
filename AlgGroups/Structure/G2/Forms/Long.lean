import AlgGroups.Structure.G2.Forms.Basic
import Mathlib.Tactic.FinCases

/-! # Basic transformations preserving the two split forms -/

open Matrix

namespace SplitG2

variable {R : Type*} [CommRing R]

def longFirst (t : R) : Transform R where
  toFun := fun x => ![x 0+t*x 5, x 1-t*x 6, x 2, x 3, x 4, x 5, x 6]
  invFun := fun x => ![x 0+(-t)*x 5, x 1-(-t)*x 6, x 2, x 3, x 4, x 5, x 6]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring

lemma longFirst_apply (t : R) (x : V R) : longFirst t x =
    ![x 0+t*x 5, x 1-t*x 6, x 2, x 3, x 4, x 5, x 6] := rfl

set_option maxHeartbeats 700000 in
theorem preserves_longFirst (t : R) : Preserves (longFirst t) := by
  constructor
  · intro x
    simp [q, longFirst_apply]
    ring
  · intro x y z
    simp [f, volume, longFirst_apply]
    ring

def longSecond (t : R) : Transform R where
  toFun := fun x => ![x 0+t*x 4, x 1, x 2-t*x 6, x 3, x 4, x 5, x 6]
  invFun := fun x => ![x 0+(-t)*x 4, x 1, x 2-(-t)*x 6, x 3, x 4, x 5, x 6]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring

lemma longSecond_apply (t : R) (x : V R) : longSecond t x =
    ![x 0+t*x 4, x 1, x 2-t*x 6, x 3, x 4, x 5, x 6] := rfl

set_option maxHeartbeats 700000 in
theorem preserves_longSecond (t : R) : Preserves (longSecond t) := by
  constructor
  · intro x
    simp [q, longSecond_apply]
    ring
  · intro x y z
    simp [f, volume, longSecond_apply]
    ring

def down (t : R) : Transform R where
  toFun := fun x => ![x 0, x 1, x 2+t*x 1, x 3, x 4, x 5-t*x 4, x 6]
  invFun := fun x => ![x 0, x 1, x 2+(-t)*x 1, x 3, x 4, x 5-(-t)*x 4, x 6]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring

lemma down_apply (t : R) (x : V R) : down t x =
    ![x 0, x 1, x 2+t*x 1, x 3, x 4, x 5-t*x 4, x 6] := rfl

set_option maxHeartbeats 700000 in
theorem preserves_down (t : R) : Preserves (down t) := by
  constructor
  · intro x
    simp [q, down_apply]
    ring
  · intro x y z
    simp [f, volume, down_apply]
    ring

def up (t : R) : Transform R where
  toFun := fun x => ![x 0, x 1+t*x 2, x 2, x 3, x 4-t*x 5, x 5, x 6]
  invFun := fun x => ![x 0, x 1+(-t)*x 2, x 2, x 3, x 4-(-t)*x 5, x 5, x 6]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring

lemma up_apply (t : R) (x : V R) : up t x =
    ![x 0, x 1+t*x 2, x 2, x 3, x 4-t*x 5, x 5, x 6] := rfl

set_option maxHeartbeats 700000 in
theorem preserves_up (t : R) : Preserves (up t) := by
  constructor
  · intro x
    simp [q, up_apply]
    ring
  · intro x y z
    simp [f, volume, up_apply]
    ring

end SplitG2
