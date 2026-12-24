/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.E8Eleven.CheckD

/-!
# The finite computation for `E₈` in characteristic `11`: values which are not divisible by `q`

There are three simple roots `a`, `p`, `q` which are not small, and the values of the roots with `a`-coefficient zero are divisible. The sum zero of the level
`w₁ l_p + w₂ l_q = m` and the value of the fibre give the values of `p` and `q`.

* `ratio_check`: the possible ratios `w₁ : w₂` for which a level is not a single fibre.
* `tA_check`: the possible values are in the list `certA`, or are the values `eigX`.
* `certA_check`, `eigX_check`: these values are impossible.
-/

set_option Elab.async false

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1
namespace Eleven

/-- The ratios of the two positive coefficients. -/
def ratios : List (ℤ × ℤ) := [(0, 1), (1, 0), (1, 1)]

/-- The possible values, with a level and a reason: a value whose multiplicity is not symmetric, or a trace or a string. -/
def certA : List ((ℕ × ℕ × ℕ) × (ℤ × ℤ) × List ℤ × ℤ × (ℤ ⊕ Option (Bool × ℤ × ℕ))) := [
  ((6, 0, 7), (1, 1), [-20, 2, 2, 2, 2, 0, 0, 176], 0, .inr (some (true, 6, 4))),
  ((7, 0, 6), (1, 0), [-20, 2, 2, 2, 2, 0, 16, 0], 0, .inr (some (true, -16, 1))),
  ((6, 0, 7), (1, 1), [-20, 2, 2, 2, 2, 2, 0, 160], 1, .inr (some (true, 160, 1))),
  ((7, 0, 6), (1, 1), [-20, 2, 2, 2, 2, 2, 8, 0], 1, .inr (some (true, 16, 5))),
  ((6, 0, 7), (1, 1), [-22, 2, 2, 2, 2, 2, 0, 192], 1, .inr (some (true, 192, 1))),
  ((7, 0, 6), (1, 0), [-22, 2, 2, 2, 2, 2, 16, 0], 0, .inr (some (true, 24, 5))),
  ((6, 1, 7), (1, 1), [2, -20, 2, 2, 2, 2, 0, 220], 1, .inl (-20)),
  ((6, 5, 7), (1, 1), [0, 2, 2, 2, 2, -20, 0, 176], 0, .inr (some (true, 6, 4))),
  ((7, 5, 6), (1, 0), [0, 2, 2, 2, 2, -20, 22, 0], 0, .inr (some (true, 6, 4))),
  ((7, 5, 6), (1, 1), [0, 2, 2, 2, 2, -20, 176, 0], 0, .inr (some (true, 6, 4))),
  ((6, 5, 7), (1, 1), [2, 2, 2, 2, 2, -20, 0, 160], 1, .inr (some (true, 160, 1))),
  ((7, 5, 6), (1, 0), [2, 2, 2, 2, 2, -20, 20, 0], 0, .inr (some (true, -20, 1))),
  ((7, 5, 6), (1, 1), [2, 2, 2, 2, 2, -20, 160, 0], 1, .inr (some (true, 160, 1))),
  ((6, 5, 7), (1, 1), [2, 2, 2, 2, 2, -22, 0, 192], 1, .inr (some (true, 192, 1))),
  ((7, 5, 6), (1, 0), [2, 2, 2, 2, 2, -22, 24, 0], 0, .inr (some (true, -24, 1))),
  ((7, 5, 6), (1, 1), [2, 2, 2, 2, 2, -22, 192, 0], 1, .inr (some (true, 192, 1))),
  ((7, 5, 6), (0, 1), [0, 2, 2, 2, 2, 24, -44, 0], 0, .inr (some (true, -30, 4))),
  ((7, 5, 6), (0, 1), [2, 2, 2, 2, 2, 20, -40, 0], 1, .inr (some (true, -40, 1))),
  ((7, 5, 6), (0, 1), [2, 2, 2, 2, 2, 26, -48, 0], 1, .inr (some (true, -48, 1)))]

/-- The values of the simple roots outside `S`, and zero in `S`. -/
def fill0 : List Bool → List ℤ → List ℤ
  | true :: S, ts => 0 :: fill0 S ts
  | false :: S, t :: ts => t :: fill0 S ts
  | _, _ => []

/-- The coefficient of a simple root in `S`. -/
def kf (S : List Bool) (k : List ℕ) (s : ℕ) : ℕ := (fill S k (List.replicate 8 0)).getD s 0

/-- A level. -/
def lv (a p q : ℕ) (w₁ w₂ m : ℤ) : List (List ℤ) := Z8.filter fun l => l.getD a 0 = 0 ∧ w₁ * l.getD p 0 + w₂ * l.getD q 0 = m

/-- A point which is excluded by two strings. -/
def eigX : List ℤ := [-20, 2, 2, 2, 2, 2, 12, 0]

/-- The test for one ratio. -/
def tA (S : List Bool) (ts : List ℕ) (b : ℕ) (kp kq : ℤ) (a p q : Fin 8) (w₁ w₂ : ℤ) : Bool :=
  let base := fill0 S (castL ts)
  let s := List.ofFn fun s : Fin 8 => ((lv a p q w₁ w₂ (w₁ * kp + w₂ * kq)).map (·.getD s 0)).sum
  two kp kq (-20 - (b : ℤ)) (s.getD p 0) (s.getD q 0) (-dotL s base) fun x y => (w₂ == 0 && decide (y ≤ 2)) || ((w₁ == 0 && decide (x ≤ 2)) ||
    let X := List.ofFn fun s : Fin 8 => if s = p then x else if s = q then y else base.getD s 0
    ((certA.any fun z => z.1 == ((a : ℕ), (p : ℕ), (q : ℕ)) && (z.2.1 == (w₁, w₂) && z.2.2.1 == X)) || (((a : ℕ), (p : ℕ), (q : ℕ)) == (7, 0, 6) && ((w₁, w₂) == (1, 0) && X == eigX))))

/-- The conditions on the three simple roots. -/
def rol (S : List Bool) (k : List ℕ) (a p q : Fin 8) : Bool :=
  decide (p < q) && (!(a == p) && (!(a == q) && (S.getD a false && (S.getD p false && (S.getD q false && kf S k a == 0)))))

theorem tA_check : ∀ y ∈ list3, ∀ a p q : Fin 8, rol y.1 y.2.1 a p q = true →
    ∀ w ∈ ratios, w.1 * (kf y.1 y.2.1 p : ℤ) + w.2 * (kf y.1 y.2.1 q : ℤ) ≠ 0 → tA y.1 y.2.2.1 y.2.2.2 (kf y.1 y.2.1 p) (kf y.1 y.2.1 q) a p q w.1 w.2 = true := by decide +kernel

theorem ratio_check : ∀ y ∈ list3, ∀ a p q : Fin 8, rol y.1 y.2.1 a p q = true →
    ∀ l ∈ Z8, l.getD a 0 = 0 → (l.getD p 0 - (kf y.1 y.2.1 p : ℤ)) * (l.getD q 0 - (kf y.1 y.2.1 q : ℤ)) < 0 →
      ∃ w ∈ ratios, 0 < w.1 ∧ 0 < w.2 ∧ w.1 * (l.getD p 0 - (kf y.1 y.2.1 p : ℤ)) + w.2 * (l.getD q 0 - (kf y.1 y.2.1 q : ℤ)) = 0 := by decide +kernel

/-- If a coefficient is zero, then the sum of the values of the fibre is not zero. -/
theorem sumA_check : ∀ y ∈ list3, (∃ s : Fin 8, y.1.getD s false = true ∧ kf y.1 y.2.1 s = 0) → (vals3 y.1 y.2.1 y.2.2.1 y.2.2.2).sum ≠ 0 := by decide +kernel

/-- An entry of the list `certA` is correct. -/
def okA (z : (ℕ × ℕ × ℕ) × (ℤ × ℤ) × List ℤ × ℤ × (ℤ ⊕ Option (Bool × ℤ × ℕ))) : Bool :=
  let vs := (lv z.1.1 z.1.2.1 z.1.2.2 z.2.1.1 z.2.1.2 z.2.2.2.1).map fun l => dotL l z.2.2.1
  match z.2.2.2.2 with
  | .inl v => !(z.2.2.2.1 == 0) && !(vs.count v == vs.count (-v))
  | .inr kd => okK (z.2.2.2.1 == 0) vs kd

theorem certA_check : ∀ z ∈ certA, okA z = true := by decide +kernel

theorem eigX_check : (∀ k ∈ ([2, 6] : List ℕ), 0 < k ∧ ¬ (11 : ℤ) ∣ -16 - 2 * (k : ℤ) ∧ (k : ℤ) + (-16 - 2 * (k : ℤ)) % 11 ≤ (11 : ℤ) ∧
      ((lv 7 0 6 1 0 0).map fun l => dotL l eigX).count (16 + 2 * (k : ℤ) + 2) < ((lv 7 0 6 1 0 0).map fun l => dotL l eigX).count (16 + 2 * (k : ℤ))) ∧
    (([2, 6] : List ℕ).map fun k : ℕ => ((k : ℤ) * (-16 - k - 1)) % (11 : ℤ)).Nodup ∧ ((lv 7 0 6 1 0 0).map fun l => dotL l eigX).count 16 < 2 := by decide +kernel

theorem ratios_check : ((1, 0) : ℤ × ℤ) ∈ ratios ∧ ((0, 1) : ℤ × ℤ) ∈ ratios := by decide

theorem pos2' : ∀ E ∈ tab2, ∃ p q : Fin 8, p ≠ q ∧ ∀ s : Fin 8, E.S.getD s false = true ↔ s = p ∨ s = q := by decide +kernel

end Eleven
end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
