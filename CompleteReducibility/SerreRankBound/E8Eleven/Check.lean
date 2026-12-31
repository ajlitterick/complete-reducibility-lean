/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.E8Eleven.Facts

/-!
# The finite computation for `E₈` in characteristic `11`

Let `S` be a set of simple roots which contains all simple roots whose value is not in `{0, 1, 2}`, and let `k` be the coefficients of a positive root at `S`. For given values `ts` of the other simple
roots, the numbers `vs` are the contributions of the simple roots outside `S` to the values of the positive roots with the coefficients `k` at `S`.

* `run`: a test for all `ts ∈ {0, 1, 2}ⁿ`.
* `progB`: the numbers `b` such that `b, b + 2, …, b + 18` are in `vs`.
* `tab1`, `tab2`, `tab3`: all possible pairs `(S, k)` with `1`, `2` and `3` simple roots, by `cand_check`. The first two contain the values of the simple roots which are possible by the sum zero of a level,
  with a certificate for each: a trace which is not zero, or a string which is too short.
* `check3`: the third list is complete. The checks of the other lists and of the certificates are in the files `CheckA` to `CheckC`.
-/

set_option linter.unusedSectionVars false

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1
namespace Eleven

/-- The entries in the set `S`. -/
def key {α : Type*} : List Bool → List α → List α
  | true :: S, x :: l => x :: key S l
  | false :: S, _ :: l => key S l
  | _, _ => []

/-- The entries outside the set `S`. -/
def keep {α : Type*} : List Bool → List α → List α
  | true :: S, _ :: l => keep S l
  | false :: S, x :: l => x :: keep S l
  | _, _ => []

/-- The list with given entries in `S` and outside `S`. -/
def fill {α : Type*} : List Bool → List α → List α → List α
  | true :: S, y :: ks, ts => y :: fill S ks ts
  | false :: S, ks, t :: ts => t :: fill S ks ts
  | _, _, _ => []

/-- The scalar product of two lists. -/
def dotN : List ℕ → List ℕ → ℕ
  | x :: l, y :: m => x * y + dotN l m
  | _, _ => 0

/-- Equality of lists. -/
def eqL : List ℕ → List ℕ → Bool
  | [], [] => true
  | x :: l, y :: m => Nat.beq x y && eqL l m
  | _, _ => false

/-- Insert a set of numbers, given as a bit mask, into a list of sets which are labelled by lists. -/
def ins (l : List ℕ) (m : ℕ) : List (List ℕ × ℕ) → List (List ℕ × ℕ)
  | [] => [(l, m)]
  | (l', m') :: s => bif eqL l l' then (l', m ||| m') :: s else (l', m') :: ins l m s

/-- One step of the scalar product, for sets of partial values. -/
def stp (t : ℕ) : List (List ℕ × ℕ) → List (List ℕ × ℕ)
  | [] => []
  | (x :: l, m) :: s => ins l (m <<< (x * t)) (stp t s)
  | ([], m) :: s => ins [] m (stp t s)

/-- The union of the sets. -/
def uni : List (List ℕ × ℕ) → ℕ
  | [] => 0
  | (_, m) :: s => m ||| uni s

/-- The test `f` for all lists with entries in `{0, 1, 2}`, and for the set of values. -/
def run : ℕ → List (List ℕ × ℕ) → (List ℕ → ℕ → Bool) → Bool
  | 0, st, f => f [] (uni st)
  | n + 1, st, f => run n (stp 0 st) (fun ts m => f (0 :: ts) m) && (run n (stp 1 st) (fun ts m => f (1 :: ts) m) && run n (stp 2 st) fun ts m => f (2 :: ts) m)

/-- The positive roots with given coefficients in `S`. -/
def rowsOf (S : List Bool) (k : List ℕ) : List (List ℕ) := (posE8.filter fun l => key S l == k).map (keep S)

/-- The first state. -/
def st0 : List (List ℕ) → List (List ℕ × ℕ)
  | [] => []
  | l :: R => ins l 1 (st0 R)

/-- The number of simple roots outside `S`. -/
def nk (S : List Bool) : ℕ := (S.filter (!·)).length

/-- The set of numbers as a bit mask. -/
def bits : List ℕ → ℕ
  | [] => 0
  | v :: l => 2 ^ v ||| bits l

/-- The mask of the numbers `b` such that `b, b + 2, …, b + 18` are in the set. -/
def prog (m : ℕ) : ℕ :=
  let m₁ := m &&& (m >>> 2)
  let m₂ := m₁ &&& (m₁ >>> 4)
  m₂ &&& (m₂ >>> 8) &&& (m₁ >>> 16)

/-- The first numbers of progressions. -/
def progB (vs : List ℕ) : List ℕ := (List.range 64).filter fun b => (prog (bits vs)).testBit b

/-- The test `f` for all values which contain a progression. -/
def full (S : List Bool) (k : List ℕ) (f : List ℕ → List ℕ → Bool) : Bool :=
  run (nk S) (st0 (rowsOf S k)) fun ts m => Nat.beq (prog m) 0 || f ts ((rowsOf S k).map fun l => dotN l ts)

/-- The sum of two lists. -/
def addL : List ℕ → List ℕ → List ℕ
  | x :: l, y :: m => (x + y) :: addL l m
  | [], m => m
  | l, [] => l

/-- The sum of the lists. -/
def cols : List (List ℕ) → List ℕ
  | [] => []
  | l :: R => addL l (cols R)

/-- The test `f` for all values which contain a progression, and whose sum is divisible by the number of values. -/
def full' (S : List Bool) (k : List ℕ) (f : List ℕ → List ℕ → Bool) : Bool :=
  run (nk S) (st0 (rowsOf S k)) fun ts m => Nat.beq (prog m) 0 || (!Nat.beq (dotN (cols (rowsOf S k)) ts % (rowsOf S k).length) 0 || f ts ((rowsOf S k).map fun l => dotN l ts))

/-- A certificate for the values `X`: a set of simple roots, a fibre, and the reason why the values are impossible. -/
structure Cert where
  /-- The values of the simple roots. -/
  X : List ℤ
  /-- The set contains the simple roots with a value greater than `2`. -/
  big : Bool
  /-- The coefficients of the roots in the fibre. -/
  k : List ℤ
  /-- The kind: the trace, or a string. -/
  kind : Option (Bool × ℤ × ℕ)

/-- The first list. -/
structure Ent1 where
  /-- The set of simple roots. -/
  S : List Bool
  /-- The simple root outside the Levi subgroup. -/
  c : ℕ
  /-- The coefficient. -/
  k : ℕ
  /-- The possible values. -/
  L : List Cert

/-- The second list. -/
structure Ent2 where
  /-- The set of simple roots. -/
  S : List Bool
  /-- The first simple root. -/
  c₀ : ℕ
  /-- The second simple root. -/
  c₁ : ℕ
  /-- The first coefficient. -/
  k₀ : ℕ
  /-- The second coefficient. -/
  k₁ : ℕ
  /-- The sum of the first level. -/
  s₀ : List ℤ
  /-- The sum of the second level. -/
  s₁ : List ℤ
  /-- The possible values, if the first simple root is outside the Levi subgroup. -/
  L₀ : List Cert
  /-- The possible values, if the second simple root is outside the Levi subgroup. -/
  L₁ : List Cert

/-- The first list: one simple root is not small. -/
def tab1 : List Ent1 := [
  ⟨[true, false, false, false, false, false, false, false], 0, 1,
    [⟨[-20, 2, 2, 2, 2, 2, 1, 2], false, [0], some (true, -20, 1)⟩,
    ⟨[-20, 2, 2, 2, 2, 2, 2, 0], false, [2], some (true, 10, 1)⟩]⟩,
  ⟨[false, false, false, false, false, false, false, true], 7, 1,
    [⟨[0, 0, 2, 2, 2, 2, 2, -22], false, [0], some (true, 16, 6)⟩,
    ⟨[0, 2, 1, 1, 2, 2, 2, -20], false, [0], some (true, 15, 5)⟩,
    ⟨[0, 2, 2, 2, 0, 2, 2, -20], false, [0], some (true, 24, 1)⟩,
    ⟨[0, 2, 2, 2, 2, 1, 2, -23], false, [0], some (true, -16, 1)⟩,
    ⟨[0, 2, 2, 2, 2, 2, 0, -22], false, [0], some (true, 14, 8)⟩,
    ⟨[1, 1, 1, 2, 2, 2, 1, -21], false, [0], some (true, -25, 1)⟩,
    ⟨[1, 1, 2, 2, 1, 1, 2, -20], false, [0], some (true, -25, 1)⟩,
    ⟨[1, 1, 2, 2, 2, 2, 1, -23], false, [0], some (true, -29, 1)⟩,
    ⟨[1, 2, 2, 2, 2, 1, 0, -21], false, [0], some (true, -28, 1)⟩,
    ⟨[2, 0, 0, 2, 2, 2, 2, -20], false, [1], some (true, 12, 5)⟩,
    ⟨[2, 0, 2, 2, 2, 0, 2, -20], false, [1], some (true, 18, 2)⟩,
    ⟨[2, 0, 2, 2, 2, 2, 2, -24], false, [1], some (true, 12, 7)⟩,
    ⟨[2, 1, 1, 2, 2, 1, 1, -20], false, [0], some (true, -26, 2)⟩,
    ⟨[2, 2, 0, 2, 2, 2, 0, -20], false, [0], some (true, 24, 2)⟩,
    ⟨[2, 2, 1, 1, 2, 2, 2, -22], false, [0], some (true, -24, 1)⟩,
    ⟨[2, 2, 2, 2, 0, 2, 2, -22], false, [1], some (true, 18, 3)⟩,
    ⟨[2, 2, 2, 2, 1, 1, 1, -21], false, [1], some (true, -21, 2)⟩,
    ⟨[2, 2, 2, 2, 2, 0, 0, -20], false, [1], some (true, 20, 1)⟩,
    ⟨[2, 2, 2, 2, 2, 1, 2, -25], false, [0], some (true, 24, 5)⟩,
    ⟨[2, 2, 2, 2, 2, 2, 0, -24], false, [1], some (true, 24, 1)⟩]⟩]

/-- The second list: two simple roots are not small. -/
def tab2 : List Ent2 := [
  ⟨[true, true, false, false, false, false, false, false], 0, 1, 0, 1, [], [35, 56, 70, 105, 84, 63, 42, 21],
    [],
    [⟨[14, -20, 0, 2, 2, 2, 2, 2], true, [0, 1], none⟩,
    ⟨[10, -20, 2, 2, 2, 2, 2, 2], true, [0, 1], none⟩]⟩,
  ⟨[true, true, false, false, false, false, false, false], 0, 1, 1, 1, [64, 80, 112, 160, 128, 96, 64, 32], [35, 56, 70, 105, 84, 63, 42, 21],
    [⟨[-46, 22, 2, 2, 2, 2, 2, 2], true, [0, 1], none⟩],
    []⟩,
  ⟨[true, true, false, false, false, false, false, false], 0, 1, 1, 2, [64, 80, 112, 160, 128, 96, 64, 32], [35, 56, 70, 105, 84, 63, 42, 21],
    [],
    []⟩,
  ⟨[true, false, true, false, false, false, false, false], 0, 2, 0, 1, [], [21, 30, 42, 60, 48, 36, 24, 12],
    [],
    [⟨[22, 1, -20, 2, 2, 2, 2, 1], false, [3], some (true, -16, 1)⟩,
    ⟨[20, 2, -20, 2, 2, 2, 2, 2], true, [0, 1], none⟩]⟩,
  ⟨[true, false, true, false, false, false, false, false], 0, 2, 1, 1, [64, 80, 112, 160, 128, 96, 64, 32], [21, 30, 42, 60, 48, 36, 24, 12],
    [⟨[-28, 2, 6, 2, 2, 2, 2, 2], true, [0, 1], none⟩],
    []⟩,
  ⟨[true, false, true, false, false, false, false, false], 0, 2, 1, 2, [64, 80, 112, 160, 128, 96, 64, 32], [35, 50, 70, 100, 80, 60, 40, 20],
    [],
    []⟩,
  ⟨[true, false, false, false, false, false, true, false], 0, 6, 0, 1, [], [36, 54, 72, 108, 90, 72, 54, 27],
    [],
    []⟩,
  ⟨[true, false, false, false, false, false, true, false], 0, 6, 1, 0, [64, 80, 112, 160, 128, 96, 64, 32], [],
    [⟨[-20, 2, 2, 2, 2, 0, 5, 0], false, [0], some (true, -5, 1)⟩,
    ⟨[-20, 2, 2, 2, 2, 0, 4, 2], false, [0], some (true, 16, 2)⟩,
    ⟨[-22, 2, 2, 2, 2, 2, 4, 0], true, [0, 1], none⟩,
    ⟨[-22, 2, 2, 2, 2, 2, 3, 2], true, [0, 1], none⟩],
    []⟩,
  ⟨[true, false, false, false, false, false, true, false], 0, 6, 1, 1, [64, 80, 112, 160, 128, 96, 64, 32], [36, 54, 72, 108, 90, 72, 54, 27],
    [],
    []⟩,
  ⟨[true, false, false, false, false, false, true, false], 0, 6, 1, 2, [64, 80, 112, 160, 128, 96, 64, 32], [36, 54, 72, 108, 90, 72, 54, 27],
    [],
    [⟨[20, 2, 2, 2, 2, 2, -28, 0], true, [0, 1], none⟩,
    ⟨[20, 2, 2, 2, 2, 2, -29, 2], true, [0, 1], none⟩]⟩,
  ⟨[true, false, false, false, false, false, false, true], 0, 7, 0, 1, [], [56, 84, 112, 168, 140, 112, 84, 56],
    [],
    []⟩,
  ⟨[true, false, false, false, false, false, false, true], 0, 7, 1, 0, [64, 80, 112, 160, 128, 96, 64, 32], [],
    [⟨[-20, 0, 0, 2, 2, 2, 0, 16], false, [0], some (true, -16, 1)⟩,
    ⟨[-20, 0, 0, 2, 2, 2, 2, 12], true, [0, 1], none⟩,
    ⟨[-22, 0, 0, 2, 2, 2, 2, 16], true, [0, 1], none⟩,
    ⟨[-20, 0, 2, 0, 2, 2, 2, 15], false, [1], some (true, 19, 1)⟩,
    ⟨[-20, 0, 2, 1, 1, 2, 1, 16], false, [0], some (true, -28, 1)⟩,
    ⟨[-20, 0, 2, 2, 0, 1, 2, 16], false, [0], some (true, -28, 2)⟩,
    ⟨[-20, 0, 2, 2, 0, 2, 2, 13], true, [0, 1], none⟩,
    ⟨[-22, 0, 2, 2, 0, 2, 2, 17], true, [0, 1], none⟩,
    ⟨[-20, 0, 2, 2, 1, 0, 1, 17], false, [0], some (true, -26, 1)⟩,
    ⟨[-20, 0, 2, 2, 1, 1, 1, 14], true, [0, 1], none⟩,
    ⟨[-22, 0, 2, 2, 1, 1, 1, 18], true, [0, 1], none⟩,
    ⟨[-20, 0, 2, 2, 2, 0, 0, 15], true, [0, 1], none⟩,
    ⟨[-22, 0, 2, 2, 2, 0, 0, 19], true, [0, 1], none⟩,
    ⟨[-20, 0, 2, 2, 2, 0, 2, 11], true, [0, 1], none⟩,
    ⟨[-22, 0, 2, 2, 2, 0, 2, 15], false, [0], some (true, -17, 2)⟩,
    ⟨[-24, 0, 2, 2, 2, 0, 2, 19], true, [0, 1], none⟩,
    ⟨[-20, 0, 2, 2, 2, 1, 0, 12], true, [0, 1], none⟩,
    ⟨[-22, 0, 2, 2, 2, 1, 0, 16], false, [0], some (true, -28, 1)⟩,
    ⟨[-24, 0, 2, 2, 2, 1, 0, 20], true, [0, 1], none⟩,
    ⟨[-20, 0, 2, 2, 2, 2, 0, 9], true, [0, 1], none⟩,
    ⟨[-22, 0, 2, 2, 2, 2, 0, 13], true, [0, 1], none⟩,
    ⟨[-24, 0, 2, 2, 2, 2, 0, 17], true, [0, 1], none⟩,
    ⟨[-26, 0, 2, 2, 2, 2, 0, 21], true, [0, 1], none⟩,
    ⟨[-20, 0, 2, 2, 2, 2, 2, 5], true, [0, 1], none⟩,
    ⟨[-22, 0, 2, 2, 2, 2, 2, 9], true, [0, 1], none⟩,
    ⟨[-24, 0, 2, 2, 2, 2, 2, 13], false, [1], some (true, -8, 6)⟩,
    ⟨[-26, 0, 2, 2, 2, 2, 2, 17], true, [0, 1], none⟩,
    ⟨[-28, 0, 2, 2, 2, 2, 2, 21], true, [0, 1], none⟩,
    ⟨[-20, 1, 1, 1, 2, 1, 1, 16], false, [0], some (true, -27, 1)⟩,
    ⟨[-20, 1, 1, 1, 2, 1, 2, 14], true, [0, 1], none⟩,
    ⟨[-21, 1, 1, 1, 2, 1, 2, 16], true, [0, 1], none⟩,
    ⟨[-20, 1, 1, 1, 2, 2, 0, 15], true, [0, 1], none⟩,
    ⟨[-21, 1, 1, 1, 2, 2, 0, 17], true, [0, 1], none⟩,
    ⟨[-20, 1, 1, 1, 2, 2, 1, 13], true, [0, 1], none⟩,
    ⟨[-21, 1, 1, 1, 2, 2, 1, 15], false, [0], some (true, -29, 1)⟩,
    ⟨[-22, 1, 1, 1, 2, 2, 1, 17], true, [0, 1], none⟩,
    ⟨[-20, 1, 1, 1, 2, 2, 2, 11], true, [0, 1], none⟩,
    ⟨[-21, 1, 1, 1, 2, 2, 2, 13], true, [0, 1], none⟩,
    ⟨[-22, 1, 1, 1, 2, 2, 2, 15], true, [0, 1], none⟩,
    ⟨[-23, 1, 1, 1, 2, 2, 2, 17], true, [0, 1], none⟩,
    ⟨[-21, 1, 1, 2, 1, 1, 2, 15], false, [0], some (true, -26, 1)⟩,
    ⟨[-21, 1, 1, 2, 1, 2, 0, 16], false, [0], some (true, -28, 2)⟩,
    ⟨[-21, 1, 1, 2, 1, 2, 2, 12], true, [0, 1], none⟩,
    ⟨[-23, 1, 1, 2, 1, 2, 2, 16], true, [0, 1], none⟩,
    ⟨[-21, 1, 1, 2, 2, 0, 1, 16], false, [0], some (true, -28, 1)⟩,
    ⟨[-21, 1, 1, 2, 2, 1, 1, 13], true, [0, 1], none⟩,
    ⟨[-23, 1, 1, 2, 2, 1, 1, 17], true, [0, 1], none⟩,
    ⟨[-21, 1, 1, 2, 2, 1, 2, 11], true, [0, 1], none⟩,
    ⟨[-24, 1, 1, 2, 2, 1, 2, 17], true, [0, 1], none⟩,
    ⟨[-21, 1, 1, 2, 2, 2, 0, 12], true, [0, 1], none⟩,
    ⟨[-24, 1, 1, 2, 2, 2, 0, 18], true, [0, 1], none⟩,
    ⟨[-21, 1, 1, 2, 2, 2, 1, 10], true, [0, 1], none⟩,
    ⟨[-23, 1, 1, 2, 2, 2, 1, 14], false, [0], some (true, -30, 1)⟩,
    ⟨[-25, 1, 1, 2, 2, 2, 1, 18], true, [0, 1], none⟩,
    ⟨[-21, 1, 1, 2, 2, 2, 2, 8], true, [0, 1], none⟩,
    ⟨[-23, 1, 1, 2, 2, 2, 2, 12], true, [0, 1], none⟩,
    ⟨[-24, 1, 1, 2, 2, 2, 2, 14], true, [0, 1], none⟩,
    ⟨[-26, 1, 1, 2, 2, 2, 2, 18], true, [0, 1], none⟩,
    ⟨[-21, 2, 0, 1, 2, 2, 2, 14], false, [0], some (true, -30, 4)⟩,
    ⟨[-20, 2, 0, 2, 0, 2, 2, 15], false, [1], some (true, 13, 5)⟩,
    ⟨[-20, 2, 0, 2, 1, 1, 1, 16], false, [0], some (true, -28, 2)⟩,
    ⟨[-20, 2, 0, 2, 1, 2, 1, 13], true, [0, 1], none⟩,
    ⟨[-22, 2, 0, 2, 1, 2, 1, 17], true, [0, 1], none⟩,
    ⟨[-20, 2, 0, 2, 2, 0, 0, 17], false, [0], some (true, -17, 1)⟩,
    ⟨[-20, 2, 0, 2, 2, 0, 2, 13], true, [0, 1], none⟩,
    ⟨[-22, 2, 0, 2, 2, 0, 2, 17], true, [0, 1], none⟩,
    ⟨[-20, 2, 0, 2, 2, 2, 0, 11], true, [0, 1], none⟩,
    ⟨[-22, 2, 0, 2, 2, 2, 0, 15], false, [0], some (true, -15, 1)⟩,
    ⟨[-24, 2, 0, 2, 2, 2, 0, 19], true, [0, 1], none⟩,
    ⟨[-20, 2, 0, 2, 2, 2, 2, 7], true, [0, 1], none⟩,
    ⟨[-22, 2, 0, 2, 2, 2, 2, 11], true, [0, 1], none⟩,
    ⟨[-24, 2, 0, 2, 2, 2, 2, 15], true, [0, 1], none⟩,
    ⟨[-26, 2, 0, 2, 2, 2, 2, 19], true, [0, 1], none⟩,
    ⟨[-20, 2, 2, 0, 1, 2, 1, 16], false, [0], some (true, -28, 1)⟩,
    ⟨[-20, 2, 2, 0, 2, 1, 0, 17], false, [0], some (true, -27, 1)⟩,
    ⟨[-20, 2, 2, 0, 2, 2, 0, 14], true, [0, 1], none⟩,
    ⟨[-22, 2, 2, 0, 2, 2, 0, 18], true, [0, 1], none⟩,
    ⟨[-20, 2, 2, 0, 2, 2, 2, 10], true, [0, 1], none⟩,
    ⟨[-24, 2, 2, 0, 2, 2, 2, 18], true, [0, 1], none⟩,
    ⟨[-20, 2, 2, 1, 0, 1, 2, 16], false, [0], some (true, -25, 1)⟩,
    ⟨[-20, 2, 2, 1, 1, 0, 1, 17], false, [0], some (true, -27, 2)⟩,
    ⟨[-20, 2, 2, 1, 1, 1, 1, 14], true, [0, 1], none⟩,
    ⟨[-22, 2, 2, 1, 1, 1, 1, 18], true, [0, 1], none⟩,
    ⟨[-20, 2, 2, 1, 1, 1, 2, 12], true, [0, 1], none⟩,
    ⟨[-23, 2, 2, 1, 1, 1, 2, 18], true, [0, 1], none⟩,
    ⟨[-20, 2, 2, 1, 1, 2, 0, 13], true, [0, 1], none⟩,
    ⟨[-23, 2, 2, 1, 1, 2, 0, 19], true, [0, 1], none⟩,
    ⟨[-20, 2, 2, 1, 1, 2, 1, 11], true, [0, 1], none⟩,
    ⟨[-22, 2, 2, 1, 1, 2, 1, 15], false, [0], some (true, -29, 1)⟩,
    ⟨[-24, 2, 2, 1, 1, 2, 1, 19], true, [0, 1], none⟩,
    ⟨[-20, 2, 2, 1, 1, 2, 2, 9], true, [0, 1], none⟩,
    ⟨[-22, 2, 2, 1, 1, 2, 2, 13], true, [0, 1], none⟩,
    ⟨[-23, 2, 2, 1, 1, 2, 2, 15], true, [0, 1], none⟩,
    ⟨[-25, 2, 2, 1, 1, 2, 2, 19], true, [0, 1], none⟩,
    ⟨[-23, 2, 2, 1, 2, 1, 2, 14], false, [0], some (true, -30, 2)⟩,
    ⟨[-20, 2, 2, 2, 0, 0, 0, 18], false, [0], some (true, -18, 1)⟩,
    ⟨[-20, 2, 2, 2, 0, 0, 2, 14], true, [0, 1], none⟩,
    ⟨[-22, 2, 2, 2, 0, 0, 2, 18], true, [0, 1], none⟩,
    ⟨[-20, 2, 2, 2, 0, 1, 0, 15], true, [0, 1], none⟩,
    ⟨[-22, 2, 2, 2, 0, 1, 0, 19], true, [0, 1], none⟩,
    ⟨[-20, 2, 2, 2, 0, 1, 2, 11], true, [0, 1], none⟩,
    ⟨[-22, 2, 2, 2, 0, 1, 2, 15], false, [0], some (true, -29, 2)⟩,
    ⟨[-24, 2, 2, 2, 0, 1, 2, 19], true, [0, 1], none⟩,
    ⟨[-20, 2, 2, 2, 0, 2, 0, 12], true, [0, 1], none⟩,
    ⟨[-22, 2, 2, 2, 0, 2, 0, 16], false, [0], some (true, -18, 2)⟩,
    ⟨[-24, 2, 2, 2, 0, 2, 0, 20], true, [0, 1], none⟩,
    ⟨[-20, 2, 2, 2, 0, 2, 2, 8], true, [0, 1], none⟩,
    ⟨[-22, 2, 2, 2, 0, 2, 2, 12], true, [0, 1], none⟩,
    ⟨[-24, 2, 2, 2, 0, 2, 2, 16], true, [0, 1], none⟩,
    ⟨[-26, 2, 2, 2, 0, 2, 2, 20], true, [0, 1], none⟩,
    ⟨[-20, 2, 2, 2, 1, 0, 1, 12], true, [0, 1], none⟩,
    ⟨[-22, 2, 2, 2, 1, 0, 1, 16], false, [0], some (true, -27, 1)⟩,
    ⟨[-24, 2, 2, 2, 1, 0, 1, 20], true, [0, 1], none⟩,
    ⟨[-20, 2, 2, 2, 1, 1, 0, 11], true, [0, 1], none⟩,
    ⟨[-25, 2, 2, 2, 1, 1, 0, 21], true, [0, 1], none⟩,
    ⟨[-20, 2, 2, 2, 1, 1, 1, 9], true, [0, 1], none⟩,
    ⟨[-22, 2, 2, 2, 1, 1, 1, 13], true, [0, 1], none⟩,
    ⟨[-24, 2, 2, 2, 1, 1, 1, 17], true, [0, 1], none⟩,
    ⟨[-26, 2, 2, 2, 1, 1, 1, 21], true, [0, 1], none⟩,
    ⟨[-20, 2, 2, 2, 1, 1, 2, 7], true, [0, 1], none⟩,
    ⟨[-22, 2, 2, 2, 1, 1, 2, 11], true, [0, 1], none⟩,
    ⟨[-25, 2, 2, 2, 1, 1, 2, 17], true, [0, 1], none⟩,
    ⟨[-27, 2, 2, 2, 1, 1, 2, 21], true, [0, 1], none⟩,
    ⟨[-20, 2, 2, 2, 1, 2, 1, 6], true, [0, 1], none⟩,
    ⟨[-22, 2, 2, 2, 1, 2, 1, 10], true, [0, 1], none⟩,
    ⟨[-24, 2, 2, 2, 1, 2, 1, 14], false, [0], some (true, -30, 1)⟩,
    ⟨[-26, 2, 2, 2, 1, 2, 1, 18], true, [0, 1], none⟩,
    ⟨[-28, 2, 2, 2, 1, 2, 1, 22], true, [0, 1], none⟩,
    ⟨[-20, 2, 2, 2, 2, 0, 0, 10], true, [0, 1], none⟩,
    ⟨[-22, 2, 2, 2, 2, 0, 0, 14], true, [0, 1], none⟩,
    ⟨[-24, 2, 2, 2, 2, 0, 0, 18], true, [0, 1], none⟩,
    ⟨[-26, 2, 2, 2, 2, 0, 0, 22], true, [0, 1], none⟩,
    ⟨[-20, 2, 2, 2, 2, 0, 1, 8], true, [0, 1], none⟩,
    ⟨[-27, 2, 2, 2, 2, 0, 1, 22], true, [0, 1], none⟩,
    ⟨[-20, 2, 2, 2, 2, 0, 2, 6], true, [0, 1], none⟩,
    ⟨[-22, 2, 2, 2, 2, 0, 2, 10], true, [0, 1], none⟩,
    ⟨[-24, 2, 2, 2, 2, 0, 2, 14], false, [0], some (true, 28, 2)⟩,
    ⟨[-26, 2, 2, 2, 2, 0, 2, 18], true, [0, 1], none⟩,
    ⟨[-28, 2, 2, 2, 2, 0, 2, 22], true, [0, 1], none⟩,
    ⟨[-20, 2, 2, 2, 2, 1, 0, 7], true, [0, 1], none⟩,
    ⟨[-22, 2, 2, 2, 2, 1, 0, 11], true, [0, 1], none⟩,
    ⟨[-24, 2, 2, 2, 2, 1, 0, 15], false, [0], some (true, -29, 1)⟩,
    ⟨[-26, 2, 2, 2, 2, 1, 0, 19], true, [0, 1], none⟩,
    ⟨[-20, 2, 2, 2, 2, 1, 1, 5], true, [0, 1], none⟩,
    ⟨[-22, 2, 2, 2, 2, 1, 1, 9], true, [0, 1], none⟩,
    ⟨[-27, 2, 2, 2, 2, 1, 1, 19], true, [0, 1], none⟩,
    ⟨[-20, 2, 2, 2, 2, 2, 0, 4], true, [0, 1], none⟩,
    ⟨[-22, 2, 2, 2, 2, 2, 0, 8], true, [0, 1], none⟩,
    ⟨[-24, 2, 2, 2, 2, 2, 0, 12], true, [0, 1], none⟩,
    ⟨[-26, 2, 2, 2, 2, 2, 0, 16], true, [0, 1], none⟩,
    ⟨[-28, 2, 2, 2, 2, 2, 0, 20], true, [0, 1], none⟩,
    ⟨[-22, 2, 2, 2, 2, 2, 1, 6], true, [0, 1], none⟩,
    ⟨[-29, 2, 2, 2, 2, 2, 1, 20], true, [0, 1], none⟩,
    ⟨[-22, 2, 2, 2, 2, 2, 2, 4], true, [0, 1], none⟩,
    ⟨[-24, 2, 2, 2, 2, 2, 2, 8], true, [0, 1], none⟩,
    ⟨[-28, 2, 2, 2, 2, 2, 2, 16], true, [0, 1], none⟩,
    ⟨[-30, 2, 2, 2, 2, 2, 2, 20], true, [0, 1], none⟩],
    []⟩,
  ⟨[true, false, false, false, false, false, false, true], 0, 7, 1, 1, [64, 80, 112, 160, 128, 96, 64, 32], [56, 84, 112, 168, 140, 112, 84, 56],
    [],
    []⟩,
  ⟨[true, false, false, false, false, false, false, true], 0, 7, 2, 1, [28, 35, 49, 70, 56, 42, 28, 14], [56, 84, 112, 168, 140, 112, 84, 56],
    [],
    []⟩,
  ⟨[false, true, true, false, false, false, false, false], 1, 2, 1, 1, [35, 56, 70, 105, 84, 63, 42, 21], [21, 30, 42, 60, 48, 36, 24, 12],
    [],
    []⟩,
  ⟨[false, true, true, false, false, false, false, false], 1, 2, 1, 2, [35, 56, 70, 105, 84, 63, 42, 21], [35, 50, 70, 100, 80, 60, 40, 20],
    [],
    []⟩,
  ⟨[false, true, false, false, false, false, true, false], 1, 6, 1, 0, [35, 56, 70, 105, 84, 63, 42, 21], [],
    [],
    []⟩,
  ⟨[false, true, false, false, false, false, true, false], 1, 6, 1, 1, [35, 56, 70, 105, 84, 63, 42, 21], [36, 54, 72, 108, 90, 72, 54, 27],
    [],
    []⟩,
  ⟨[false, true, false, false, false, false, false, true], 1, 7, 1, 0, [35, 56, 70, 105, 84, 63, 42, 21], [],
    [⟨[0, -20, 1, 2, 2, 2, 2, 22], true, [0, 1], none⟩,
    ⟨[1, -20, 2, 2, 2, 1, 1, 22], true, [0, 1], none⟩,
    ⟨[1, -20, 2, 2, 2, 1, 2, 20], false, [0], some (true, -30, 1)⟩,
    ⟨[1, -20, 2, 2, 2, 2, 1, 19], true, [0, 1], none⟩,
    ⟨[2, -20, 0, 2, 2, 2, 2, 22], true, [0, 1], none⟩],
    []⟩,
  ⟨[false, true, false, false, false, false, false, true], 1, 7, 1, 1, [35, 56, 70, 105, 84, 63, 42, 21], [56, 84, 112, 168, 140, 112, 84, 56],
    [],
    [⟨[0, 12, 2, 2, 2, 2, 2, -40], true, [0, 1], none⟩,
    ⟨[1, 11, 2, 2, 2, 2, 1, -38], false, [0], some (true, -49, 1)⟩,
    ⟨[2, 10, 2, 2, 2, 2, 0, -36], true, [0, 1], none⟩,
    ⟨[2, 8, 2, 2, 2, 2, 2, -36], true, [0, 1], none⟩,
    ⟨[2, 12, 2, 2, 2, 2, 2, -42], true, [0, 1], none⟩]⟩,
  ⟨[false, true, false, false, false, false, false, true], 1, 7, 2, 1, [35, 56, 70, 105, 84, 63, 42, 21], [56, 84, 112, 168, 140, 112, 84, 56],
    [],
    []⟩,
  ⟨[false, false, true, false, false, false, false, true], 2, 7, 1, 0, [21, 30, 42, 60, 48, 36, 24, 12], [],
    [],
    []⟩,
  ⟨[false, false, true, false, false, false, false, true], 2, 7, 2, 1, [35, 50, 70, 100, 80, 60, 40, 20], [56, 84, 112, 168, 140, 112, 84, 56],
    [],
    []⟩,
  ⟨[false, false, false, false, false, true, true, false], 5, 6, 1, 0, [24, 36, 48, 72, 60, 48, 32, 16], [],
    [⟨[0, 2, 2, 2, 2, -20, 16, 1], false, [0], some (true, -17, 1)⟩,
    ⟨[2, 2, 2, 2, 2, -20, 15, 0], true, [0, 1], none⟩,
    ⟨[2, 2, 2, 2, 2, -22, 18, 0], true, [0, 1], none⟩,
    ⟨[2, 2, 2, 2, 2, -20, 14, 2], true, [0, 1], none⟩,
    ⟨[2, 2, 2, 2, 2, -22, 17, 2], true, [0, 1], none⟩],
    []⟩,
  ⟨[false, false, false, false, false, true, true, false], 5, 6, 1, 1, [24, 36, 48, 72, 60, 48, 32, 16], [36, 54, 72, 108, 90, 72, 54, 27],
    [],
    [⟨[0, 2, 2, 2, 2, 21, -41, 2], true, [0, 1], none⟩,
    ⟨[1, 1, 2, 2, 2, 22, -42, 2], true, [0, 1], none⟩,
    ⟨[2, 2, 2, 2, 2, 20, -40, 0], true, [0, 1], none⟩,
    ⟨[2, 2, 2, 2, 2, 17, -37, 2], true, [0, 1], none⟩]⟩,
  ⟨[false, false, false, false, false, true, true, false], 5, 6, 2, 1, [30, 45, 60, 90, 75, 60, 40, 20], [36, 54, 72, 108, 90, 72, 54, 27],
    [],
    []⟩,
  ⟨[false, false, false, false, false, true, true, false], 5, 6, 3, 2, [24, 36, 48, 72, 60, 48, 32, 16], [36, 54, 72, 108, 90, 72, 54, 27],
    [],
    []⟩,
  ⟨[false, false, false, false, false, true, false, true], 5, 7, 1, 0, [24, 36, 48, 72, 60, 48, 32, 16], [],
    [],
    []⟩,
  ⟨[false, false, false, false, false, true, false, true], 5, 7, 1, 1, [24, 36, 48, 72, 60, 48, 32, 16], [56, 84, 112, 168, 140, 112, 84, 56],
    [],
    []⟩,
  ⟨[false, false, false, false, false, true, false, true], 5, 7, 2, 1, [30, 45, 60, 90, 75, 60, 40, 20], [56, 84, 112, 168, 140, 112, 84, 56],
    [],
    []⟩,
  ⟨[false, false, false, false, false, true, false, true], 5, 7, 3, 1, [24, 36, 48, 72, 60, 48, 32, 16], [56, 84, 112, 168, 140, 112, 84, 56],
    [],
    []⟩,
  ⟨[false, false, false, false, false, false, true, true], 6, 7, 1, 0, [36, 54, 72, 108, 90, 72, 54, 27], [],
    [⟨[0, 0, 0, 2, 2, 2, -20, 20], true, [0, 1], none⟩,
    ⟨[0, 0, 2, 2, 2, 0, -20, 20], true, [0, 1], none⟩,
    ⟨[0, 2, 0, 2, 2, 2, -20, 16], true, [0, 1], none⟩,
    ⟨[0, 2, 0, 2, 2, 2, -22, 20], true, [0, 1], none⟩,
    ⟨[0, 2, 1, 1, 2, 1, -21, 22], false, [0], some (true, 4, 6)⟩,
    ⟨[0, 2, 2, 1, 1, 2, -20, 18], true, [0, 1], none⟩,
    ⟨[0, 2, 2, 2, 2, 0, -20, 16], true, [0, 1], none⟩,
    ⟨[0, 2, 2, 2, 2, 0, -22, 20], true, [0, 1], none⟩,
    ⟨[1, 0, 1, 1, 2, 2, -20, 20], true, [0, 1], none⟩,
    ⟨[1, 0, 1, 2, 1, 1, -20, 22], false, [0], some (true, 4, 5)⟩,
    ⟨[1, 0, 2, 2, 2, 1, -21, 18], true, [0, 1], none⟩,
    ⟨[1, 0, 2, 2, 2, 1, -23, 22], false, [0], some (true, 5, 4)⟩,
    ⟨[1, 1, 1, 1, 2, 2, -20, 18], true, [0, 1], none⟩,
    ⟨[1, 1, 1, 1, 2, 2, -22, 22], false, [1], some (true, -9, 5)⟩,
    ⟨[1, 1, 1, 2, 1, 1, -20, 20], true, [0, 1], none⟩,
    ⟨[1, 1, 1, 2, 2, 2, -20, 14], true, [0, 1], none⟩,
    ⟨[1, 1, 1, 2, 2, 2, -22, 18], true, [0, 1], none⟩,
    ⟨[1, 1, 2, 1, 2, 1, -21, 20], true, [0, 1], none⟩,
    ⟨[1, 1, 2, 2, 2, 1, -21, 16], true, [0, 1], none⟩,
    ⟨[1, 1, 2, 2, 2, 1, -23, 20], true, [0, 1], none⟩,
    ⟨[1, 2, 1, 1, 2, 2, -20, 16], true, [0, 1], none⟩,
    ⟨[1, 2, 1, 1, 2, 2, -22, 20], true, [0, 1], none⟩,
    ⟨[1, 2, 1, 2, 1, 1, -20, 18], true, [0, 1], none⟩,
    ⟨[1, 2, 1, 2, 1, 1, -22, 22], false, [0], some (true, 5, 4)⟩,
    ⟨[1, 2, 2, 0, 2, 1, -21, 22], false, [0], some (true, 3, 4)⟩,
    ⟨[1, 2, 2, 1, 1, 0, -20, 22], false, [0], some (true, 4, 6)⟩,
    ⟨[1, 2, 2, 2, 2, 1, -21, 14], true, [0, 1], none⟩,
    ⟨[1, 2, 2, 2, 2, 1, -23, 18], true, [0, 1], none⟩,
    ⟨[1, 2, 2, 2, 2, 1, -25, 22], false, [0], some (true, 7, 4)⟩,
    ⟨[2, 0, 1, 1, 1, 2, -20, 22], false, [1], some (true, -6, 3)⟩,
    ⟨[2, 0, 2, 0, 2, 2, -20, 20], true, [0, 1], none⟩,
    ⟨[2, 0, 2, 2, 2, 2, -20, 12], true, [0, 1], none⟩,
    ⟨[2, 0, 2, 2, 2, 2, -22, 16], true, [0, 1], none⟩,
    ⟨[2, 0, 2, 2, 2, 2, -24, 20], true, [0, 1], none⟩,
    ⟨[2, 1, 1, 1, 1, 2, -20, 20], true, [0, 1], none⟩,
    ⟨[2, 1, 1, 2, 1, 2, -23, 22], false, [0], some (true, -16, 1)⟩,
    ⟨[2, 1, 2, 1, 1, 1, -21, 22], false, [1], some (true, -21, 9)⟩,
    ⟨[2, 1, 2, 2, 1, 1, -20, 16], true, [0, 1], none⟩,
    ⟨[2, 2, 0, 2, 0, 2, -20, 20], true, [0, 1], none⟩,
    ⟨[2, 2, 1, 0, 1, 2, -20, 22], false, [0], some (true, 3, 4)⟩,
    ⟨[2, 2, 1, 1, 1, 2, -20, 18], true, [0, 1], none⟩,
    ⟨[2, 2, 1, 1, 1, 2, -22, 22], false, [0], some (true, 3, 7)⟩,
    ⟨[2, 2, 2, 0, 2, 2, -20, 16], true, [0, 1], none⟩,
    ⟨[2, 2, 2, 0, 2, 2, -22, 20], true, [0, 1], none⟩,
    ⟨[2, 2, 2, 1, 1, 1, -21, 20], true, [0, 1], none⟩,
    ⟨[2, 2, 2, 2, 0, 0, -20, 20], true, [0, 1], none⟩,
    ⟨[2, 2, 2, 2, 1, 1, -20, 14], true, [0, 1], none⟩,
    ⟨[2, 2, 2, 2, 1, 1, -22, 18], true, [0, 1], none⟩,
    ⟨[2, 2, 2, 2, 2, 2, -20, 8], true, [0, 1], none⟩,
    ⟨[2, 2, 2, 2, 2, 2, -22, 12], true, [0, 1], none⟩,
    ⟨[2, 2, 2, 2, 2, 2, -24, 16], true, [0, 1], none⟩,
    ⟨[2, 2, 2, 2, 2, 2, -26, 20], true, [0, 1], none⟩],
    []⟩,
  ⟨[false, false, false, false, false, false, true, true], 6, 7, 1, 1, [36, 54, 72, 108, 90, 72, 54, 27], [56, 84, 112, 168, 140, 112, 84, 56],
    [],
    [⟨[0, 0, 0, 2, 2, 2, 10, -30], true, [0, 1], none⟩,
    ⟨[0, 0, 2, 2, 0, 2, 12, -32], true, [0, 1], none⟩,
    ⟨[0, 0, 2, 2, 2, 0, 10, -30], true, [0, 1], none⟩,
    ⟨[0, 0, 2, 2, 2, 0, 14, -36], true, [0, 1], none⟩,
    ⟨[0, 0, 2, 2, 2, 2, 6, -28], true, [0, 1], none⟩,
    ⟨[0, 0, 2, 2, 2, 2, 10, -34], true, [0, 1], none⟩,
    ⟨[0, 0, 2, 2, 2, 2, 14, -40], true, [0, 1], none⟩,
    ⟨[0, 1, 1, 1, 2, 2, 9, -29], true, [0, 1], none⟩,
    ⟨[0, 1, 1, 2, 2, 2, 3, -23], true, [0, 1], none⟩,
    ⟨[0, 1, 1, 2, 2, 2, 7, -29], true, [0, 1], none⟩,
    ⟨[0, 1, 1, 2, 2, 2, 11, -35], true, [0, 1], none⟩,
    ⟨[0, 1, 2, 2, 2, 1, 15, -41], true, [0, 1], none⟩,
    ⟨[0, 2, 0, 2, 2, 0, 12, -32], true, [0, 1], none⟩,
    ⟨[0, 2, 0, 2, 2, 2, 4, -24], true, [0, 1], none⟩,
    ⟨[0, 2, 0, 2, 2, 2, 8, -30], true, [0, 1], none⟩,
    ⟨[0, 2, 0, 2, 2, 2, 12, -36], true, [0, 1], none⟩,
    ⟨[0, 2, 1, 1, 1, 2, 11, -31], true, [0, 1], none⟩,
    ⟨[0, 2, 1, 1, 2, 1, 12, -33], false, [0], some (true, -30, 1)⟩,
    ⟨[0, 2, 2, 0, 2, 2, 8, -28], true, [0, 1], none⟩,
    ⟨[0, 2, 2, 0, 2, 2, 12, -34], true, [0, 1], none⟩,
    ⟨[0, 2, 2, 1, 1, 1, 13, -34], true, [0, 1], none⟩,
    ⟨[0, 2, 2, 1, 1, 2, 7, -27], true, [0, 1], none⟩,
    ⟨[0, 2, 2, 2, 0, 0, 14, -34], true, [0, 1], none⟩,
    ⟨[0, 2, 2, 2, 0, 2, 6, -26], true, [0, 1], none⟩,
    ⟨[0, 2, 2, 2, 0, 2, 10, -32], true, [0, 1], none⟩,
    ⟨[0, 2, 2, 2, 0, 2, 14, -38], true, [0, 1], none⟩,
    ⟨[0, 2, 2, 2, 1, 1, 5, -25], true, [0, 1], none⟩,
    ⟨[0, 2, 2, 2, 2, 0, 4, -24], true, [0, 1], none⟩,
    ⟨[0, 2, 2, 2, 2, 0, 8, -30], true, [0, 1], none⟩,
    ⟨[0, 2, 2, 2, 2, 0, 12, -36], true, [0, 1], none⟩,
    ⟨[0, 2, 2, 2, 2, 0, 16, -42], true, [0, 1], none⟩,
    ⟨[0, 2, 2, 2, 2, 2, 4, -28], true, [0, 1], none⟩,
    ⟨[0, 2, 2, 2, 2, 2, 8, -34], true, [0, 1], none⟩,
    ⟨[0, 2, 2, 2, 2, 2, 12, -40], true, [0, 1], none⟩,
    ⟨[0, 2, 2, 2, 2, 2, 16, -46], true, [0, 1], none⟩,
    ⟨[1, 0, 1, 1, 2, 2, 10, -30], true, [0, 1], none⟩,
    ⟨[1, 0, 1, 2, 1, 1, 13, -33], false, [0], some (true, -30, 1)⟩,
    ⟨[1, 0, 1, 2, 2, 1, 10, -31], true, [0, 1], none⟩,
    ⟨[1, 0, 1, 2, 2, 1, 14, -37], true, [0, 1], none⟩,
    ⟨[1, 0, 2, 1, 1, 2, 11, -31], true, [0, 1], none⟩,
    ⟨[1, 0, 2, 2, 1, 1, 9, -29], true, [0, 1], none⟩,
    ⟨[1, 0, 2, 2, 1, 1, 13, -35], true, [0, 1], none⟩,
    ⟨[1, 0, 2, 2, 2, 1, 6, -27], true, [0, 1], none⟩,
    ⟨[1, 0, 2, 2, 2, 1, 10, -33], false, [0], some (true, -34, 1)⟩,
    ⟨[1, 0, 2, 2, 2, 1, 14, -39], true, [0, 1], none⟩,
    ⟨[1, 1, 0, 1, 2, 2, 11, -31], true, [0, 1], none⟩,
    ⟨[1, 1, 0, 2, 2, 1, 11, -32], true, [0, 1], none⟩,
    ⟨[1, 1, 0, 2, 2, 2, 5, -25], true, [0, 1], none⟩,
    ⟨[1, 1, 1, 1, 1, 2, 12, -32], true, [0, 1], none⟩,
    ⟨[1, 1, 1, 1, 2, 1, 13, -34], true, [0, 1], none⟩,
    ⟨[1, 1, 1, 1, 2, 2, 7, -27], true, [0, 1], none⟩,
    ⟨[1, 1, 1, 1, 2, 2, 11, -33], false, [0], some (true, 24, 5)⟩,
    ⟨[1, 1, 1, 2, 1, 1, 10, -30], true, [0, 1], none⟩,
    ⟨[1, 1, 1, 2, 1, 1, 14, -36], true, [0, 1], none⟩,
    ⟨[1, 1, 1, 2, 2, 1, 7, -28], true, [0, 1], none⟩,
    ⟨[1, 1, 1, 2, 2, 1, 11, -34], true, [0, 1], none⟩,
    ⟨[1, 1, 1, 2, 2, 1, 15, -40], true, [0, 1], none⟩,
    ⟨[1, 1, 1, 2, 2, 2, 5, -27], true, [0, 1], none⟩,
    ⟨[1, 1, 1, 2, 2, 2, 15, -42], true, [0, 1], none⟩,
    ⟨[1, 1, 2, 1, 1, 1, 12, -32], true, [0, 1], none⟩,
    ⟨[1, 1, 2, 1, 1, 2, 8, -28], true, [0, 1], none⟩,
    ⟨[1, 1, 2, 1, 1, 2, 12, -34], true, [0, 1], none⟩,
    ⟨[1, 1, 2, 1, 2, 1, 9, -30], true, [0, 1], none⟩,
    ⟨[1, 1, 2, 1, 2, 1, 13, -36], true, [0, 1], none⟩,
    ⟨[1, 1, 2, 1, 2, 2, 3, -23], true, [0, 1], none⟩,
    ⟨[1, 1, 2, 1, 2, 2, 7, -29], true, [0, 1], none⟩,
    ⟨[1, 1, 2, 1, 2, 2, 13, -38], true, [0, 1], none⟩,
    ⟨[1, 1, 2, 2, 0, 1, 13, -34], true, [0, 1], none⟩,
    ⟨[1, 1, 2, 2, 1, 1, 6, -26], true, [0, 1], none⟩,
    ⟨[1, 1, 2, 2, 1, 1, 10, -32], true, [0, 1], none⟩,
    ⟨[1, 1, 2, 2, 1, 1, 14, -38], true, [0, 1], none⟩,
    ⟨[1, 1, 2, 2, 1, 2, 14, -40], true, [0, 1], none⟩,
    ⟨[1, 1, 2, 2, 2, 0, 5, -25], true, [0, 1], none⟩,
    ⟨[1, 1, 2, 2, 2, 1, 3, -24], true, [0, 1], none⟩,
    ⟨[1, 1, 2, 2, 2, 1, 7, -30], true, [0, 1], none⟩,
    ⟨[1, 1, 2, 2, 2, 1, 11, -36], true, [0, 1], none⟩,
    ⟨[1, 1, 2, 2, 2, 1, 15, -42], true, [0, 1], none⟩,
    ⟨[1, 1, 2, 2, 2, 2, 5, -29], true, [0, 1], none⟩,
    ⟨[1, 2, 0, 1, 2, 2, 8, -28], true, [0, 1], none⟩,
    ⟨[1, 2, 0, 1, 2, 2, 12, -34], true, [0, 1], none⟩,
    ⟨[1, 2, 0, 2, 1, 1, 11, -31], true, [0, 1], none⟩,
    ⟨[1, 2, 0, 2, 2, 1, 8, -29], true, [0, 1], none⟩,
    ⟨[1, 2, 0, 2, 2, 1, 12, -35], true, [0, 1], none⟩,
    ⟨[1, 2, 1, 1, 1, 2, 9, -29], true, [0, 1], none⟩,
    ⟨[1, 2, 1, 1, 1, 2, 13, -35], true, [0, 1], none⟩,
    ⟨[1, 2, 1, 1, 2, 0, 12, -32], true, [0, 1], none⟩,
    ⟨[1, 2, 1, 1, 2, 2, 4, -24], true, [0, 1], none⟩,
    ⟨[1, 2, 1, 1, 2, 2, 8, -30], true, [0, 1], none⟩,
    ⟨[1, 2, 1, 1, 2, 2, 12, -36], true, [0, 1], none⟩,
    ⟨[1, 2, 1, 2, 0, 1, 14, -35], true, [0, 1], none⟩,
    ⟨[1, 2, 1, 2, 1, 1, 7, -27], true, [0, 1], none⟩,
    ⟨[1, 2, 1, 2, 1, 1, 11, -33], false, [0], some (true, -32, 1)⟩,
    ⟨[1, 2, 1, 2, 1, 1, 15, -39], true, [0, 1], none⟩,
    ⟨[1, 2, 1, 2, 2, 0, 16, -41], true, [0, 1], none⟩,
    ⟨[1, 2, 1, 2, 2, 1, 4, -25], true, [0, 1], none⟩,
    ⟨[1, 2, 1, 2, 2, 1, 8, -31], true, [0, 1], none⟩,
    ⟨[1, 2, 1, 2, 2, 1, 12, -37], true, [0, 1], none⟩,
    ⟨[1, 2, 1, 2, 2, 1, 16, -43], true, [0, 1], none⟩,
    ⟨[1, 2, 1, 2, 2, 2, 12, -39], true, [0, 1], none⟩,
    ⟨[1, 2, 1, 2, 2, 2, 16, -45], true, [0, 1], none⟩,
    ⟨[1, 2, 2, 0, 2, 1, 12, -33], false, [0], some (true, -32, 1)⟩,
    ⟨[1, 2, 2, 1, 1, 0, 13, -33], false, [0], some (true, -32, 1)⟩,
    ⟨[1, 2, 2, 1, 1, 2, 5, -25], true, [0, 1], none⟩,
    ⟨[1, 2, 2, 1, 1, 2, 9, -31], true, [0, 1], none⟩,
    ⟨[1, 2, 2, 1, 1, 2, 13, -37], true, [0, 1], none⟩,
    ⟨[1, 2, 2, 2, 0, 1, 10, -31], true, [0, 1], none⟩,
    ⟨[1, 2, 2, 2, 0, 1, 14, -37], true, [0, 1], none⟩,
    ⟨[1, 2, 2, 2, 1, 1, 3, -23], true, [0, 1], none⟩,
    ⟨[1, 2, 2, 2, 1, 1, 7, -29], true, [0, 1], none⟩,
    ⟨[1, 2, 2, 2, 1, 1, 11, -35], true, [0, 1], none⟩,
    ⟨[1, 2, 2, 2, 1, 1, 15, -41], true, [0, 1], none⟩,
    ⟨[1, 2, 2, 2, 1, 2, 5, -28], true, [0, 1], none⟩,
    ⟨[1, 2, 2, 2, 2, 0, 16, -43], true, [0, 1], none⟩,
    ⟨[1, 2, 2, 2, 2, 1, 4, -27], true, [0, 1], none⟩,
    ⟨[1, 2, 2, 2, 2, 1, 8, -33], false, [0], some (true, -36, 1)⟩,
    ⟨[1, 2, 2, 2, 2, 1, 12, -39], true, [0, 1], none⟩,
    ⟨[1, 2, 2, 2, 2, 1, 16, -45], true, [0, 1], none⟩,
    ⟨[1, 2, 2, 2, 2, 2, 12, -41], true, [0, 1], none⟩,
    ⟨[1, 2, 2, 2, 2, 2, 16, -47], true, [0, 1], none⟩,
    ⟨[2, 0, 0, 2, 2, 0, 14, -34], true, [0, 1], none⟩,
    ⟨[2, 0, 0, 2, 2, 2, 6, -26], true, [0, 1], none⟩,
    ⟨[2, 0, 0, 2, 2, 2, 10, -32], true, [0, 1], none⟩,
    ⟨[2, 0, 0, 2, 2, 2, 14, -38], true, [0, 1], none⟩,
    ⟨[2, 0, 1, 1, 1, 2, 13, -33], false, [0], some (true, 27, 3)⟩,
    ⟨[2, 0, 1, 1, 2, 1, 14, -35], true, [0, 1], none⟩,
    ⟨[2, 0, 2, 0, 2, 2, 10, -30], true, [0, 1], none⟩,
    ⟨[2, 0, 2, 0, 2, 2, 14, -36], true, [0, 1], none⟩,
    ⟨[2, 0, 2, 1, 1, 1, 15, -36], true, [0, 1], none⟩,
    ⟨[2, 0, 2, 2, 0, 0, 16, -36], true, [0, 1], none⟩,
    ⟨[2, 0, 2, 2, 0, 2, 8, -28], true, [0, 1], none⟩,
    ⟨[2, 0, 2, 2, 0, 2, 12, -34], true, [0, 1], none⟩,
    ⟨[2, 0, 2, 2, 0, 2, 16, -40], true, [0, 1], none⟩,
    ⟨[2, 0, 2, 2, 2, 0, 6, -26], true, [0, 1], none⟩,
    ⟨[2, 0, 2, 2, 2, 0, 10, -32], true, [0, 1], none⟩,
    ⟨[2, 0, 2, 2, 2, 0, 14, -38], true, [0, 1], none⟩,
    ⟨[2, 0, 2, 2, 2, 0, 18, -44], false, [0], some (true, 34, 5)⟩,
    ⟨[2, 0, 2, 2, 2, 2, 6, -30], true, [0, 1], none⟩,
    ⟨[2, 0, 2, 2, 2, 2, 10, -36], true, [0, 1], none⟩,
    ⟨[2, 0, 2, 2, 2, 2, 14, -42], true, [0, 1], none⟩,
    ⟨[2, 0, 2, 2, 2, 2, 18, -48], true, [0, 1], none⟩,
    ⟨[2, 1, 0, 2, 1, 2, 14, -37], true, [0, 1], none⟩,
    ⟨[2, 1, 1, 1, 1, 1, 14, -34], true, [0, 1], none⟩,
    ⟨[2, 1, 1, 1, 1, 2, 10, -30], true, [0, 1], none⟩,
    ⟨[2, 1, 1, 1, 1, 2, 14, -36], true, [0, 1], none⟩,
    ⟨[2, 1, 1, 1, 2, 1, 11, -32], true, [0, 1], none⟩,
    ⟨[2, 1, 1, 1, 2, 1, 15, -38], true, [0, 1], none⟩,
    ⟨[2, 1, 1, 1, 2, 2, 5, -25], true, [0, 1], none⟩,
    ⟨[2, 1, 1, 1, 2, 2, 9, -31], true, [0, 1], none⟩,
    ⟨[2, 1, 1, 1, 2, 2, 15, -40], true, [0, 1], none⟩,
    ⟨[2, 1, 1, 2, 0, 2, 9, -29], true, [0, 1], none⟩,
    ⟨[2, 1, 1, 2, 1, 2, 10, -33], false, [0], some (true, -16, 1)⟩,
    ⟨[2, 1, 1, 2, 2, 1, 5, -26], true, [0, 1], none⟩,
    ⟨[2, 1, 1, 2, 2, 2, 3, -25], true, [0, 1], none⟩,
    ⟨[2, 1, 1, 2, 2, 2, 7, -31], true, [0, 1], none⟩,
    ⟨[2, 1, 1, 2, 2, 2, 11, -37], true, [0, 1], none⟩,
    ⟨[2, 1, 2, 1, 0, 1, 15, -35], true, [0, 1], none⟩,
    ⟨[2, 1, 2, 1, 1, 0, 16, -37], true, [0, 1], none⟩,
    ⟨[2, 1, 2, 1, 1, 1, 12, -33], false, [0], some (true, 26, 2)⟩,
    ⟨[2, 1, 2, 1, 1, 1, 16, -39], true, [0, 1], none⟩,
    ⟨[2, 1, 2, 1, 1, 2, 6, -26], true, [0, 1], none⟩,
    ⟨[2, 1, 2, 1, 1, 2, 12, -35], true, [0, 1], none⟩,
    ⟨[2, 1, 2, 1, 1, 2, 16, -41], true, [0, 1], none⟩,
    ⟨[2, 1, 2, 1, 2, 1, 7, -28], true, [0, 1], none⟩,
    ⟨[2, 1, 2, 1, 2, 1, 13, -37], true, [0, 1], none⟩,
    ⟨[2, 1, 2, 1, 2, 1, 17, -43], true, [0, 1], none⟩,
    ⟨[2, 1, 2, 2, 0, 1, 17, -41], true, [0, 1], none⟩,
    ⟨[2, 1, 2, 2, 1, 0, 10, -31], true, [0, 1], none⟩,
    ⟨[2, 1, 2, 2, 1, 0, 14, -37], true, [0, 1], none⟩,
    ⟨[2, 1, 2, 2, 1, 0, 18, -43], true, [0, 1], none⟩,
    ⟨[2, 1, 2, 2, 1, 1, 4, -24], true, [0, 1], none⟩,
    ⟨[2, 1, 2, 2, 1, 1, 14, -39], true, [0, 1], none⟩,
    ⟨[2, 1, 2, 2, 1, 1, 18, -45], true, [0, 1], none⟩,
    ⟨[2, 1, 2, 2, 1, 2, 6, -29], true, [0, 1], none⟩,
    ⟨[2, 1, 2, 2, 1, 2, 10, -35], true, [0, 1], none⟩,
    ⟨[2, 1, 2, 2, 1, 2, 14, -41], true, [0, 1], none⟩,
    ⟨[2, 1, 2, 2, 1, 2, 18, -47], true, [0, 1], none⟩,
    ⟨[2, 1, 2, 2, 2, 1, 11, -37], true, [0, 1], none⟩,
    ⟨[2, 1, 2, 2, 2, 1, 15, -43], true, [0, 1], none⟩,
    ⟨[2, 1, 2, 2, 2, 1, 19, -49], true, [0, 1], none⟩,
    ⟨[2, 2, 0, 0, 2, 2, 12, -32], true, [0, 1], none⟩,
    ⟨[2, 2, 0, 2, 0, 2, 10, -30], true, [0, 1], none⟩,
    ⟨[2, 2, 0, 2, 0, 2, 14, -36], true, [0, 1], none⟩,
    ⟨[2, 2, 0, 2, 2, 0, 8, -28], true, [0, 1], none⟩,
    ⟨[2, 2, 0, 2, 2, 0, 12, -34], true, [0, 1], none⟩,
    ⟨[2, 2, 0, 2, 2, 0, 16, -40], true, [0, 1], none⟩,
    ⟨[2, 2, 0, 2, 2, 2, 4, -26], true, [0, 1], none⟩,
    ⟨[2, 2, 0, 2, 2, 2, 8, -32], true, [0, 1], none⟩,
    ⟨[2, 2, 0, 2, 2, 2, 12, -38], true, [0, 1], none⟩,
    ⟨[2, 2, 0, 2, 2, 2, 16, -44], false, [0], some (true, 40, 2)⟩,
    ⟨[2, 2, 1, 0, 1, 2, 13, -33], false, [0], some (true, -19, 4)⟩,
    ⟨[2, 2, 1, 1, 1, 0, 15, -35], true, [0, 1], none⟩,
    ⟨[2, 2, 1, 1, 1, 1, 11, -31], true, [0, 1], none⟩,
    ⟨[2, 2, 1, 1, 1, 1, 15, -37], true, [0, 1], none⟩,
    ⟨[2, 2, 1, 1, 1, 2, 7, -27], true, [0, 1], none⟩,
    ⟨[2, 2, 1, 1, 1, 2, 11, -33], true, [0, 0], some (true, 3, 7)⟩,
    ⟨[2, 2, 1, 1, 1, 2, 15, -39], true, [0, 1], none⟩,
    ⟨[2, 2, 1, 1, 2, 0, 16, -39], true, [0, 1], none⟩,
    ⟨[2, 2, 1, 1, 2, 1, 8, -29], true, [0, 1], none⟩,
    ⟨[2, 2, 1, 1, 2, 1, 12, -35], true, [0, 1], none⟩,
    ⟨[2, 2, 1, 1, 2, 1, 16, -41], true, [0, 1], none⟩,
    ⟨[2, 2, 1, 1, 2, 2, 12, -37], true, [0, 1], none⟩,
    ⟨[2, 2, 1, 1, 2, 2, 16, -43], true, [0, 1], none⟩,
    ⟨[2, 2, 1, 2, 2, 1, 12, -38], true, [0, 1], none⟩,
    ⟨[2, 2, 2, 0, 0, 2, 14, -34], true, [0, 1], none⟩,
    ⟨[2, 2, 2, 0, 2, 0, 12, -32], true, [0, 1], none⟩,
    ⟨[2, 2, 2, 0, 2, 0, 16, -38], true, [0, 1], none⟩,
    ⟨[2, 2, 2, 0, 2, 2, 4, -24], true, [0, 1], none⟩,
    ⟨[2, 2, 2, 0, 2, 2, 8, -30], true, [0, 1], none⟩,
    ⟨[2, 2, 2, 0, 2, 2, 12, -36], true, [0, 1], none⟩,
    ⟨[2, 2, 2, 0, 2, 2, 16, -42], true, [0, 1], none⟩,
    ⟨[2, 2, 2, 1, 0, 1, 12, -32], true, [0, 1], none⟩,
    ⟨[2, 2, 2, 1, 0, 1, 16, -38], true, [0, 1], none⟩,
    ⟨[2, 2, 2, 1, 1, 1, 9, -30], true, [0, 1], none⟩,
    ⟨[2, 2, 2, 1, 1, 1, 13, -36], true, [0, 1], none⟩,
    ⟨[2, 2, 2, 1, 1, 1, 17, -42], true, [0, 1], none⟩,
    ⟨[2, 2, 2, 1, 1, 2, 3, -23], true, [0, 1], none⟩,
    ⟨[2, 2, 2, 1, 1, 2, 7, -29], true, [0, 1], none⟩,
    ⟨[2, 2, 2, 2, 0, 0, 10, -30], true, [0, 1], none⟩,
    ⟨[2, 2, 2, 2, 0, 0, 14, -36], true, [0, 1], none⟩,
    ⟨[2, 2, 2, 2, 0, 0, 18, -42], true, [0, 1], none⟩,
    ⟨[2, 2, 2, 2, 0, 2, 6, -28], true, [0, 1], none⟩,
    ⟨[2, 2, 2, 2, 0, 2, 10, -34], true, [0, 1], none⟩,
    ⟨[2, 2, 2, 2, 0, 2, 14, -40], true, [0, 1], none⟩,
    ⟨[2, 2, 2, 2, 0, 2, 18, -46], true, [0, 1], none⟩,
    ⟨[2, 2, 2, 2, 1, 1, 5, -27], true, [0, 1], none⟩,
    ⟨[2, 2, 2, 2, 2, 0, 4, -26], true, [0, 1], none⟩,
    ⟨[2, 2, 2, 2, 2, 0, 8, -32], true, [0, 1], none⟩,
    ⟨[2, 2, 2, 2, 2, 0, 12, -38], true, [0, 1], none⟩,
    ⟨[2, 2, 2, 2, 2, 0, 16, -44], false, [0], some (true, 36, 5)⟩,
    ⟨[2, 2, 2, 2, 2, 0, 20, -50], true, [0, 1], none⟩,
    ⟨[2, 2, 2, 2, 2, 2, 4, -30], true, [0, 1], none⟩,
    ⟨[2, 2, 2, 2, 2, 2, 8, -36], true, [0, 1], none⟩,
    ⟨[2, 2, 2, 2, 2, 2, 12, -42], true, [0, 1], none⟩,
    ⟨[2, 2, 2, 2, 2, 2, 16, -48], true, [0, 1], none⟩,
    ⟨[2, 2, 2, 2, 2, 2, 20, -54], true, [0, 1], none⟩]⟩,
  ⟨[false, false, false, false, false, false, true, true], 6, 7, 2, 1, [36, 54, 72, 108, 90, 72, 54, 27], [56, 84, 112, 168, 140, 112, 84, 56],
    [],
    []⟩]

/-- The third list: three simple roots are not small. -/
def tab3 : List (List Bool × List ℕ) := [
  ([true, true, true, false, false, false, false, false], [1, 1, 2]),
  ([true, true, false, false, false, false, false, true], [1, 1, 0]),
  ([true, false, true, false, false, false, false, true], [1, 2, 1]),
  ([true, false, false, false, false, false, true, true], [1, 0, 0]),
  ([true, false, false, false, false, false, true, true], [1, 1, 0]),
  ([true, false, false, false, false, false, true, true], [1, 1, 1]),
  ([true, false, false, false, false, false, true, true], [1, 2, 1]),
  ([false, true, false, false, false, false, true, true], [1, 0, 0]),
  ([false, false, false, false, false, true, true, true], [1, 0, 0]),
  ([false, false, false, false, false, true, true, true], [1, 1, 0]),
  ([false, false, false, false, false, true, true, true], [1, 1, 1]),
  ([false, false, false, false, false, true, true, true], [3, 2, 1])]

/-- The cases with three simple roots which are not small. -/
def list3 : List (List Bool × List ℕ × List ℕ × ℕ) := [
  ([true, true, true, false, false, false, false, false], [1, 1, 2], [2, 2, 2, 2, 2], 6),
  ([true, true, false, false, false, false, false, true], [1, 1, 0], [2, 2, 2, 2, 2], 4),
  ([true, false, true, false, false, false, false, true], [1, 2, 1], [2, 2, 2, 2, 2], 12),
  ([true, false, false, false, false, false, true, true], [1, 0, 0], [2, 2, 2, 2, 0], 0),
  ([true, false, false, false, false, false, true, true], [1, 0, 0], [2, 2, 2, 2, 2], 0),
  ([true, false, false, false, false, false, true, true], [1, 0, 0], [2, 2, 2, 2, 2], 2),
  ([true, false, false, false, false, false, true, true], [1, 1, 0], [2, 2, 2, 2, 0], 6),
  ([true, false, false, false, false, false, true, true], [1, 1, 0], [2, 2, 2, 2, 2], 8),
  ([true, false, false, false, false, false, true, true], [1, 1, 0], [2, 2, 2, 2, 2], 10),
  ([true, false, false, false, false, false, true, true], [1, 1, 1], [2, 2, 2, 2, 0], 6),
  ([true, false, false, false, false, false, true, true], [1, 1, 1], [2, 2, 2, 2, 2], 8),
  ([true, false, false, false, false, false, true, true], [1, 1, 1], [2, 2, 2, 2, 2], 10),
  ([true, false, false, false, false, false, true, true], [1, 2, 1], [2, 2, 2, 2, 0], 12),
  ([true, false, false, false, false, false, true, true], [1, 2, 1], [2, 2, 2, 2, 2], 16),
  ([true, false, false, false, false, false, true, true], [1, 2, 1], [2, 2, 2, 2, 2], 18),
  ([false, true, false, false, false, false, true, true], [1, 0, 0], [2, 2, 2, 2, 2], 0),
  ([false, false, false, false, false, true, true, true], [1, 0, 0], [0, 2, 2, 2, 2], 0),
  ([false, false, false, false, false, true, true, true], [1, 0, 0], [2, 2, 2, 2, 2], 0),
  ([false, false, false, false, false, true, true, true], [1, 0, 0], [2, 2, 2, 2, 2], 2),
  ([false, false, false, false, false, true, true, true], [1, 1, 0], [0, 2, 2, 2, 2], 0),
  ([false, false, false, false, false, true, true, true], [1, 1, 0], [2, 2, 2, 2, 2], 0),
  ([false, false, false, false, false, true, true, true], [1, 1, 0], [2, 2, 2, 2, 2], 2),
  ([false, false, false, false, false, true, true, true], [1, 1, 1], [0, 2, 2, 2, 2], 0),
  ([false, false, false, false, false, true, true, true], [1, 1, 1], [2, 2, 2, 2, 2], 0),
  ([false, false, false, false, false, true, true, true], [1, 1, 1], [2, 2, 2, 2, 2], 2),
  ([false, false, false, false, false, true, true, true], [3, 2, 1], [0, 2, 2, 2, 2], 18),
  ([false, false, false, false, false, true, true, true], [3, 2, 1], [2, 2, 2, 2, 2], 20),
  ([false, false, false, false, false, true, true, true], [3, 2, 1], [2, 2, 2, 2, 2], 22)]

/-- The points which are not excluded by the trace and by strings on levels. -/
def fin8 : List (ℕ × List ℤ) := [(0, [-26, 2, 2, 2, 2, 2, 2, 12]), (0, [-22, 2, 2, 0, 2, 2, 2, 14]), (0, [-20, 0, 2, 2, 0, 2, 0, 17]), (0, [-20, 1, 1, 1, 1, 2, 2, 15]), (0, [-20, 2, 2, 0, 2, 0, 2, 16]), (6, [1, 2, 1, 1, 1, 1, -20, 22]), (7, [1, 2, 1, 1, 1, 1, 13, -33]), (7, [2, 1, 2, 1, 1, 2, 2, -20])]

/-- The values are in one of the lists. -/
def okP (c : ℕ) (L : List Cert) (X : List ℤ) : Bool := L.any (fun C => C.X == X) || fin8.any fun y => y.1 == c && y.2 == X

/-- The values outside `S` as integers. -/
def castL (ts : List ℕ) : List ℤ := ts.map fun n : ℕ => (n : ℤ)

/-- The test for one simple root. -/
def leaf1 (E : Ent1) (ts vs : List ℕ) : Bool :=
  (progB vs).all fun b => !(vs.sum == vs.length * (20 + b)) || okP E.c E.L (fill E.S [-(((20 + b) / E.k : ℕ) : ℤ)] (castL ts))

/-- The test for one simple root outside the Levi subgroup, and one with a large value. -/
def side (S : List Bool) (sw : Bool) (c kc kg : ℕ) (s : List ℤ) (L : List Cert) (ts : List ℕ) (b : ℕ) : Bool :=
  kc == 0 || (List.range 20).all fun t =>
    let N := 20 + b + kg * (t + 3)
    !(N % kc == 0) ||
      let xc := -((N / kc : ℕ) : ℤ)
      let xg := ((t + 3 : ℕ) : ℤ)
      let X := fill S (if sw then [xg, xc] else [xc, xg]) (castL ts)
      !(dotL s X == 0) || okP c L X

/-- The test for two simple roots. -/
def leaf2 (E : Ent2) (ts vs : List ℕ) : Bool :=
  (progB vs).all fun b => !(vs.sum == vs.length * (20 + b)) && (side E.S false E.c₀ E.k₀ E.k₁ E.s₀ E.L₀ ts b && side E.S true E.c₁ E.k₁ E.k₀ E.s₁ E.L₁ ts b)

/-- The test for three simple roots. -/
def leaf3 (S : List Bool) (k : List ℕ) (ts vs : List ℕ) : Bool := (progB vs).all fun b => list3.any fun y => y.1 == S && (y.2.1 == k && (y.2.2.1 == ts && y.2.2.2 == b))

theorem check3 : tab3.all (fun E => full E.1 E.2 (leaf3 E.1 E.2)) = true := by
  rw [← List.take_append_drop 6 tab3, List.all_append, Bool.and_eq_true]
  constructor <;> as_aux_lemma => decide +kernel

/-! ### The certificates -/

/-- The set of a certificate. -/
def mk (c : ℕ) (C : Cert) : List Bool := (List.range 8).map fun i => i == c || (C.big && decide (2 < C.X.getD i 0))

/-- A string which is too short. -/
def bad (z : Bool) (ws : List ℤ) (m : ℤ) (n : ℕ) : Bool :=
  !decide ((11 : ℤ) ∣ m) && (!(z && m == 2) && (decide (ws.count (m - 2) < ws.count m) && (decide (n + m % 11 ≤ 11) && (!ws.contains (m + 2 * n) && !(z && m + 2 * n == 0)))))

/-- The values of a fibre. -/
def fibV (M : List Bool) (k : List ℤ) (X : List ℤ) : List ℤ := (Z8.filter fun l => key M l == k).map fun l => dotL l X

/-- A certificate is correct. -/
def okC (c : ℕ) (C : Cert) : Bool :=
  let M := mk c C
  let vs := fibV M C.k C.X
  match C.kind with
  | none => !decide ((11 : ℤ) ∣ vs.sum)
  | some (sg, m, n) => bad (C.k == key M (zer 8)) (if sg then vs else vs.map fun v => -v) m n

theorem cert_check1 : tab1.all (fun E => E.L.all (okC E.c)) = true := by decide +kernel

/-! ### The list of pairs -/

/-- Comparison of lists. -/
def leL : List ℕ → List ℕ → Bool
  | x :: l, y :: m => decide (x ≤ y) && leL l m
  | _, _ => true

/-- The masks of the subsets of the set of equal entries. -/
def subs : List ℕ → List ℕ → List (List Bool)
  | x :: l, y :: m => if x = y then (subs l m).flatMap fun S => [true :: S, false :: S] else (subs l m).map fun S => false :: S
  | _, _ => [[]]

/-- One simple root with a small difference of heights. -/
def tab0 : List (List Bool × List ℕ) := [([true, false, false, false, false, false, false, false], [2]),
  ([false, true, false, false, false, false, false, false], [1]),
  ([false, true, false, false, false, false, false, false], [2]),
  ([false, false, true, false, false, false, false, false], [1]),
  ([false, false, true, false, false, false, false, false], [2]),
  ([false, false, false, false, true, false, false, false], [1]),
  ([false, false, false, false, false, true, false, false], [1]),
  ([false, false, false, false, false, true, false, false], [2]),
  ([false, false, false, false, false, true, false, false], [3]),
  ([false, false, false, false, false, false, true, false], [1]),
  ([false, false, false, false, false, false, true, false], [2])]

/-- All pairs. -/
def tabs : List (List Bool × List ℕ) := tab0 ++ (tab1.map (fun E => (E.S, [E.k])) ++ (tab2.map (fun E => (E.S, [E.k₀, E.k₁])) ++ tab3))

-- Use separate proof terms for disjoint blocks of roots and level data.
private theorem forall_mem_blocks {α : Type} {L : List α} {P : α → Prop} (n : ℕ)
    (h : ∀ x ∈ L.take n, P x) (h' : ∀ x ∈ L.drop n, P x) : ∀ x ∈ L, P x := by
  rw [← List.take_append_drop n L, List.forall_mem_append]
  exact ⟨h, h'⟩

theorem cand_check : ∀ l ∈ posE8, ∀ m ∈ posE8, leL l m = true → l.sum + 9 ≤ m.sum → ∀ S ∈ subs l m, (key S l).sum ≠ 0 → (S, key S l) ∈ tabs := by
  refine forall_mem_blocks 60 ?_ ?_ <;> refine forall_mem_blocks 30 ?_ ?_ <;>
    as_aux_lemma => decide +kernel

/-- One simple root, and a large difference of heights. -/
theorem tab0_check : ∀ E ∈ tab0, ∀ l ∈ posE8, key E.1 l = E.2 → ∀ m ∈ posE8, key E.1 m = E.2 → leL l m = true → m.sum < l.sum + 20 := by
  -- Check each choice of a simple root and coefficient separately.
  simp only [tab0, List.forall_mem_cons]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

theorem level_check : ∀ E ∈ tab2, (E.k₀ ≠ 0 → ∀ s : Fin 8, E.s₀.getD s 0 = ((Z8.filter fun l : List ℤ => l.getD E.c₀ 0 = (E.k₀ : ℤ)).map (·.getD s 0)).sum) ∧
    (E.k₁ ≠ 0 → ∀ s : Fin 8, E.s₁.getD s 0 = ((Z8.filter fun l : List ℤ => l.getD E.c₁ 0 = (E.k₁ : ℤ)).map (·.getD s 0)).sum) := by
  refine forall_mem_blocks 18 ?_ ?_ <;> refine forall_mem_blocks 9 ?_ ?_ <;>
    as_aux_lemma => decide +kernel

end Eleven
end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
