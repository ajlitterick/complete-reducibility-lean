/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.E8Eleven.Check

/-!
# The finite computation for `E₈` in characteristic `11`: three simple roots

* `kill3`, `open3`: the cases with three simple roots which are not small; the first ones are excluded by the values of one fibre (`kill3_check`).
* `open3_check`: in the other cases the sum zero of a level, the value of the fibre, and the last step of the chain give the possible values. They are in `cert3` (with certificates) or in `twice4`.
* `comp4_check`, `twice4_check`: eight points which are not excluded by the trace and by strings on levels.
-/

set_option Elab.async false

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1
namespace Eleven

/-- The cases with three simple roots which are excluded by the values of one fibre, with the reason. -/
def kill3 : List ((List Bool × List ℕ × List ℕ × ℕ) × Option (Bool × ℤ × ℕ)) := [
  (([true, false, false, false, false, false, true, true], [1, 0, 0], [2, 2, 2, 2, 0], 0), some (true, -8, 4)),
  (([true, false, false, false, false, false, true, true], [1, 0, 0], [2, 2, 2, 2, 2], 0), none),
  (([true, false, false, false, false, false, true, true], [1, 0, 0], [2, 2, 2, 2, 2], 2), none),
  (([true, false, false, false, false, false, true, true], [1, 1, 0], [2, 2, 2, 2, 0], 6), some (true, -8, 4)),
  (([true, false, false, false, false, false, true, true], [1, 1, 0], [2, 2, 2, 2, 2], 8), none),
  (([true, false, false, false, false, false, true, true], [1, 1, 0], [2, 2, 2, 2, 2], 10), none),
  (([true, false, false, false, false, false, true, true], [1, 1, 1], [2, 2, 2, 2, 0], 6), some (true, -8, 4)),
  (([true, false, false, false, false, false, true, true], [1, 1, 1], [2, 2, 2, 2, 2], 8), none),
  (([true, false, false, false, false, false, true, true], [1, 1, 1], [2, 2, 2, 2, 2], 10), none),
  (([true, false, false, false, false, false, true, true], [1, 2, 1], [2, 2, 2, 2, 0], 12), some (true, -8, 4)),
  (([true, false, false, false, false, false, true, true], [1, 2, 1], [2, 2, 2, 2, 2], 16), none),
  (([true, false, false, false, false, false, true, true], [1, 2, 1], [2, 2, 2, 2, 2], 18), none),
  (([false, false, false, false, false, true, true, true], [1, 0, 0], [0, 2, 2, 2, 2], 0), some (true, -8, 4)),
  (([false, false, false, false, false, true, true, true], [1, 0, 0], [2, 2, 2, 2, 2], 0), none),
  (([false, false, false, false, false, true, true, true], [1, 0, 0], [2, 2, 2, 2, 2], 2), none),
  (([false, false, false, false, false, true, true, true], [1, 1, 0], [0, 2, 2, 2, 2], 0), some (true, -8, 4)),
  (([false, false, false, false, false, true, true, true], [1, 1, 0], [2, 2, 2, 2, 2], 0), none),
  (([false, false, false, false, false, true, true, true], [1, 1, 0], [2, 2, 2, 2, 2], 2), none),
  (([false, false, false, false, false, true, true, true], [1, 1, 1], [0, 2, 2, 2, 2], 0), some (true, -8, 4)),
  (([false, false, false, false, false, true, true, true], [1, 1, 1], [2, 2, 2, 2, 2], 0), none),
  (([false, false, false, false, false, true, true, true], [1, 1, 1], [2, 2, 2, 2, 2], 2), none),
  (([false, false, false, false, false, true, true, true], [3, 2, 1], [0, 2, 2, 2, 2], 18), some (true, -8, 4)),
  (([false, false, false, false, false, true, true, true], [3, 2, 1], [2, 2, 2, 2, 2], 20), none),
  (([false, false, false, false, false, true, true, true], [3, 2, 1], [2, 2, 2, 2, 2], 22), none)]

/-- The other cases with three simple roots. -/
def open3 : List (List Bool × List ℕ × List ℕ × ℕ) := [
  ([true, true, true, false, false, false, false, false], [1, 1, 2], [2, 2, 2, 2, 2], 6),
  ([true, true, false, false, false, false, false, true], [1, 1, 0], [2, 2, 2, 2, 2], 4),
  ([true, false, true, false, false, false, false, true], [1, 2, 1], [2, 2, 2, 2, 2], 12),
  ([false, true, false, false, false, false, true, true], [1, 0, 0], [2, 2, 2, 2, 2], 0)]

/-- The possible values for the other cases, with certificates. -/
def cert3 : List (ℕ × Cert) := [
  (0, ⟨[-79, 47, 3, 2, 2, 2, 2, 2], true, [0, 0, 1], none⟩),
  (0, ⟨[-82, 48, 4, 2, 2, 2, 2, 2], true, [0, 0, 1], none⟩),
  (0, ⟨[-85, 49, 5, 2, 2, 2, 2, 2], true, [0, 0, 1], none⟩),
  (0, ⟨[-91, 51, 7, 2, 2, 2, 2, 2], true, [0, 0, 1], none⟩),
  (0, ⟨[-94, 52, 8, 2, 2, 2, 2, 2], true, [0, 0, 1], none⟩),
  (0, ⟨[-97, 53, 9, 2, 2, 2, 2, 2], true, [0, 0, 1], none⟩),
  (0, ⟨[-100, 54, 10, 2, 2, 2, 2, 2], true, [0, 0, 1], none⟩),
  (0, ⟨[-103, 55, 11, 2, 2, 2, 2, 2], true, [0, 0, 1], none⟩),
  (0, ⟨[-106, 56, 12, 2, 2, 2, 2, 2], true, [0, 0, 1], none⟩),
  (0, ⟨[-109, 57, 13, 2, 2, 2, 2, 2], true, [0, 0, 1], none⟩),
  (0, ⟨[-112, 58, 14, 2, 2, 2, 2, 2], true, [0, 0, 1], none⟩),
  (0, ⟨[-115, 59, 15, 2, 2, 2, 2, 2], true, [0, 0, 1], none⟩),
  (0, ⟨[-118, 60, 16, 2, 2, 2, 2, 2], true, [0, 0, 1], none⟩),
  (0, ⟨[-124, 62, 18, 2, 2, 2, 2, 2], true, [0, 0, 1], none⟩),
  (0, ⟨[-127, 63, 19, 2, 2, 2, 2, 2], true, [0, 0, 1], none⟩),
  (0, ⟨[-130, 64, 20, 2, 2, 2, 2, 2], true, [0, 0, 1], none⟩),
  (0, ⟨[-133, 65, 21, 2, 2, 2, 2, 2], true, [0, 0, 1], none⟩),
  (0, ⟨[-136, 66, 22, 2, 2, 2, 2, 2], true, [0, 0, 1], none⟩),
  (0, ⟨[-28, 4, 2, 2, 2, 2, 2, 11], true, [0, 0, 1], none⟩),
  (0, ⟨[-30, 6, 2, 2, 2, 2, 2, 10], true, [0, 0, 1], none⟩),
  (0, ⟨[-32, 8, 2, 2, 2, 2, 2, 9], true, [0, 0, 1], none⟩),
  (0, ⟨[-34, 10, 2, 2, 2, 2, 2, 8], true, [0, 0, 1], none⟩),
  (0, ⟨[-36, 12, 2, 2, 2, 2, 2, 7], true, [0, 0, 1], none⟩),
  (0, ⟨[-40, 16, 2, 2, 2, 2, 2, 5], true, [0, 0, 1], none⟩),
  (0, ⟨[-42, 18, 2, 2, 2, 2, 2, 4], true, [0, 0, 1], none⟩),
  (0, ⟨[-44, 20, 2, 2, 2, 2, 2, 3], true, [0, 0, 1], none⟩)]

/-- Four points with a set of roots which is closed under steps, and has a trace which is not zero. -/
def comp4 : List (ℕ × List ℤ × List (List ℤ)) := [
  (0, [-20, 1, 1, 1, 1, 2, 2, 15],
    [[0, 0, 0, -1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 1, 1, 1, 0],
    [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 1, 1, 0, 0, 0], [0, 0, 1, 1, 1, 1, 0, 0], [0, 0, 1, 1, 1, 1, 1, 0],
    [0, 1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 1, 1, 0, 0, 0], [0, 1, 0, 1, 1, 1, 0, 0], [0, 1, 0, 1, 1, 1, 1, 0],
    [0, 1, 1, 1, 0, 0, 0, 0], [0, 1, 1, 2, 1, 0, 0, 0], [0, 1, 1, 2, 1, 1, 0, 0], [0, 1, 1, 2, 1, 1, 1, 0]]),
  (6, [1, 2, 1, 1, 1, 1, -20, 22],
    [[-1, -2, -2, -3, -2, -1, 0, 0], [-1, -1, -2, -3, -2, -1, 0, 0], [-1, -1, -2, -2, -1, -1, 0, 0], [-1, -1, -1, -2, -2, -1, 0, 0],
    [-1, -1, -1, -2, -1, 0, 0, 0], [-1, -1, -1, -1, -1, -1, 0, 0], [-1, -1, -1, -1, 0, 0, 0, 0], [-1, 0, -1, -1, -1, -1, 0, 0],
    [-1, 0, -1, -1, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0, 0, 0], [0, -1, -1, -2, -1, -1, 0, 0], [0, -1, 0, -1, -1, -1, 0, 0],
    [0, -1, 0, -1, 0, 0, 0, 0], [0, 0, 0, -1, -1, -1, 0, 0], [0, 0, 0, -1, 0, 0, 0, 0], [0, 0, 0, 0, 0, -1, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 1, 1, 0, 0, 0], [0, 1, 1, 1, 1, 0, 0, 0]]),
  (7, [1, 2, 1, 1, 1, 1, 13, -33],
    [[-1, -2, -2, -3, -2, -1, 0, 0], [-1, -1, -2, -3, -2, -1, 0, 0], [-1, -1, -2, -2, -1, -1, 0, 0], [-1, -1, -1, -2, -2, -1, 0, 0],
    [-1, -1, -1, -2, -1, 0, 0, 0], [-1, -1, -1, -1, -1, -1, 0, 0], [-1, -1, -1, -1, 0, 0, 0, 0], [-1, 0, -1, -1, -1, -1, 0, 0],
    [-1, 0, -1, -1, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0, 0, 0], [0, -1, -1, -2, -1, -1, 0, 0], [0, -1, 0, -1, -1, -1, 0, 0],
    [0, -1, 0, -1, 0, 0, 0, 0], [0, 0, 0, -1, -1, -1, 0, 0], [0, 0, 0, -1, 0, 0, 0, 0], [0, 0, 0, 0, 0, -1, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 1, 1, 0, 0, 0], [0, 1, 1, 1, 1, 0, 0, 0]]),
  (7, [2, 1, 2, 1, 1, 2, 2, -20],
    [[-2, -2, -3, -4, -3, -2, -1, 0], [-1, -2, -3, -4, -3, -2, -1, 0], [-1, -2, -2, -4, -3, -2, -1, 0], [-1, -2, -2, -3, -2, -2, -1, 0],
    [-1, -2, -2, -3, -2, -1, -1, 0], [-1, -2, -2, -3, -2, -1, 0, 0], [-1, -1, -2, -3, -3, -2, -1, 0], [-1, -1, -2, -2, -2, -2, -1, 0],
    [-1, -1, -2, -2, -2, -1, -1, 0], [-1, -1, -2, -2, -2, -1, 0, 0], [-1, -1, -1, -2, -2, -2, -1, 0], [-1, -1, -1, -2, -2, -1, -1, 0],
    [-1, -1, -1, -2, -2, -1, 0, 0], [-1, -1, -1, -1, -1, -1, -1, 0], [-1, -1, -1, -1, -1, -1, 0, 0], [-1, -1, -1, -1, -1, 0, 0, 0],
    [0, -1, -1, -2, -2, -2, -1, 0], [0, -1, -1, -2, -2, -1, -1, 0], [0, -1, -1, -2, -2, -1, 0, 0], [0, -1, -1, -1, -1, -1, -1, 0],
    [0, -1, -1, -1, -1, -1, 0, 0], [0, -1, -1, -1, -1, 0, 0, 0], [0, -1, 0, -1, -1, -1, -1, 0], [0, -1, 0, -1, -1, -1, 0, 0],
    [0, -1, 0, -1, -1, 0, 0, 0], [0, -1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, -1, -1, -1, 0], [0, 0, 0, 0, -1, -1, 0, 0],
    [0, 0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0, 0, 0], [1, 0, 1, 1, 0, 0, 0, 0]])]

/-- Four points which are excluded by the level `2` of the first simple root. -/
def twice4 : List (List ℤ × ℕ) := [
  ([-20, 0, 2, 2, 0, 2, 0, 17], 0),
  ([-20, 2, 2, 0, 2, 0, 2, 16], 3),
  ([-22, 2, 2, 0, 2, 2, 2, 14], 4),
  ([-38, 14, 2, 2, 2, 2, 2, 6], 0)]

/-- The reason is correct for a list of values. The Boolean `z` says that the zero vector is in the fibre. -/
def okK (z : Bool) (vs : List ℤ) : Option (Bool × ℤ × ℕ) → Bool
  | none => !decide ((11 : ℤ) ∣ vs.sum)
  | some (sg, m, n) => bad z (if sg then vs else vs.map fun v => -v) m n

/-- The values of the fibre. -/
def vals3 (S : List Bool) (k ts : List ℕ) (b : ℕ) : List ℤ := (rowsOf S k).map fun l => -20 - (b : ℤ) + (dotN l ts : ℕ)

theorem split3_check : ∀ y ∈ list3, y ∈ open3 ∨ ∃ z ∈ kill3, z.1 = y := by decide +kernel

theorem kill3_check : ∀ y ∈ kill3, okK false (vals3 y.1.1 y.1.2.1 y.1.2.2.1 y.1.2.2.2) y.2 = true := by decide +kernel

theorem cert3_check : cert3.all (fun y => okC y.1 y.2) = true := by decide +kernel

/-- The solutions of two linear equations. -/
def two (p q A p' q' B : ℤ) (f : ℤ → ℤ → Bool) : Bool :=
  let d := p * q' - q * p'
  let u := A * q' - q * B
  let v := p * B - A * p'
  if d = 0 then !(u == 0 && v == 0) else !(u % d == 0 && v % d == 0) || f (u / d) (v / d)

theorem two_sound {p q A p' q' B : ℤ} {f : ℤ → ℤ → Bool} (h : two p q A p' q' B f = true) {y z : ℤ} (h1 : p * y + q * z = A) (h2 : p' * y + q' * z = B) : f y z = true := by
  have hu : A * q' - q * B = (p * q' - q * p') * y := by rw [← h1, ← h2]; ring
  have hv : p * B - A * p' = (p * q' - q * p') * z := by rw [← h1, ← h2]; ring
  simp only [two] at h
  split_ifs at h with hd
  · rw [hu, hv, hd] at h; simp at h
  · rw [hu, hv, Int.mul_emod_right, Int.mul_emod_right, Int.mul_ediv_cancel_left _ hd, Int.mul_ediv_cancel_left _ hd] at h
    simpa using h

/-- The sum of the roots with given coefficients. -/
def lsum (M : List Bool) (k : List ℤ) : List ℤ := List.ofFn fun s : Fin 8 => ((Z8.filter fun l => key M l = k).map (·.getD s 0)).sum

/-- The test for the last step of the chain. -/
def jmp (S C : List Bool) (k : List ℕ) (Y : List ℤ) : Bool := posE8.any fun m =>
  let n := key S m
  !(n == k) && (leL k n && (key C n == key C k && decide (dotL (castL n) Y - dotL (castL k) Y ≤ 22)))

/-- The test for a point. -/
def pt (S C M : List Bool) (k ts : List ℕ) (Y : List ℤ) : Bool :=
  !((List.zip C Y).all fun z => z.1 || decide (2 < z.2)) || (!jmp S C k Y ||
    let X := fill S Y (castL ts)
    (cert3.any (fun z => M.getD z.1 false && z.2.X == X) || (M == [true, false, false, false, false, false, false, false] && twice4.any fun z => z.1 == X)))

/-- The test for one case and one set of simple roots outside the Levi subgroup. -/
def opn (y : List Bool × List ℕ × List ℕ × ℕ) (C : List Bool) : Bool :=
  let M := fill y.1 C (List.replicate 5 false)
  let s := lsum M (castL (key C y.2.1))
  let a := key y.1 s
  let c := dotL (keep y.1 s) (castL y.2.2.1)
  let f := pt y.1 C M y.2.1 y.2.2.1
  let k : ℕ → ℤ := fun i => (y.2.1.getD i 0 : ℕ)
  let o : ℤ := -20 - (y.2.2.2 : ℤ)
  ((List.range 20).all fun t : ℕ =>
    let g : ℤ := t + 3
    (C.getD 0 false || two (k 1) (k 2) (o - k 0 * g) (a.getD 1 0) (a.getD 2 0) (-c - a.getD 0 0 * g) fun y z => f [g, y, z]) &&
    ((C.getD 1 false || two (k 0) (k 2) (o - k 1 * g) (a.getD 0 0) (a.getD 2 0) (-c - a.getD 1 0 * g) fun y z => f [y, g, z]) &&
    (C.getD 2 false || two (k 0) (k 1) (o - k 2 * g) (a.getD 0 0) (a.getD 1 0) (-c - a.getD 2 0 * g) fun y z => f [y, z, g])))

theorem open3_check : ∀ y ∈ open3, ∀ c₀ c₁ c₂ : Bool, (key [c₀, c₁, c₂] y.2.1).sum ≠ 0 → opn y [c₀, c₁, c₂] = true := by decide +kernel

/-- The sum of the values of the fibre is not zero. -/
theorem open3_sum : ∀ y ∈ open3, (vals3 y.1 y.2.1 y.2.2.1 y.2.2.2).sum ≠ 0 := by decide +kernel

/-- The positions in a set. -/
def pos : ℕ → List Bool → List ℕ
  | _, [] => []
  | n, true :: S => n :: pos (n + 1) S
  | n, false :: S => pos (n + 1) S

theorem pos3 : ∀ E ∈ tab3, ∃ o₀ o₁ o₂ : Fin 8, o₀ ≠ o₁ ∧ o₀ ≠ o₂ ∧ o₁ ≠ o₂ ∧ nk E.1 = 5 ∧ pos 0 E.1 = [↑o₀, ↑o₁, ↑o₂] ∧ (∀ s : Fin 8, E.1.getD s false = true ↔ s = o₀ ∨ s = o₁ ∨ s = o₂) := by decide +kernel

/-- The vector is in the set, or it is not a root and not zero. -/
def stay (C : List (List ℤ)) (m : List ℤ) : Bool := C.contains m || !(Z8.contains m || m == zer 8)

theorem stay_mem {C : List (List ℤ)} {m : List ℤ} (h : stay C m = true) (h' : m ∈ Z8 ∨ m = zer 8) : m ∈ C := by
  simp only [stay, Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, List.contains_iff_mem] at h
  refine h.resolve_right fun h1 => ?_
  rcases h' with h' | h'
  · rw [List.contains_iff_mem.2 h'] at h1; cases h1.1
  · rw [h', beq_self_eq_true] at h1; cases h1.2

/-- The closed set `y.2.2` contains the vectors which differ from its elements by a root in the list `R` of value `2`. -/
abbrev Comp (R : List (List ℤ)) (y : ℕ × List ℤ × List (List ℤ)) : Prop :=
  ∀ r ∈ R, r.getD y.1 0 = 0 → dotL r y.2.1 = 2 → ∀ l ∈ y.2.2, stay y.2.2 (List.zipWith (· + ·) l r) = true ∧ stay y.2.2 (List.zipWith (· - ·) l r) = true

-- Check the closure condition on disjoint lists of roots. The early
-- roots contribute many more steps, so use shorter blocks there.
private theorem comp_parts {L : List (ℕ × List ℤ × List (List ℤ))} {R : List (List ℤ)}
    (n : ℕ) (ha : ∀ y ∈ L, Comp (R.take n) y) (hb : ∀ y ∈ L, Comp (R.drop n) y) :
    ∀ y ∈ L, Comp R y := by
  intro y hy
  unfold Comp
  rw [← List.take_append_drop n R, List.forall_mem_append]
  exact ⟨ha y hy, hb y hy⟩

theorem comp4_check_0 : ∀ y ∈ comp4.take 3, Comp Z8 y := by
  rw [← List.take_append_drop 1 (comp4.take 3), List.forall_mem_append]
  constructor
  · refine comp_parts 12 ?_ ?_ <;> as_aux_lemma => decide +kernel
  · rw [← List.take_append_drop 1 ((comp4.take 3).drop 1), List.forall_mem_append]
    constructor <;> refine comp_parts 12 ?_ ?_ <;> as_aux_lemma => decide +kernel

theorem comp4_check_1 : ∀ y ∈ comp4.drop 3, Comp (Z8.take 120) y := by
  refine comp_parts 8 ?_ ?_
  · refine comp_parts 4 ?_ ?_ <;> refine comp_parts 2 ?_ ?_ <;>
      as_aux_lemma => decide +kernel
  · refine comp_parts 4 ?_ ?_ <;> as_aux_lemma => decide +kernel

theorem comp4_check_2 : ∀ y ∈ comp4.drop 3, Comp (Z8.drop 120) y := by decide +kernel

theorem comp4_sum : ∀ y ∈ comp4, ¬ (11 : ℤ) ∣ ((Z8.filter fun l => l ∈ y.2.2).map fun l => dotL l y.2.1).sum := by decide +kernel

/-- The points and the closed sets. -/
theorem comp4_check : ∀ y ∈ comp4, (∀ l ∈ y.2.2, ∀ r ∈ Z8, r.getD y.1 0 = 0 → dotL r y.2.1 = 2 →
      stay y.2.2 (List.zipWith (· + ·) l r) = true ∧ stay y.2.2 (List.zipWith (· - ·) l r) = true) ∧
    ¬ (11 : ℤ) ∣ ((Z8.filter fun l => l ∈ y.2.2).map fun l => dotL l y.2.1).sum := by
  have h : ∀ y ∈ comp4.take 3 ++ comp4.drop 3, Comp Z8 y := List.forall_mem_append.2 ⟨comp4_check_0, fun y hy r hr =>
    (List.mem_append.1 (List.take_append_drop 120 Z8 ▸ hr)).elim (comp4_check_1 y hy r) (comp4_check_2 y hy r)⟩
  exact fun y hy => ⟨fun l hl r hr h1 h2 => h y hy r hr h1 h2 l hl, comp4_sum y hy⟩

theorem twice4_check : ∀ y ∈ twice4, (∃ l ∈ Z8, l.getD 0 0 = 2 ∧ dotL l y.1 = 2 * 11) ∧ (∀ l ∈ Z8, l.getD 0 0 = 2 → dotL l y.1 ≤ 2 * 11 ∧ dotL l y.1 ≠ 2 * 11 - 2 ∧ dotL l y.1 ≠ -(2 + 2 * (y.2 : ℤ))) ∧
    (Z8.filter fun l => l.getD 0 0 = 2 ∧ dotL l y.1 = 0).length ≤ (Z8.filter fun l => l.getD 0 0 = 2 ∧ dotL l y.1 = -2).length ∧ y.2 + 2 ≤ 11 := by decide +kernel

/-- The points of the first two lists. -/
theorem fin8_check : ∀ y ∈ fin8, (∃ z ∈ comp4, z.1 = y.1 ∧ z.2.1 = y.2) ∨ y.1 = 0 ∧ ((∃ z ∈ twice4, z.1 = y.2) ∨ y.2 = [-26, 2, 2, 2, 2, 2, 2, 12]) := by decide +kernel

/-- Two roots whose heights differ by at least `20`. -/
theorem far_check : ∀ l ∈ posE8, ∀ m ∈ posE8, leL l m = true → l.sum + 20 ≤ m.sum → ∀ c t : Fin 8, l.getD c 0 = m.getD c 0 → l.getD c 0 ≠ 0 → t ≠ c → l.getD t 0 ≠ m.getD t 0 := by
  have block {L : List (List ℕ)} {P : List ℕ → Prop} (n : ℕ)
      (h : ∀ x ∈ L.take n, P x) (h' : ∀ x ∈ L.drop n, P x) : ∀ x ∈ L, P x := by
    rw [← List.take_append_drop n L, List.forall_mem_append]
    exact ⟨h, h'⟩
  refine block 60 ?_ ?_ <;> refine block 30 ?_ ?_ <;> refine block 15 ?_ ?_ <;>
    as_aux_lemma => decide +kernel

theorem pos1 : ∀ E ∈ tab1, E.k = 1 ∧ E.c < 8 ∧ pos 0 E.S = [E.c] ∧ ∀ s : Fin 8, E.S.getD s false = true ↔ (s : ℕ) = E.c := by decide +kernel

theorem pos2 : ∀ E ∈ tab2, E.c₀ < 8 ∧ E.c₁ < 8 ∧ E.c₀ ≠ E.c₁ ∧ pos 0 E.S = [E.c₀, E.c₁] ∧ (∀ s : Fin 8, E.S.getD s false = true ↔ (s : ℕ) = E.c₀ ∨ (s : ℕ) = E.c₁) ∧
    (E.k₀ ≠ 0 → E.s₀.length = 8) ∧ (E.k₁ ≠ 0 → E.s₁.length = 8) := by decide +kernel

theorem pos0 : ∀ E ∈ tab0, ∃ c : Fin 8, ∀ s : Fin 8, E.1.getD s false = true ↔ s = c := by decide +kernel

end Eleven
end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
