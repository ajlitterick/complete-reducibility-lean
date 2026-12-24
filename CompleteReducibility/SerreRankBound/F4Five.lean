/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.Char.Cases
import CompleteReducibility.SerreRankBound.F4Seven

/-!
# Serre's theorem for subgroups of type `A₁`: type `F₄` in characteristic `5`

* `gcr_F4_five`: the image of every homomorphism from `SL₂` to a simply connected group of type `F₄` in characteristic `5` is completely reducible.
* `serreA1_F4_five`: the same as a `SerreBound.SerreA1`.

The bound of `gcr_of_heights` needs `p ≥ 7`. For `p = 5` there are `57` cases for the first three steps and the step of weight `10 q` of a chain of roots (`cfgsF4`; the kernel checks
that there are no others). In all but `8` cases there are no values of the simple roots with the sum zero on the first level. In the other cases the values are determined. Six cases
are excluded by the trace on a part of a level or by the next weight. In the last case the Levi subgroup is of type `B₃`, the values are `(6, 2, 2, -8) q`, and the level of the natural
module has the values `±10 q, ±4 q, ±2 q, 0`.
-/

open CategoryTheory AlgebraicGeometry WithConv

universe u

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1

open IntVector SerreBound

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-- The positive roots of `F₄` as vectors of coefficients. -/
def posF4 : List (List ℕ) :=
  [[0, 0, 0, 1], [0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 1, 1], [0, 1, 1, 0], [1, 1, 0, 0], [0, 1, 1, 1], [0, 1, 2, 0], [1, 1, 1, 0], [0, 1, 2, 1], [1, 1, 1, 1],
   [1, 1, 2, 0], [0, 1, 2, 2], [1, 1, 2, 1], [1, 2, 2, 0], [1, 1, 2, 2], [1, 2, 2, 1], [1, 2, 2, 2], [1, 2, 3, 1], [1, 2, 3, 2], [1, 2, 4, 2], [1, 3, 4, 2], [2, 3, 4, 2]]

/-- The differences of heights. -/
theorem heights_F4 : Heights datF4 4 rootsF4 posF4 9 4 := ⟨by decide +kernel, by decide +kernel⟩

theorem full_F4 : Full datF4 4 rootsF4 posF4 := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The cases. -/
def cfgsF4 : List (Cfg 4) :=
  [⟨0, 1, [1, 1, 0, 0], [1, 1, 2, 1], [1, 2, 2, 1], []⟩,
   ⟨0, 1, [1, 1, 0, 0], [1, 1, 2, 1], [1, 2, 2, 2], [[0, 0, 1, 0]]⟩,
   ⟨0, 1, [1, 1, 0, 0], [1, 1, 2, 1], [1, 2, 3, 1], [[0, 0, 1, 0]]⟩,
   ⟨0, 1, [1, 1, 0, 0], [1, 1, 2, 1], [1, 2, 3, 2], [[0, 0, 1, 0]]⟩,
   ⟨0, 1, [1, 1, 0, 0], [1, 1, 2, 1], [1, 2, 4, 2], [[0, 0, 1, 0]]⟩,
   ⟨0, 1, [1, 1, 0, 0], [1, 1, 2, 1], [1, 3, 4, 2], []⟩,
   ⟨0, 1, [1, 1, 0, 0], [1, 1, 2, 2], [1, 2, 2, 2], []⟩,
   ⟨0, 1, [1, 1, 0, 0], [1, 1, 2, 2], [1, 2, 3, 2], []⟩,
   ⟨0, 1, [1, 1, 0, 0], [1, 1, 2, 2], [1, 2, 4, 2], [[0, 0, 0, 1]]⟩,
   ⟨0, 1, [1, 1, 0, 0], [1, 1, 2, 2], [1, 2, 4, 2], [[0, 0, 1, 0]]⟩,
   ⟨0, 1, [1, 1, 0, 0], [1, 1, 2, 2], [1, 3, 4, 2], []⟩,
   ⟨0, 1, [1, 1, 1, 0], [1, 1, 2, 2], [1, 2, 2, 2], [[0, 0, 1, 0]]⟩,
   ⟨0, 1, [1, 1, 1, 0], [1, 1, 2, 2], [1, 2, 3, 2], [[0, 0, 1, 0]]⟩,
   ⟨0, 1, [1, 1, 1, 0], [1, 1, 2, 2], [1, 2, 4, 2], [[0, 0, 1, 0]]⟩,
   ⟨0, 1, [1, 1, 1, 0], [1, 1, 2, 2], [1, 3, 4, 2], []⟩,
   ⟨0, 1, [1, 2, 2, 0], [1, 2, 3, 2], [1, 3, 4, 2], []⟩,
   ⟨0, 1, [1, 2, 2, 0], [1, 2, 4, 2], [1, 3, 4, 2], []⟩,
   ⟨0, 1, [1, 2, 2, 1], [1, 2, 4, 2], [1, 3, 4, 2], []⟩,
   ⟨0, 2, [1, 1, 2, 0], [1, 2, 2, 2], [1, 2, 3, 2], []⟩,
   ⟨0, 2, [1, 1, 2, 0], [1, 2, 2, 2], [1, 2, 4, 2], []⟩,
   ⟨0, 2, [1, 1, 2, 0], [1, 2, 2, 2], [1, 3, 4, 2], []⟩,
   ⟨0, 3, [1, 0, 0, 0], [1, 1, 2, 0], [1, 1, 2, 1], [[0, 1, 0, 0]]⟩,
   ⟨0, 3, [1, 0, 0, 0], [1, 1, 2, 0], [1, 1, 2, 2], [[0, 1, 0, 0]]⟩,
   ⟨0, 3, [1, 0, 0, 0], [1, 1, 2, 0], [1, 2, 2, 1], [[0, 1, 0, 0]]⟩,
   ⟨0, 3, [1, 0, 0, 0], [1, 1, 2, 0], [1, 2, 2, 2], []⟩,
   ⟨0, 3, [1, 0, 0, 0], [1, 1, 2, 0], [1, 2, 3, 1], []⟩,
   ⟨0, 3, [1, 0, 0, 0], [1, 1, 2, 0], [1, 2, 3, 2], [[0, 1, 0, 0]]⟩,
   ⟨0, 3, [1, 0, 0, 0], [1, 1, 2, 0], [1, 2, 4, 2], [[0, 1, 0, 0]]⟩,
   ⟨0, 3, [1, 0, 0, 0], [1, 1, 2, 0], [1, 3, 4, 2], [[0, 1, 0, 0]]⟩,
   ⟨0, 3, [1, 0, 0, 0], [1, 2, 2, 0], [1, 2, 2, 1], [[0, 1, 0, 0]]⟩,
   ⟨0, 3, [1, 0, 0, 0], [1, 2, 2, 0], [1, 2, 2, 2], [[0, 1, 0, 0]]⟩,
   ⟨0, 3, [1, 0, 0, 0], [1, 2, 2, 0], [1, 2, 3, 1], [[0, 1, 0, 0]]⟩,
   ⟨0, 3, [1, 0, 0, 0], [1, 2, 2, 0], [1, 2, 3, 2], []⟩,
   ⟨0, 3, [1, 0, 0, 0], [1, 2, 2, 0], [1, 2, 4, 2], [[0, 1, 0, 0]]⟩,
   ⟨0, 3, [1, 0, 0, 0], [1, 2, 2, 0], [1, 3, 4, 2], [[0, 1, 0, 0]]⟩,
   ⟨0, 3, [1, 1, 0, 0], [1, 2, 2, 0], [1, 2, 2, 1], [[0, 1, 0, 0]]⟩,
   ⟨0, 3, [1, 1, 0, 0], [1, 2, 2, 0], [1, 2, 2, 2], [[0, 1, 0, 0]]⟩,
   ⟨0, 3, [1, 1, 0, 0], [1, 2, 2, 0], [1, 2, 3, 1], []⟩,
   ⟨0, 3, [1, 1, 0, 0], [1, 2, 2, 0], [1, 2, 3, 2], [[0, 1, 0, 0]]⟩,
   ⟨0, 3, [1, 1, 0, 0], [1, 2, 2, 0], [1, 2, 4, 2], [[0, 1, 0, 0]]⟩,
   ⟨0, 3, [1, 1, 0, 0], [1, 2, 2, 0], [1, 3, 4, 2], [[0, 1, 0, 0]]⟩,
   ⟨0, 3, [1, 1, 1, 1], [1, 2, 3, 1], [1, 2, 3, 2], []⟩,
   ⟨0, 3, [1, 1, 1, 1], [1, 2, 3, 1], [1, 2, 4, 2], []⟩,
   ⟨0, 3, [1, 1, 1, 1], [1, 2, 3, 1], [1, 3, 4, 2], []⟩,
   ⟨1, 0, [0, 1, 0, 0], [0, 1, 2, 1], [1, 1, 2, 1], []⟩,
   ⟨1, 0, [0, 1, 0, 0], [0, 1, 2, 1], [1, 1, 2, 2], []⟩,
   ⟨1, 0, [0, 1, 0, 0], [0, 1, 2, 2], [1, 1, 2, 2], []⟩,
   ⟨1, 0, [0, 1, 1, 0], [0, 1, 2, 2], [1, 1, 2, 2], []⟩,
   ⟨1, 3, [0, 1, 0, 0], [1, 1, 2, 0], [1, 1, 2, 1], [[1, 0, 0, 0]]⟩,
   ⟨1, 3, [0, 1, 0, 0], [1, 1, 2, 0], [1, 1, 2, 2], [[1, 0, 0, 0]]⟩,
   ⟨2, 1, [0, 1, 2, 0], [1, 1, 2, 2], [1, 2, 2, 2], [[1, 0, 0, 0]]⟩,
   ⟨3, 0, [0, 0, 0, 1], [0, 1, 2, 1], [1, 1, 2, 1], [[0, 1, 0, 0]]⟩,
   ⟨3, 0, [0, 0, 0, 1], [0, 1, 2, 1], [1, 2, 2, 1], [[0, 1, 0, 0]]⟩,
   ⟨3, 0, [0, 0, 0, 1], [0, 1, 2, 1], [1, 2, 3, 1], [[0, 1, 0, 0]]⟩,
   ⟨3, 0, [1, 1, 2, 2], [1, 2, 4, 2], [2, 3, 4, 2], [[0, 1, 0, 0]]⟩,
   ⟨3, 0, [1, 1, 2, 2], [1, 3, 4, 2], [2, 3, 4, 2], []⟩,
   ⟨3, 0, [1, 2, 2, 2], [1, 3, 4, 2], [2, 3, 4, 2], [[0, 1, 0, 0]]⟩]

/-- The cases without a simple root with a large value. -/
def cfgsF4' : List (Cfg 4) :=
  [⟨0, 0, [1, 0, 0, 0], [1, 1, 1, 1], [1, 2, 4, 2], [[0, 0, 0, 1], [0, 0, 1, 0], [0, 1, 0, 0]]⟩,
   ⟨0, 0, [1, 0, 0, 0], [1, 1, 1, 1], [1, 3, 4, 2], [[0, 0, 0, 1], [0, 0, 1, 0], [0, 1, 0, 0]]⟩,
   ⟨0, 0, [1, 0, 0, 0], [1, 1, 2, 0], [1, 2, 4, 2], [[0, 0, 1, 0], [0, 1, 0, 0]]⟩,
   ⟨0, 0, [1, 0, 0, 0], [1, 1, 2, 0], [1, 3, 4, 2], [[0, 0, 1, 0], [0, 1, 0, 0]]⟩,
   ⟨0, 0, [1, 0, 0, 0], [1, 1, 2, 1], [1, 3, 4, 2], [[0, 0, 1, 0], [0, 0, 1, 1], [0, 1, 0, 0]]⟩,
   ⟨0, 0, [1, 0, 0, 0], [1, 1, 2, 1], [1, 3, 4, 2], [[0, 0, 1, 0], [0, 0, 1, 1], [0, 1, 0, 0]]⟩,
   ⟨0, 0, [1, 0, 0, 0], [1, 1, 2, 1], [1, 3, 4, 2], [[0, 0, 0, 1], [0, 0, 2, 0], [0, 1, 0, 0]]⟩,
   ⟨0, 0, [1, 0, 0, 0], [1, 1, 2, 1], [1, 3, 4, 2], [[0, 0, 0, 1], [0, 0, 1, 0], [0, 1, 1, 0]]⟩,
   ⟨0, 0, [1, 0, 0, 0], [1, 1, 2, 1], [1, 3, 4, 2], [[0, 0, 0, 1], [0, 0, 1, 0], [0, 1, 1, 0]]⟩,
   ⟨0, 0, [1, 0, 0, 0], [1, 2, 2, 0], [1, 3, 4, 2], [[0, 0, 1, 0], [0, 1, 0, 0], [0, 1, 1, 0]]⟩,
   ⟨0, 0, [1, 0, 0, 0], [1, 2, 2, 0], [1, 3, 4, 2], [[0, 0, 2, 0], [0, 1, 0, 0]]⟩,
   ⟨0, 0, [1, 0, 0, 0], [1, 2, 2, 0], [1, 3, 4, 2], [[0, 0, 1, 0], [0, 1, 0, 0], [0, 1, 1, 0]]⟩,
   ⟨0, 0, [1, 1, 0, 0], [1, 1, 2, 1], [1, 3, 4, 2], [[0, 0, 0, 1], [0, 0, 1, 0]]⟩,
   ⟨0, 0, [1, 1, 0, 0], [1, 1, 2, 1], [1, 3, 4, 2], [[0, 0, 0, 1], [0, 0, 1, 0]]⟩,
   ⟨0, 0, [1, 1, 0, 0], [1, 2, 2, 0], [1, 3, 4, 2], [[0, 0, 1, 0], [0, 1, 0, 0]]⟩]

/-- There are no other chains. -/
theorem table_F4 : Table 4 5 posF4 cfgsF4 cfgsF4' := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The case `c` does not occur. -/
def BadF4 (c : Cfg 4) : Prop :=
  ∀ (i : ℕ) (x : Fin 4 → ℤ) (q : ℤ), q = (((5 : ℕ) ^ i : ℕ) : ℤ) → 0 < q → q % 2 = 1 → Sys 5 i 4 (signed posF4) c.j x → (∀ s, s ≠ c.j → 0 ≤ x s) →
    (2 * q < x c.g ∧ (∀ s : Fin 4, c.l₀.getD s 0 < c.l₁.getD s 0 → x s ≤ 2 * q) ∨ c.g = c.j ∧ ∀ s : Fin 4, c.l₀.getD s 0 < c.l₂.getD s 0 → x s ≤ 2 * q) → valN x c.l₀ = -(8 * q) → valN x c.l₁ = valN x c.l₀ + 6 * q → valN x c.l₂ = valN x c.l₁ + 10 * q →
    (∀ u ∈ c.us, valN x u = 2 * q) → False

theorem valN_F4 (x : Fin 4 → ℤ) (a b c d : ℕ) : valN x [a, b, c, d] = a * x 0 + b * x 1 + c * x 2 + d * x 3 := by
  rw [valN]; simp [Fin.sum_univ_succ]; ring

theorem val_F4 (x : Fin 4 → ℤ) (a b c d : ℤ) : val x [a, b, c, d] = a * x 0 + b * x 1 + c * x 2 + d * x 3 := by
  rw [val]; simp [Fin.sum_univ_succ]; ring

theorem sum_F4_0 {i : ℕ} {x : Fin 4 → ℤ} (S : Sys 5 i 4 (signed posF4) 0 x) : 14 * x 0 + 21 * x 1 + 28 * x 2 + 14 * x 3 = 0 := by
  have h := S.sum 1 one_ne_zero
  rwa [sum_map_val, show (List.ofFn fun s : Fin 4 => (((signed posF4).filter fun l => l.getD (((0 : Fin 4) : ℕ)) 0 = 1).map (·.getD s 0)).sum) = [14, 21, 28, 14] from by decide +kernel, val_F4] at h

theorem sum_F4_1 {i : ℕ} {x : Fin 4 → ℤ} (S : Sys 5 i 4 (signed posF4) 1 x) : 6 * x 0 + 12 * x 1 + 16 * x 2 + 8 * x 3 = 0 := by
  have h := S.sum 1 one_ne_zero
  rwa [sum_map_val, show (List.ofFn fun s : Fin 4 => (((signed posF4).filter fun l => l.getD (((1 : Fin 4) : ℕ)) 0 = 1).map (·.getD s 0)).sum) = [6, 12, 16, 8] from by decide +kernel, val_F4] at h

theorem sum_F4_2 {i : ℕ} {x : Fin 4 → ℤ} (S : Sys 5 i 4 (signed posF4) 2 x) : 2 * x 0 + 4 * x 1 + 6 * x 2 + 3 * x 3 = 0 := by
  have h := S.sum 1 one_ne_zero
  rwa [sum_map_val, show (List.ofFn fun s : Fin 4 => (((signed posF4).filter fun l => l.getD (((2 : Fin 4) : ℕ)) 0 = 1).map (·.getD s 0)).sum) = [2, 4, 6, 3] from by decide +kernel, val_F4] at h

theorem sum_F4_3 {i : ℕ} {x : Fin 4 → ℤ} (S : Sys 5 i 4 (signed posF4) 3 x) : 4 * x 0 + 8 * x 1 + 12 * x 2 + 8 * x 3 = 0 := by
  have h := S.sum 1 one_ne_zero
  rwa [sum_map_val, show (List.ofFn fun s : Fin 4 => (((signed posF4).filter fun l => l.getD (((3 : Fin 4) : ℕ)) 0 = 1).map (·.getD s 0)).sum) = [4, 8, 12, 8] from by decide +kernel, val_F4] at h

theorem bad_F4_0 : BadF4 ⟨0, 1, [1, 1, 0, 0], [1, 1, 2, 1], [1, 2, 2, 1], []⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 h2
  omega

theorem bad_F4_1 : BadF4 ⟨0, 1, [1, 1, 0, 0], [1, 1, 2, 1], [1, 2, 2, 2], [[0, 0, 1, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have u0 := h7 [0, 0, 1, 0] (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 h2
  omega

theorem bad_F4_2 : BadF4 ⟨0, 1, [1, 1, 0, 0], [1, 1, 2, 1], [1, 2, 3, 1], [[0, 0, 1, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have u0 := h7 [0, 0, 1, 0] (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 h2
  omega

theorem bad_F4_3 : BadF4 ⟨0, 1, [1, 1, 0, 0], [1, 1, 2, 1], [1, 2, 3, 2], [[0, 0, 1, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have u0 := h7 [0, 0, 1, 0] (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 h2
  omega

theorem bad_F4_4 : BadF4 ⟨0, 1, [1, 1, 0, 0], [1, 1, 2, 1], [1, 2, 4, 2], [[0, 0, 1, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have u0 := h7 [0, 0, 1, 0] (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 h2
  have hx : x = fun s => (![-12, 4, 2, 2] : Fin 4 → ℤ) s * ((5 ^ i : ℕ) : ℤ) := by
    rw [← hq]; funext s; fin_cases s <;> simp <;> omega
  rw [hx] at S
  exact S.not_tr (by norm_num) 1 1 0 (by decide +kernel)

theorem bad_F4_5 : BadF4 ⟨0, 1, [1, 1, 0, 0], [1, 1, 2, 1], [1, 3, 4, 2], []⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 h2
  omega

theorem bad_F4_6 : BadF4 ⟨0, 1, [1, 1, 0, 0], [1, 1, 2, 2], [1, 2, 2, 2], []⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 h2
  omega

theorem bad_F4_7 : BadF4 ⟨0, 1, [1, 1, 0, 0], [1, 1, 2, 2], [1, 2, 3, 2], []⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 h2
  omega

theorem bad_F4_8 : BadF4 ⟨0, 1, [1, 1, 0, 0], [1, 1, 2, 2], [1, 2, 4, 2], [[0, 0, 0, 1]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have u0 := h7 [0, 0, 0, 1] (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 h2
  have hx : x = fun s => (![-16, 8, 1, 2] : Fin 4 → ℤ) s * ((5 ^ i : ℕ) : ℤ) := by
    rw [← hq]; funext s; fin_cases s <;> simp <;> omega
  rw [hx] at S
  exact S.not_tr (by norm_num) 1 1 0 (by decide +kernel)

theorem bad_F4_9 : BadF4 ⟨0, 1, [1, 1, 0, 0], [1, 1, 2, 2], [1, 2, 4, 2], [[0, 0, 1, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have u0 := h7 [0, 0, 1, 0] (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 h2
  have hx : x = fun s => (![-14, 6, 2, 1] : Fin 4 → ℤ) s * ((5 ^ i : ℕ) : ℤ) := by
    rw [← hq]; funext s; fin_cases s <;> simp <;> omega
  rw [hx] at S
  exact S.not_tr (by norm_num) 1 1 0 (by decide +kernel)

theorem bad_F4_10 : BadF4 ⟨0, 1, [1, 1, 0, 0], [1, 1, 2, 2], [1, 3, 4, 2], []⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 h2
  omega

theorem bad_F4_11 : BadF4 ⟨0, 1, [1, 1, 1, 0], [1, 1, 2, 2], [1, 2, 2, 2], [[0, 0, 1, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have u0 := h7 [0, 0, 1, 0] (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 h2
  omega

theorem bad_F4_12 : BadF4 ⟨0, 1, [1, 1, 1, 0], [1, 1, 2, 2], [1, 2, 3, 2], [[0, 0, 1, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have u0 := h7 [0, 0, 1, 0] (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 h2
  have hx : x = fun s => (![-18, 8, 2, 2] : Fin 4 → ℤ) s * ((5 ^ i : ℕ) : ℤ) := by
    rw [← hq]; funext s; fin_cases s <;> simp <;> omega
  rw [hx] at S
  exact S.not_tr (by norm_num) 1 1 0 (by decide +kernel)

theorem bad_F4_13 : BadF4 ⟨0, 1, [1, 1, 1, 0], [1, 1, 2, 2], [1, 2, 4, 2], [[0, 0, 1, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have u0 := h7 [0, 0, 1, 0] (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 h2
  omega

theorem bad_F4_14 : BadF4 ⟨0, 1, [1, 1, 1, 0], [1, 1, 2, 2], [1, 3, 4, 2], []⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 h2
  omega

theorem bad_F4_15 : BadF4 ⟨0, 1, [1, 2, 2, 0], [1, 2, 3, 2], [1, 3, 4, 2], []⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 h2
  omega

theorem bad_F4_16 : BadF4 ⟨0, 1, [1, 2, 2, 0], [1, 2, 4, 2], [1, 3, 4, 2], []⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 h2
  omega

theorem bad_F4_17 : BadF4 ⟨0, 1, [1, 2, 2, 1], [1, 2, 4, 2], [1, 3, 4, 2], []⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 h2
  omega

theorem bad_F4_18 : BadF4 ⟨0, 2, [1, 1, 2, 0], [1, 2, 2, 2], [1, 2, 3, 2], []⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m1 := h3 1 (by decide)
  have m3 := h3 3 (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 h2
  omega

theorem bad_F4_19 : BadF4 ⟨0, 2, [1, 1, 2, 0], [1, 2, 2, 2], [1, 2, 4, 2], []⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m1 := h3 1 (by decide)
  have m3 := h3 3 (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 h2
  omega

theorem bad_F4_20 : BadF4 ⟨0, 2, [1, 1, 2, 0], [1, 2, 2, 2], [1, 3, 4, 2], []⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m1 := h3 1 (by decide)
  have m3 := h3 3 (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 h2
  omega

theorem bad_F4_21 : BadF4 ⟨0, 3, [1, 0, 0, 0], [1, 1, 2, 0], [1, 1, 2, 1], [[0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have u0 := h7 [0, 1, 0, 0] (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 h2
  omega

theorem bad_F4_22 : BadF4 ⟨0, 3, [1, 0, 0, 0], [1, 1, 2, 0], [1, 1, 2, 2], [[0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have u0 := h7 [0, 1, 0, 0] (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 h2
  omega

theorem bad_F4_23 : BadF4 ⟨0, 3, [1, 0, 0, 0], [1, 1, 2, 0], [1, 2, 2, 1], [[0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have u0 := h7 [0, 1, 0, 0] (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 h2
  omega

theorem bad_F4_24 : BadF4 ⟨0, 3, [1, 0, 0, 0], [1, 1, 2, 0], [1, 2, 2, 2], []⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 h2
  omega

theorem bad_F4_25 : BadF4 ⟨0, 3, [1, 0, 0, 0], [1, 1, 2, 0], [1, 2, 3, 1], []⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 h2
  omega

theorem bad_F4_26 : BadF4 ⟨0, 3, [1, 0, 0, 0], [1, 1, 2, 0], [1, 2, 3, 2], [[0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have u0 := h7 [0, 1, 0, 0] (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 h2
  omega

theorem bad_F4_27 : BadF4 ⟨0, 3, [1, 0, 0, 0], [1, 1, 2, 0], [1, 2, 4, 2], [[0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have u0 := h7 [0, 1, 0, 0] (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 h2
  omega

theorem bad_F4_28 : BadF4 ⟨0, 3, [1, 0, 0, 0], [1, 1, 2, 0], [1, 3, 4, 2], [[0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have u0 := h7 [0, 1, 0, 0] (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 h2
  omega

theorem bad_F4_29 : BadF4 ⟨0, 3, [1, 0, 0, 0], [1, 2, 2, 0], [1, 2, 2, 1], [[0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have u0 := h7 [0, 1, 0, 0] (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 h2
  omega

theorem bad_F4_30 : BadF4 ⟨0, 3, [1, 0, 0, 0], [1, 2, 2, 0], [1, 2, 2, 2], [[0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have u0 := h7 [0, 1, 0, 0] (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 h2
  omega

theorem bad_F4_31 : BadF4 ⟨0, 3, [1, 0, 0, 0], [1, 2, 2, 0], [1, 2, 3, 1], [[0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have u0 := h7 [0, 1, 0, 0] (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 h2
  omega

theorem bad_F4_32 : BadF4 ⟨0, 3, [1, 0, 0, 0], [1, 2, 2, 0], [1, 2, 3, 2], []⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 h2
  omega

theorem bad_F4_33 : BadF4 ⟨0, 3, [1, 0, 0, 0], [1, 2, 2, 0], [1, 2, 4, 2], [[0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have u0 := h7 [0, 1, 0, 0] (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 h2
  omega

theorem bad_F4_34 : BadF4 ⟨0, 3, [1, 0, 0, 0], [1, 2, 2, 0], [1, 3, 4, 2], [[0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have u0 := h7 [0, 1, 0, 0] (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 h2
  have hx : x = fun s => (![-8, 2, 1, 3] : Fin 4 → ℤ) s * ((5 ^ i : ℕ) : ℤ) := by
    rw [← hq]; funext s; fin_cases s <;> simp <;> omega
  rw [hx] at S
  exact S.not_below (by norm_num) [0, 1, 2, 1] (by decide +kernel)

theorem bad_F4_35 : BadF4 ⟨0, 3, [1, 1, 0, 0], [1, 2, 2, 0], [1, 2, 2, 1], [[0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have u0 := h7 [0, 1, 0, 0] (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 h2
  omega

theorem bad_F4_36 : BadF4 ⟨0, 3, [1, 1, 0, 0], [1, 2, 2, 0], [1, 2, 2, 2], [[0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have u0 := h7 [0, 1, 0, 0] (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 h2
  omega

theorem bad_F4_37 : BadF4 ⟨0, 3, [1, 1, 0, 0], [1, 2, 2, 0], [1, 2, 3, 1], []⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 h2
  omega

theorem bad_F4_38 : BadF4 ⟨0, 3, [1, 1, 0, 0], [1, 2, 2, 0], [1, 2, 3, 2], [[0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have u0 := h7 [0, 1, 0, 0] (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 h2
  omega

theorem bad_F4_39 : BadF4 ⟨0, 3, [1, 1, 0, 0], [1, 2, 2, 0], [1, 2, 4, 2], [[0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have u0 := h7 [0, 1, 0, 0] (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 h2
  have hx : x = fun s => (![-10, 2, 2, 3] : Fin 4 → ℤ) s * ((5 ^ i : ℕ) : ℤ) := by
    rw [← hq]; funext s; fin_cases s <;> simp <;> omega
  rw [hx] at S
  exact S.not_below (by norm_num) [0, 1, 2, 2] (by decide +kernel)

theorem bad_F4_40 : BadF4 ⟨0, 3, [1, 1, 0, 0], [1, 2, 2, 0], [1, 3, 4, 2], [[0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have u0 := h7 [0, 1, 0, 0] (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 h2
  omega

theorem bad_F4_41 : BadF4 ⟨0, 3, [1, 1, 1, 1], [1, 2, 3, 1], [1, 2, 3, 2], []⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 h2
  omega

theorem bad_F4_42 : BadF4 ⟨0, 3, [1, 1, 1, 1], [1, 2, 3, 1], [1, 2, 4, 2], []⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 h2
  omega

theorem bad_F4_43 : BadF4 ⟨0, 3, [1, 1, 1, 1], [1, 2, 3, 1], [1, 3, 4, 2], []⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 h2
  omega

theorem bad_F4_44 : BadF4 ⟨1, 0, [0, 1, 0, 0], [0, 1, 2, 1], [1, 1, 2, 1], []⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_1 S
  have p0 := h1 0 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 h2
  omega

theorem bad_F4_45 : BadF4 ⟨1, 0, [0, 1, 0, 0], [0, 1, 2, 1], [1, 1, 2, 2], []⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_1 S
  have p0 := h1 0 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 h2
  have hx : x = fun s => (![8, -8, 2, 2] : Fin 4 → ℤ) s * ((5 ^ i : ℕ) : ℤ) := by
    rw [← hq]; funext s; fin_cases s <;> simp <;> omega
  rw [hx] at S
  exact S.not_tr (by norm_num) 1 0 0 (by decide +kernel)

theorem bad_F4_46 : BadF4 ⟨1, 0, [0, 1, 0, 0], [0, 1, 2, 2], [1, 1, 2, 2], []⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_1 S
  have p0 := h1 0 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 h2
  omega

theorem bad_F4_47 : BadF4 ⟨1, 0, [0, 1, 1, 0], [0, 1, 2, 2], [1, 1, 2, 2], []⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_1 S
  have p0 := h1 0 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 h2
  omega

theorem bad_F4_48 : BadF4 ⟨1, 3, [0, 1, 0, 0], [1, 1, 2, 0], [1, 1, 2, 1], [[1, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_1 S
  have p0 := h1 0 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m0 := h3 0 (by decide)
  have m2 := h3 2 (by decide)
  have u0 := h7 [1, 0, 0, 0] (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 h2
  omega

theorem bad_F4_49 : BadF4 ⟨1, 3, [0, 1, 0, 0], [1, 1, 2, 0], [1, 1, 2, 2], [[1, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_1 S
  have p0 := h1 0 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have m0 := h3 0 (by decide)
  have m2 := h3 2 (by decide)
  have u0 := h7 [1, 0, 0, 0] (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 h2
  omega

theorem bad_F4_50 : BadF4 ⟨2, 1, [0, 1, 2, 0], [1, 1, 2, 2], [1, 2, 2, 2], [[1, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_2 S
  have p0 := h1 0 (by decide)
  have p1 := h1 1 (by decide)
  have p3 := h1 3 (by decide)
  have m0 := h3 0 (by decide)
  have m3 := h3 3 (by decide)
  have u0 := h7 [1, 0, 0, 0] (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 h2
  omega

theorem bad_F4_51 : BadF4 ⟨3, 0, [0, 0, 0, 1], [0, 1, 2, 1], [1, 1, 2, 1], [[0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_3 S
  have p0 := h1 0 (by decide)
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have u0 := h7 [0, 1, 0, 0] (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 h2
  omega

theorem bad_F4_52 : BadF4 ⟨3, 0, [0, 0, 0, 1], [0, 1, 2, 1], [1, 2, 2, 1], [[0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_3 S
  have p0 := h1 0 (by decide)
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have u0 := h7 [0, 1, 0, 0] (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 h2
  omega

theorem bad_F4_53 : BadF4 ⟨3, 0, [0, 0, 0, 1], [0, 1, 2, 1], [1, 2, 3, 1], [[0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_3 S
  have p0 := h1 0 (by decide)
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have u0 := h7 [0, 1, 0, 0] (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 h2
  have hx : x = fun s => (![6, 2, 2, -8] : Fin 4 → ℤ) s * ((5 ^ i : ℕ) : ℤ) := by
    rw [← hq]; funext s; fin_cases s <;> simp <;> omega
  rw [hx] at S
  exact S.not_seven 2 [2, 3, 4, 2] [1, 3, 4, 2] [1, 2, 4, 2] [1, 2, 3, 2] (by decide +kernel)

theorem bad_F4_54 : BadF4 ⟨3, 0, [1, 1, 2, 2], [1, 2, 4, 2], [2, 3, 4, 2], [[0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_3 S
  have p0 := h1 0 (by decide)
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have u0 := h7 [0, 1, 0, 0] (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 h2
  omega

theorem bad_F4_55 : BadF4 ⟨3, 0, [1, 1, 2, 2], [1, 3, 4, 2], [2, 3, 4, 2], []⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_3 S
  have p0 := h1 0 (by decide)
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 h2
  omega

theorem bad_F4_56 : BadF4 ⟨3, 0, [1, 2, 2, 2], [1, 3, 4, 2], [2, 3, 4, 2], [[0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_F4_3 S
  have p0 := h1 0 (by decide)
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have u0 := h7 [0, 1, 0, 0] (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 h2
  omega

theorem bad_F4_small_0 : BadF4 ⟨0, 0, [1, 0, 0, 0], [1, 1, 1, 1], [1, 2, 4, 2], [[0, 0, 0, 1], [0, 0, 1, 0], [0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have u0 := h7 [0, 0, 0, 1] (by decide)
  have u1 := h7 [0, 0, 1, 0] (by decide)
  have u2 := h7 [0, 1, 0, 0] (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 u2
  have h3 : ∀ s : Fin 4, ([1, 0, 0, 0] : List ℕ).getD s 0 < ([1, 2, 4, 2] : List ℕ).getD s 0 → x s ≤ 2 * q := by
    rcases h23 with ⟨h, -⟩ | ⟨-, h⟩
    · exfalso; change 2 * q < x 0 at h; omega
    · exact h
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  omega

theorem bad_F4_small_1 : BadF4 ⟨0, 0, [1, 0, 0, 0], [1, 1, 1, 1], [1, 3, 4, 2], [[0, 0, 0, 1], [0, 0, 1, 0], [0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have u0 := h7 [0, 0, 0, 1] (by decide)
  have u1 := h7 [0, 0, 1, 0] (by decide)
  have u2 := h7 [0, 1, 0, 0] (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 u2
  have h3 : ∀ s : Fin 4, ([1, 0, 0, 0] : List ℕ).getD s 0 < ([1, 3, 4, 2] : List ℕ).getD s 0 → x s ≤ 2 * q := by
    rcases h23 with ⟨h, -⟩ | ⟨-, h⟩
    · exfalso; change 2 * q < x 0 at h; omega
    · exact h
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  omega

theorem bad_F4_small_2 : BadF4 ⟨0, 0, [1, 0, 0, 0], [1, 1, 2, 0], [1, 2, 4, 2], [[0, 0, 1, 0], [0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have u0 := h7 [0, 0, 1, 0] (by decide)
  have u1 := h7 [0, 1, 0, 0] (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1
  have h3 : ∀ s : Fin 4, ([1, 0, 0, 0] : List ℕ).getD s 0 < ([1, 2, 4, 2] : List ℕ).getD s 0 → x s ≤ 2 * q := by
    rcases h23 with ⟨h, -⟩ | ⟨-, h⟩
    · exfalso; change 2 * q < x 0 at h; omega
    · exact h
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  omega

theorem bad_F4_small_3 : BadF4 ⟨0, 0, [1, 0, 0, 0], [1, 1, 2, 0], [1, 3, 4, 2], [[0, 0, 1, 0], [0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have u0 := h7 [0, 0, 1, 0] (by decide)
  have u1 := h7 [0, 1, 0, 0] (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1
  have h3 : ∀ s : Fin 4, ([1, 0, 0, 0] : List ℕ).getD s 0 < ([1, 3, 4, 2] : List ℕ).getD s 0 → x s ≤ 2 * q := by
    rcases h23 with ⟨h, -⟩ | ⟨-, h⟩
    · exfalso; change 2 * q < x 0 at h; omega
    · exact h
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have hx : x = fun s => (![-8, 2, 2, 1] : Fin 4 → ℤ) s * ((5 ^ i : ℕ) : ℤ) := by
    rw [← hq]; funext s; fin_cases s <;> simp <;> omega
  rw [hx] at S
  exact S.not_below_even (by norm_num) [0, 1, 2, 2] ![0, 0, 1, -1] (by decide +kernel)

theorem bad_F4_small_4 : BadF4 ⟨0, 0, [1, 0, 0, 0], [1, 1, 2, 1], [1, 3, 4, 2], [[0, 0, 1, 0], [0, 0, 1, 1], [0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have u0 := h7 [0, 0, 1, 0] (by decide)
  have u1 := h7 [0, 0, 1, 1] (by decide)
  have u2 := h7 [0, 1, 0, 0] (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 u2
  have h3 : ∀ s : Fin 4, ([1, 0, 0, 0] : List ℕ).getD s 0 < ([1, 3, 4, 2] : List ℕ).getD s 0 → x s ≤ 2 * q := by
    rcases h23 with ⟨h, -⟩ | ⟨-, h⟩
    · exfalso; change 2 * q < x 0 at h; omega
    · exact h
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  omega

theorem bad_F4_small_5 : BadF4 ⟨0, 0, [1, 0, 0, 0], [1, 1, 2, 1], [1, 3, 4, 2], [[0, 0, 1, 0], [0, 0, 1, 1], [0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have u0 := h7 [0, 0, 1, 0] (by decide)
  have u1 := h7 [0, 0, 1, 1] (by decide)
  have u2 := h7 [0, 1, 0, 0] (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 u2
  have h3 : ∀ s : Fin 4, ([1, 0, 0, 0] : List ℕ).getD s 0 < ([1, 3, 4, 2] : List ℕ).getD s 0 → x s ≤ 2 * q := by
    rcases h23 with ⟨h, -⟩ | ⟨-, h⟩
    · exfalso; change 2 * q < x 0 at h; omega
    · exact h
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  omega

theorem bad_F4_small_6 : BadF4 ⟨0, 0, [1, 0, 0, 0], [1, 1, 2, 1], [1, 3, 4, 2], [[0, 0, 0, 1], [0, 0, 2, 0], [0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have u0 := h7 [0, 0, 0, 1] (by decide)
  have u1 := h7 [0, 0, 2, 0] (by decide)
  have u2 := h7 [0, 1, 0, 0] (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 u2
  have h3 : ∀ s : Fin 4, ([1, 0, 0, 0] : List ℕ).getD s 0 < ([1, 3, 4, 2] : List ℕ).getD s 0 → x s ≤ 2 * q := by
    rcases h23 with ⟨h, -⟩ | ⟨-, h⟩
    · exfalso; change 2 * q < x 0 at h; omega
    · exact h
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  omega

theorem bad_F4_small_7 : BadF4 ⟨0, 0, [1, 0, 0, 0], [1, 1, 2, 1], [1, 3, 4, 2], [[0, 0, 0, 1], [0, 0, 1, 0], [0, 1, 1, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have u0 := h7 [0, 0, 0, 1] (by decide)
  have u1 := h7 [0, 0, 1, 0] (by decide)
  have u2 := h7 [0, 1, 1, 0] (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 u2
  have h3 : ∀ s : Fin 4, ([1, 0, 0, 0] : List ℕ).getD s 0 < ([1, 3, 4, 2] : List ℕ).getD s 0 → x s ≤ 2 * q := by
    rcases h23 with ⟨h, -⟩ | ⟨-, h⟩
    · exfalso; change 2 * q < x 0 at h; omega
    · exact h
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  omega

theorem bad_F4_small_8 : BadF4 ⟨0, 0, [1, 0, 0, 0], [1, 1, 2, 1], [1, 3, 4, 2], [[0, 0, 0, 1], [0, 0, 1, 0], [0, 1, 1, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have u0 := h7 [0, 0, 0, 1] (by decide)
  have u1 := h7 [0, 0, 1, 0] (by decide)
  have u2 := h7 [0, 1, 1, 0] (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 u2
  have h3 : ∀ s : Fin 4, ([1, 0, 0, 0] : List ℕ).getD s 0 < ([1, 3, 4, 2] : List ℕ).getD s 0 → x s ≤ 2 * q := by
    rcases h23 with ⟨h, -⟩ | ⟨-, h⟩
    · exfalso; change 2 * q < x 0 at h; omega
    · exact h
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  omega

theorem bad_F4_small_9 : BadF4 ⟨0, 0, [1, 0, 0, 0], [1, 2, 2, 0], [1, 3, 4, 2], [[0, 0, 1, 0], [0, 1, 0, 0], [0, 1, 1, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have u0 := h7 [0, 0, 1, 0] (by decide)
  have u1 := h7 [0, 1, 0, 0] (by decide)
  have u2 := h7 [0, 1, 1, 0] (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 u2
  have h3 : ∀ s : Fin 4, ([1, 0, 0, 0] : List ℕ).getD s 0 < ([1, 3, 4, 2] : List ℕ).getD s 0 → x s ≤ 2 * q := by
    rcases h23 with ⟨h, -⟩ | ⟨-, h⟩
    · exfalso; change 2 * q < x 0 at h; omega
    · exact h
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  omega

theorem bad_F4_small_10 : BadF4 ⟨0, 0, [1, 0, 0, 0], [1, 2, 2, 0], [1, 3, 4, 2], [[0, 0, 2, 0], [0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have u0 := h7 [0, 0, 2, 0] (by decide)
  have u1 := h7 [0, 1, 0, 0] (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1
  have h3 : ∀ s : Fin 4, ([1, 0, 0, 0] : List ℕ).getD s 0 < ([1, 3, 4, 2] : List ℕ).getD s 0 → x s ≤ 2 * q := by
    rcases h23 with ⟨h, -⟩ | ⟨-, h⟩
    · exfalso; change 2 * q < x 0 at h; omega
    · exact h
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  omega

theorem bad_F4_small_11 : BadF4 ⟨0, 0, [1, 0, 0, 0], [1, 2, 2, 0], [1, 3, 4, 2], [[0, 0, 1, 0], [0, 1, 0, 0], [0, 1, 1, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have u0 := h7 [0, 0, 1, 0] (by decide)
  have u1 := h7 [0, 1, 0, 0] (by decide)
  have u2 := h7 [0, 1, 1, 0] (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 u2
  have h3 : ∀ s : Fin 4, ([1, 0, 0, 0] : List ℕ).getD s 0 < ([1, 3, 4, 2] : List ℕ).getD s 0 → x s ≤ 2 * q := by
    rcases h23 with ⟨h, -⟩ | ⟨-, h⟩
    · exfalso; change 2 * q < x 0 at h; omega
    · exact h
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  omega

theorem bad_F4_small_12 : BadF4 ⟨0, 0, [1, 1, 0, 0], [1, 1, 2, 1], [1, 3, 4, 2], [[0, 0, 0, 1], [0, 0, 1, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have u0 := h7 [0, 0, 0, 1] (by decide)
  have u1 := h7 [0, 0, 1, 0] (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1
  have h3 : ∀ s : Fin 4, ([1, 1, 0, 0] : List ℕ).getD s 0 < ([1, 3, 4, 2] : List ℕ).getD s 0 → x s ≤ 2 * q := by
    rcases h23 with ⟨h, -⟩ | ⟨-, h⟩
    · exfalso; change 2 * q < x 0 at h; omega
    · exact h
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  omega

theorem bad_F4_small_13 : BadF4 ⟨0, 0, [1, 1, 0, 0], [1, 1, 2, 1], [1, 3, 4, 2], [[0, 0, 0, 1], [0, 0, 1, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have u0 := h7 [0, 0, 0, 1] (by decide)
  have u1 := h7 [0, 0, 1, 0] (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1
  have h3 : ∀ s : Fin 4, ([1, 1, 0, 0] : List ℕ).getD s 0 < ([1, 3, 4, 2] : List ℕ).getD s 0 → x s ≤ 2 * q := by
    rcases h23 with ⟨h, -⟩ | ⟨-, h⟩
    · exfalso; change 2 * q < x 0 at h; omega
    · exact h
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  omega

theorem bad_F4_small_14 : BadF4 ⟨0, 0, [1, 1, 0, 0], [1, 2, 2, 0], [1, 3, 4, 2], [[0, 0, 1, 0], [0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  have s0 := sum_F4_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have u0 := h7 [0, 0, 1, 0] (by decide)
  have u1 := h7 [0, 1, 0, 0] (by decide)
  simp only [valN_F4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1
  have h3 : ∀ s : Fin 4, ([1, 1, 0, 0] : List ℕ).getD s 0 < ([1, 3, 4, 2] : List ℕ).getD s 0 → x s ≤ 2 * q := by
    rcases h23 with ⟨h, -⟩ | ⟨-, h⟩
    · exfalso; change 2 * q < x 0 at h; omega
    · exact h
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  omega

/-- **Type `F₄`, characteristic `5`**: the image of every homomorphism from `SL₂` to a simply connected group of type `F₄` is completely reducible. -/
theorem gcr_F4_five {k : Type u} [Field k] [IsAlgClosed k] [CharP k 5] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
    (hred : IsReductive k (Spec[k] A)) (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hT : IsMaxTorusIdeal k A I) (hsc : IsSimplyConnected I hred hT)
    (hty : IsOfDynkinType I hred hT .F4) (φ : A →ₐc[k] SLHopf k (Fin 2)) : GCR (kPointsPullHom (k := k) φ).range := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  by_contra hn
  obtain ⟨i, x, c, hc, S, h1, h4, h5, h6, h7⟩ := exists_sys (p := 5) cartF4 validF4 rootList_F4 rootGen_F4 heights_F4 full_F4 table_F4 hsc.isSemisimpleGroup hty (by decide) φ hn
  have hbad : ∀ c ∈ cfgsF4, BadF4 c := by
    unfold cfgsF4
    simp only [List.forall_mem_cons]
    exact ⟨bad_F4_0, bad_F4_1, bad_F4_2, bad_F4_3, bad_F4_4, bad_F4_5, bad_F4_6, bad_F4_7, bad_F4_8, bad_F4_9, bad_F4_10, bad_F4_11, bad_F4_12, bad_F4_13, bad_F4_14, bad_F4_15, bad_F4_16, bad_F4_17, bad_F4_18, bad_F4_19, bad_F4_20, bad_F4_21, bad_F4_22, bad_F4_23, bad_F4_24, bad_F4_25, bad_F4_26, bad_F4_27, bad_F4_28, bad_F4_29, bad_F4_30, bad_F4_31, bad_F4_32, bad_F4_33, bad_F4_34, bad_F4_35, bad_F4_36, bad_F4_37, bad_F4_38, bad_F4_39, bad_F4_40, bad_F4_41, bad_F4_42, bad_F4_43, bad_F4_44, bad_F4_45, bad_F4_46, bad_F4_47, bad_F4_48, bad_F4_49, bad_F4_50, bad_F4_51, bad_F4_52, bad_F4_53, bad_F4_54, bad_F4_55, bad_F4_56, fun _ h => absurd h List.not_mem_nil⟩
  have hbad' : ∀ c ∈ cfgsF4', BadF4 c ∧ c.g = c.j := by
    unfold cfgsF4'
    simp only [List.forall_mem_cons]
    exact ⟨⟨bad_F4_small_0, trivial⟩, ⟨bad_F4_small_1, trivial⟩, ⟨bad_F4_small_2, trivial⟩, ⟨bad_F4_small_3, trivial⟩, ⟨bad_F4_small_4, trivial⟩, ⟨bad_F4_small_5, trivial⟩, ⟨bad_F4_small_6, trivial⟩, ⟨bad_F4_small_7, trivial⟩, ⟨bad_F4_small_8, trivial⟩, ⟨bad_F4_small_9, trivial⟩, ⟨bad_F4_small_10, trivial⟩, ⟨bad_F4_small_11, trivial⟩, ⟨bad_F4_small_12, trivial⟩, ⟨bad_F4_small_13, trivial⟩, ⟨bad_F4_small_14, trivial⟩, fun _ h => absurd h List.not_mem_nil⟩
  have hodd : (((5 : ℕ) ^ i : ℕ) : ℤ) % 2 = 1 := by exact_mod_cast Nat.odd_iff.1 (Odd.pow (by decide : Odd 5))
  have key : BadF4 c → ((2 * (((5 : ℕ) ^ i : ℕ) : ℤ) < x c.g ∧ ∀ s : Fin 4, c.l₀.getD s 0 < c.l₁.getD s 0 → x s ≤ 2 * (((5 : ℕ) ^ i : ℕ) : ℤ)) ∨
      c.g = c.j ∧ ∀ s : Fin 4, c.l₀.getD s 0 < c.l₂.getD s 0 → x s ≤ 2 * (((5 : ℕ) ^ i : ℕ) : ℤ)) → False := fun hb h23 =>
    hb i x _ rfl (by exact_mod_cast pow_pos (by norm_num) i) hodd S h1 h23 (h4.trans (by norm_num)) (h5.trans (congrArg (valN x c.l₀ + ·) (by norm_num)))
      (h6.trans (congrArg (valN x c.l₁ + ·) (by norm_num))) h7
  rcases hc with ⟨hc, h2, h3⟩ | ⟨hc, h3⟩
  · exact key (hbad c hc) (.inl ⟨h2, h3⟩)
  · exact key (hbad' c hc).1 (.inr ⟨(hbad' c hc).2, h3⟩)

/-- The same as a statement about all simply connected groups of this type. -/
theorem serreA1_F4_five (k : Type u) [Field k] [IsAlgClosed k] [CharP k 5] : SerreBound.SerreA1 k .F4 :=
  fun _ _ _ _ _ hred I _ _ hT hsc hty φ => gcr_F4_five hred I hT hsc hty φ

end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
