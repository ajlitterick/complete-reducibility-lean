/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.E8Thirteen.Base

/-!
# Type `E₈` in characteristic `13`: the states at the end of the chains, part 1
-/

set_option maxRecDepth 1000000
set_option linter.style.longLine false

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1

open IntVector SerreBound

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 4000000

attribute [local instance] fact_thirteen

theorem bad13_0_0 : Bad13 0 1 [1, 1, 1, 1, 0, 0, 0, 0] 43695 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 3, 2, 2, 2, 2, 2, 2], []) by decide +kernel)
  have s0 := sum13_0 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have k7 : x 7 = 2 * q := hk 7 (by decide)
  have p7 := h.nonneg 7 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![-66, 38, 2, 2, 2, 2, 2, 2] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -66 * q + 0 * 0 by omega) (show x 1 = 38 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 2 * q + 0 * 0 by omega) (show x 7 = 2 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 0 1 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact h.not_jump H hl hg hg₂ (by decide +kernel)

theorem bad13_0_1 : Bad13 0 1 [1, 1, 1, 1, 0, 0, 0, 0] 43663 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 3, 0, 2, 2, 2, 2, 2], []) by decide +kernel)
  have s0 := sum13_0 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 0 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have k7 : x 7 = 2 * q := hk 7 (by decide)
  have p7 := h.nonneg 7 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![-70, 44, 0, 2, 2, 2, 2, 2] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -70 * q + 0 * 0 by omega) (show x 1 = 44 * q + 0 * 0 by omega) (show x 2 = 0 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 2 * q + 0 * 0 by omega) (show x 7 = 2 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 0 1 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact h.not_jump H hl hg hg₂ (by decide +kernel)

theorem bad13_0_2 : Bad13 0 1 [1, 1, 1, 1, 0, 0, 0, 0] 10927 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 3, 2, 2, 2, 2, 2, 0], []) by decide +kernel)
  have s0 := sum13_0 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have k7 : x 7 = 0 * q := hk 7 (by decide)
  have p7 := h.nonneg 7 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![-70, 42, 2, 2, 2, 2, 2, 0] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -70 * q + 0 * 0 by omega) (show x 1 = 42 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 2 * q + 0 * 0 by omega) (show x 7 = 0 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 0 1 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact h.not_jump H hl hg hg₂ (by decide +kernel)

theorem bad13_0_3 : Bad13 0 1 [1, 1, 1, 1, 0, 0, 0, 0] 137443207871 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 3, 3, 2, 2, 2, 2, 3], [[0, 0, 1, 0, 0, 0, 0, 1]]) by decide +kernel)
  have s0 := sum13_0 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have p1 := h.nonneg 1 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have p7 := h.nonneg 7 (by decide)
  have r0 := hr [0, 0, 1, 0, 0, 0, 0, 1] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0
  obtain ⟨w, hw⟩ : ∃ w, x 7 = 1 * w + 0 * q := ⟨(x 7 - 0 * q) / 1, by omega⟩
  rw [show ((13 - 1 : ℕ) : ℤ) = 12 from rfl] at f0
  have e0 : x 0 = 0 * w + -70 * q := mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 80 * f0 + 80 * k3 + 128 * k4 + 96 * k5 + 64 * k6 + 32 * r0)
  have e1 : x 1 = 1 * w + 42 * q := mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-64) * f0 + (-96) * k3 + (-128) * k4 + (-96) * k5 + (-64) * k6 + (-48) * r0 + 16 * hw)
  have e2 : x 2 = -1 * w + 2 * q := by linear_combination r0 + (-1) * hw
  have e3 : x 3 = 0 * w + 2 * q := by linear_combination k3
  have e4 : x 4 = 0 * w + 2 * q := by linear_combination k4
  have e5 : x 5 = 0 * w + 2 * q := by linear_combination k5
  have e6 : x 6 = 0 * w + 2 * q := by linear_combination k6
  have e7 : x 7 = 1 * w + 0 * q := by linear_combination hw
  clear s0 f0 k3 k4 k5 k6 r0 hw
  have hw2 : w = 0 * q ∨ (0 * q < w ∧ w < 1 * q) ∨ w = 1 * q ∨ (1 * q < w ∧ w < 2 * q) ∨ w = 2 * q := by omega
  rcases hw2 with hw2 | hw2 | hw2 | hw2 | hw2
  · have hx := eq_affine (z := 0) (![-70, 42, 2, 2, 2, 2, 2, 0] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -70 * q + 0 * 0 by omega) (show x 1 = 42 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 2 * q + 0 * 0 by omega) (show x 7 = 0 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 0 1 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - 0 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = 0 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![-70, 42, 2, 2, 2, 2, 2, 0] : Fin 8 → ℤ) (![0, 1, -1, 0, 0, 0, 0, 1] : Fin 8 → ℤ) (show x 0 = -70 * q + 0 * z by omega) (show x 1 = 42 * q + 1 * z by omega) (show x 2 = 2 * q + -1 * z by omega) (show x 3 = 2 * q + 0 * z by omega) (show x 4 = 2 * q + 0 * z by omega) (show x 5 = 2 * q + 0 * z by omega) (show x 6 = 2 * q + 0 * z by omega) (show x 7 = 0 * q + 1 * z by omega)
    have H : Hyp 13 i 8 0 1 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)
  · have hx := eq_affine (z := 0) (![-70, 43, 1, 2, 2, 2, 2, 1] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -70 * q + 0 * 0 by omega) (show x 1 = 43 * q + 0 * 0 by omega) (show x 2 = 1 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 2 * q + 0 * 0 by omega) (show x 7 = 1 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 0 1 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - 1 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = 1 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![-70, 43, 1, 2, 2, 2, 2, 1] : Fin 8 → ℤ) (![0, 1, -1, 0, 0, 0, 0, 1] : Fin 8 → ℤ) (show x 0 = -70 * q + 0 * z by omega) (show x 1 = 43 * q + 1 * z by omega) (show x 2 = 1 * q + -1 * z by omega) (show x 3 = 2 * q + 0 * z by omega) (show x 4 = 2 * q + 0 * z by omega) (show x 5 = 2 * q + 0 * z by omega) (show x 6 = 2 * q + 0 * z by omega) (show x 7 = 1 * q + 1 * z by omega)
    have H : Hyp 13 i 8 0 1 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)
  · have hx := eq_affine (z := 0) (![-70, 44, 0, 2, 2, 2, 2, 2] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -70 * q + 0 * 0 by omega) (show x 1 = 44 * q + 0 * 0 by omega) (show x 2 = 0 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 2 * q + 0 * 0 by omega) (show x 7 = 2 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 0 1 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)

theorem bad13_0_4 : Bad13 0 1 [1, 1, 1, 1, 1, 0, 0, 0] 43695 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 3, 2, 2, 2, 2, 2, 2], []) by decide +kernel)
  have s0 := sum13_0 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have k7 : x 7 = 2 * q := hk 7 (by decide)
  have p7 := h.nonneg 7 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![-76, 46, 2, 2, 2, 2, 2, 2] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -76 * q + 0 * 0 by omega) (show x 1 = 46 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 2 * q + 0 * 0 by omega) (show x 7 = 2 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 0 1 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact h.not_jump H hl hg hg₂ (by decide +kernel)

theorem bad13_1_0 : Bad13 0 2 [1, 1, 2, 2, 1, 0, 0, 0] 43707 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 2, 3, 2, 2, 2, 2, 2], []) by decide +kernel)
  have s0 := sum13_0 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have k7 : x 7 = 2 * q := hk 7 (by decide)
  have p7 := h.nonneg 7 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  omega

theorem bad13_1_1 : Bad13 0 2 [1, 1, 2, 2, 1, 0, 0, 0] 43699 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 0, 3, 2, 2, 2, 2, 2], []) by decide +kernel)
  have s0 := sum13_0 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k1 : x 1 = 0 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have k7 : x 7 = 2 * q := hk 7 (by decide)
  have p7 := h.nonneg 7 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  omega

theorem bad13_1_2 : Bad13 0 2 [1, 1, 2, 2, 1, 0, 0, 0] 10939 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 2, 3, 2, 2, 2, 2, 0], []) by decide +kernel)
  have s0 := sum13_0 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have k7 : x 7 = 0 * q := hk 7 (by decide)
  have p7 := h.nonneg 7 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  omega

theorem bad13_1_3 : Bad13 0 2 [1, 1, 2, 2, 1, 0, 0, 0] 137439537855 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 3, 3, 2, 2, 2, 2, 3], [[0, 1, 0, 0, 0, 0, 0, 1]]) by decide +kernel)
  have s0 := sum13_0 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have p1 := h.nonneg 1 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have p7 := h.nonneg 7 (by decide)
  have r0 := hr [0, 1, 0, 0, 0, 0, 0, 1] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0
  omega

theorem bad13_1_4 : Bad13 0 2 [1, 1, 2, 2, 1, 1, 0, 0] 43707 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 2, 3, 2, 2, 2, 2, 2], []) by decide +kernel)
  have s0 := sum13_0 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have k7 : x 7 = 2 * q := hk 7 (by decide)
  have p7 := h.nonneg 7 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  omega

theorem bad13_2_0 : Bad13 0 6 [1, 0, 1, 1, 1, 1, 1, 0] 47787 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 2, 2, 2, 2, 2, 3, 2], []) by decide +kernel)
  have s0 := sum13_0 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have k7 : x 7 = 2 * q := hk 7 (by decide)
  have p7 := h.nonneg 7 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  omega

theorem bad13_3_0 : Bad13 0 7 [1, 0, 0, 0, 0, 0, 0, 0] 60075 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 2, 2, 2, 2, 2, 2, 3], []) by decide +kernel)
  have s0 := sum13_0 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have p7 := h.nonneg 7 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![-24, 2, 2, 2, 2, 2, 2, 8] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 2 * q + 0 * 0 by omega) (show x 7 = 8 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 2 (0) (-18) 1 (by decide +kernel)

theorem bad13_3_1 : Bad13 0 7 [1, 0, 0, 0, 0, 0, 0, 0] 60067 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 0, 2, 2, 2, 2, 2, 3], []) by decide +kernel)
  have s0 := sum13_0 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k1 : x 1 = 0 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have p7 := h.nonneg 7 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![-24, 0, 2, 2, 2, 2, 2, 13] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * 0 by omega) (show x 1 = 0 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 2 * q + 0 * 0 by omega) (show x 7 = 13 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact h.not_jump H hl hg hg₂ (by decide +kernel)

theorem bad13_3_2 : Bad13 0 7 [1, 0, 0, 0, 0, 0, 0, 0] 51883 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 2, 2, 2, 2, 2, 0, 3], []) by decide +kernel)
  have s0 := sum13_0 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have k6 : x 6 = 0 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have p7 := h.nonneg 7 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![-24, 2, 2, 2, 2, 2, 0, 12] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 0 * q + 0 * 0 by omega) (show x 7 = 12 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 2 (0) (-20) 1 (by decide +kernel)

theorem bad13_3_3 : Bad13 0 7 [1, 0, 0, 0, 0, 0, 0, 0] 17180457647 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 3, 2, 2, 2, 2, 3, 3], [[0, 1, 0, 0, 0, 0, 1, 0]]) by decide +kernel)
  have s0 := sum13_0 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have p7 := h.nonneg 7 (by decide)
  have r0 := hr [0, 1, 0, 0, 0, 0, 1, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0
  obtain ⟨w, hw⟩ : ∃ w, x 7 = 1 * w + 0 * q := ⟨(x 7 - 0 * q) / 1, by omega⟩
  rw [show ((13 - 1 : ℕ) : ℤ) = 12 from rfl] at f0
  have e0 : x 0 = 0 * w + -24 * q := by linear_combination f0
  have e1 : x 1 = -2 * w + 26 * q := mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-64) * f0 + (-112) * k2 + (-160) * k3 + (-128) * k4 + (-96) * k5 + (-64) * r0 + (-32) * hw)
  have e2 : x 2 = 0 * w + 2 * q := by linear_combination k2
  have e3 : x 3 = 0 * w + 2 * q := by linear_combination k3
  have e4 : x 4 = 0 * w + 2 * q := by linear_combination k4
  have e5 : x 5 = 0 * w + 2 * q := by linear_combination k5
  have e6 : x 6 = 2 * w + -24 * q := mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 64 * f0 + 112 * k2 + 160 * k3 + 128 * k4 + 96 * k5 + 80 * r0 + 32 * hw)
  have e7 : x 7 = 1 * w + 0 * q := by linear_combination hw
  clear s0 f0 k2 k3 k4 k5 r0 hw
  have hw2 : w = 12 * q ∨ (12 * q < w ∧ w < 13 * q) ∨ w = 13 * q := by omega
  rcases hw2 with hw2 | hw2 | hw2
  · have hx := eq_affine (z := 0) (![-24, 2, 2, 2, 2, 2, 0, 12] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 0 * q + 0 * 0 by omega) (show x 7 = 12 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 2 (0) (-20) 1 (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - 12 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = 12 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![-24, 2, 2, 2, 2, 2, 0, 12] : Fin 8 → ℤ) (![0, -2, 0, 0, 0, 0, 2, 1] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * z by omega) (show x 1 = 2 * q + -2 * z by omega) (show x 2 = 2 * q + 0 * z by omega) (show x 3 = 2 * q + 0 * z by omega) (show x 4 = 2 * q + 0 * z by omega) (show x 5 = 2 * q + 0 * z by omega) (show x 6 = 0 * q + 2 * z by omega) (show x 7 = 12 * q + 1 * z by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)
  · have hx := eq_affine (z := 0) (![-24, 0, 2, 2, 2, 2, 2, 13] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * 0 by omega) (show x 1 = 0 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 2 * q + 0 * 0 by omega) (show x 7 = 13 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)

theorem bad13_3_4 : Bad13 0 7 [1, 0, 0, 0, 0, 0, 0, 0] 60043 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 2, 0, 2, 2, 2, 2, 3], []) by decide +kernel)
  have s0 := sum13_0 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 0 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have p7 := h.nonneg 7 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![-24, 2, 0, 2, 2, 2, 2, 15] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 0 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 2 * q + 0 * 0 by omega) (show x 7 = 15 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact h.not_jump H hl hg hg₂ (by decide +kernel)

theorem bad13_3_5 : Bad13 0 7 [1, 0, 0, 0, 0, 0, 0, 0] 58027 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 2, 2, 2, 2, 0, 2, 3], []) by decide +kernel)
  have s0 := sum13_0 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 0 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have p7 := h.nonneg 7 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![-24, 2, 2, 2, 2, 0, 2, 14] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 0 * q + 0 * 0 by omega) (show x 6 = 2 * q + 0 * 0 by omega) (show x 7 = 14 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 2 (0) (-22) 1 (by decide +kernel)

theorem bad13_3_6 : Bad13 0 7 [1, 0, 0, 0, 0, 0, 0, 0] 2148069039 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 3, 2, 2, 2, 3, 2, 3], [[0, 1, 0, 0, 0, 1, 0, 0]]) by decide +kernel)
  have s0 := sum13_0 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have p7 := h.nonneg 7 (by decide)
  have r0 := hr [0, 1, 0, 0, 0, 1, 0, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0
  obtain ⟨w, hw⟩ : ∃ w, x 7 = 1 * w + 0 * q := ⟨(x 7 - 0 * q) / 1, by omega⟩
  rw [show ((13 - 1 : ℕ) : ℤ) = 12 from rfl] at f0
  have e0 : x 0 = 0 * w + -24 * q := by linear_combination f0
  have e1 : x 1 = 2 * w + -26 * q := mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 64 * f0 + 112 * k2 + 160 * k3 + 128 * k4 + 64 * k6 + 96 * r0 + 32 * hw)
  have e2 : x 2 = 0 * w + 2 * q := by linear_combination k2
  have e3 : x 3 = 0 * w + 2 * q := by linear_combination k3
  have e4 : x 4 = 0 * w + 2 * q := by linear_combination k4
  have e5 : x 5 = -2 * w + 28 * q := mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-64) * f0 + (-112) * k2 + (-160) * k3 + (-128) * k4 + (-64) * k6 + (-80) * r0 + (-32) * hw)
  have e6 : x 6 = 0 * w + 2 * q := by linear_combination k6
  have e7 : x 7 = 1 * w + 0 * q := by linear_combination hw
  clear s0 f0 k2 k3 k4 k6 r0 hw
  have hw2 : w = 13 * q ∨ (13 * q < w ∧ w < 14 * q) ∨ w = 14 * q := by omega
  rcases hw2 with hw2 | hw2 | hw2
  · have hx := eq_affine (z := 0) (![-24, 0, 2, 2, 2, 2, 2, 13] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * 0 by omega) (show x 1 = 0 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 2 * q + 0 * 0 by omega) (show x 7 = 13 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - 13 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = 13 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![-24, 0, 2, 2, 2, 2, 2, 13] : Fin 8 → ℤ) (![0, 2, 0, 0, 0, -2, 0, 1] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * z by omega) (show x 1 = 0 * q + 2 * z by omega) (show x 2 = 2 * q + 0 * z by omega) (show x 3 = 2 * q + 0 * z by omega) (show x 4 = 2 * q + 0 * z by omega) (show x 5 = 2 * q + -2 * z by omega) (show x 6 = 2 * q + 0 * z by omega) (show x 7 = 13 * q + 1 * z by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)
  · have hx := eq_affine (z := 0) (![-24, 2, 2, 2, 2, 0, 2, 14] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 0 * q + 0 * 0 by omega) (show x 6 = 2 * q + 0 * 0 by omega) (show x 7 = 14 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 2 (0) (-22) 1 (by decide +kernel)

theorem bad13_3_7 : Bad13 0 7 [1, 0, 0, 0, 0, 0, 0, 0] 59563 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 2, 2, 2, 0, 2, 2, 3], []) by decide +kernel)
  have s0 := sum13_0 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 0 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have p7 := h.nonneg 7 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![-24, 2, 2, 2, 0, 2, 2, 16] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 0 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 2 * q + 0 * 0 by omega) (show x 7 = 16 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 2 (0) (-24) 1 (by decide +kernel)

theorem bad13_3_8 : Bad13 0 7 [1, 0, 0, 0, 0, 0, 0, 0] 51875 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 0, 2, 2, 2, 2, 0, 3], []) by decide +kernel)
  have s0 := sum13_0 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k1 : x 1 = 0 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have k6 : x 6 = 0 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have p7 := h.nonneg 7 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![-24, 0, 2, 2, 2, 2, 0, 17] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * 0 by omega) (show x 1 = 0 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 0 * q + 0 * 0 by omega) (show x 7 = 17 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact h.not_jump H hl hg hg₂ (by decide +kernel)

theorem bad13_3_9 : Bad13 0 7 [1, 0, 0, 0, 0, 0, 0, 0] 292733976048106415 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 3, 2, 2, 3, 2, 3, 3], [[0, 1, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 1, 0]]) by decide +kernel)
  have s0 := sum13_0 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have p7 := h.nonneg 7 (by decide)
  have r0 := hr [0, 1, 0, 0, 1, 0, 0, 0] (by decide) rfl
  have r1 := hr [0, 0, 0, 0, 1, 0, 1, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0 r1
  obtain ⟨w, hw⟩ : ∃ w, x 7 = 1 * w + 0 * q := ⟨(x 7 - 0 * q) / 1, by omega⟩
  rw [show ((13 - 1 : ℕ) : ℤ) = 12 from rfl] at f0
  have e0 : x 0 = 0 * w + -24 * q := by linear_combination f0
  have e1 : x 1 = -2 * w + 34 * q := mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-64) * f0 + (-112) * k2 + (-160) * k3 + (-96) * k5 + (-64) * r0 + (-64) * r1 + (-32) * hw)
  have e2 : x 2 = 0 * w + 2 * q := by linear_combination k2
  have e3 : x 3 = 0 * w + 2 * q := by linear_combination k3
  have e4 : x 4 = 2 * w + -32 * q := mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 64 * f0 + 112 * k2 + 160 * k3 + 96 * k5 + 80 * r0 + 64 * r1 + 32 * hw)
  have e5 : x 5 = 0 * w + 2 * q := by linear_combination k5
  have e6 : x 6 = -2 * w + 34 * q := mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-64) * f0 + (-112) * k2 + (-160) * k3 + (-96) * k5 + (-80) * r0 + (-48) * r1 + (-32) * hw)
  have e7 : x 7 = 1 * w + 0 * q := by linear_combination hw
  clear s0 f0 k2 k3 k5 r0 r1 hw
  have hw2 : w = 16 * q ∨ (16 * q < w ∧ w < 17 * q) ∨ w = 17 * q := by omega
  rcases hw2 with hw2 | hw2 | hw2
  · have hx := eq_affine (z := 0) (![-24, 2, 2, 2, 0, 2, 2, 16] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 0 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 2 * q + 0 * 0 by omega) (show x 7 = 16 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 2 (0) (-24) 1 (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - 16 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = 16 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![-24, 2, 2, 2, 0, 2, 2, 16] : Fin 8 → ℤ) (![0, -2, 0, 0, 2, 0, -2, 1] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * z by omega) (show x 1 = 2 * q + -2 * z by omega) (show x 2 = 2 * q + 0 * z by omega) (show x 3 = 2 * q + 0 * z by omega) (show x 4 = 0 * q + 2 * z by omega) (show x 5 = 2 * q + 0 * z by omega) (show x 6 = 2 * q + -2 * z by omega) (show x 7 = 16 * q + 1 * z by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)
  · have hx := eq_affine (z := 0) (![-24, 0, 2, 2, 2, 2, 0, 17] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * 0 by omega) (show x 1 = 0 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 0 * q + 0 * 0 by omega) (show x 7 = 17 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)

theorem bad13_3_10 : Bad13 0 7 [1, 0, 0, 0, 0, 0, 0, 0] 49835 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 2, 2, 2, 2, 0, 0, 3], []) by decide +kernel)
  have s0 := sum13_0 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 0 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have k6 : x 6 = 0 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have p7 := h.nonneg 7 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![-24, 2, 2, 2, 2, 0, 0, 18] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 0 * q + 0 * 0 by omega) (show x 6 = 0 * q + 0 * 0 by omega) (show x 7 = 18 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 2 (0) (-24) 1 (by decide +kernel)

theorem bad13_3_11 : Bad13 0 7 [1, 0, 0, 0, 0, 0, 0, 0] 292733978195066795 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 2, 2, 2, 3, 3, 3, 3], [[0, 0, 0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 1, 0, 1, 0]]) by decide +kernel)
  have s0 := sum13_0 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have p7 := h.nonneg 7 (by decide)
  have r0 := hr [0, 0, 0, 0, 1, 1, 0, 0] (by decide) rfl
  have r1 := hr [0, 0, 0, 0, 1, 0, 1, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0 r1
  obtain ⟨w, hw⟩ : ∃ w, x 7 = 1 * w + 0 * q := ⟨(x 7 - 0 * q) / 1, by omega⟩
  rw [show ((13 - 1 : ℕ) : ℤ) = 12 from rfl] at f0
  have e0 : x 0 = 0 * w + -24 * q := by linear_combination f0
  have e1 : x 1 = 0 * w + 2 * q := by linear_combination k1
  have e2 : x 2 = 0 * w + 2 * q := by linear_combination k2
  have e3 : x 3 = 0 * w + 2 * q := by linear_combination k3
  have e4 : x 4 = 1 * w + -16 * q := mul_left_cancel₀ (show (32 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 64 * f0 + 80 * k1 + 112 * k2 + 160 * k3 + 96 * r0 + 64 * r1 + 32 * hw)
  have e5 : x 5 = -1 * w + 18 * q := mul_left_cancel₀ (show (32 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-64) * f0 + (-80) * k1 + (-112) * k2 + (-160) * k3 + (-64) * r0 + (-64) * r1 + (-32) * hw)
  have e6 : x 6 = -1 * w + 18 * q := mul_left_cancel₀ (show (32 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-64) * f0 + (-80) * k1 + (-112) * k2 + (-160) * k3 + (-96) * r0 + (-32) * r1 + (-32) * hw)
  have e7 : x 7 = 1 * w + 0 * q := by linear_combination hw
  clear s0 f0 k1 k2 k3 r0 r1 hw
  have hw2 : w = 16 * q ∨ (16 * q < w ∧ w < 17 * q) ∨ w = 17 * q ∨ (17 * q < w ∧ w < 18 * q) ∨ w = 18 * q := by omega
  rcases hw2 with hw2 | hw2 | hw2 | hw2 | hw2
  · have hx := eq_affine (z := 0) (![-24, 2, 2, 2, 0, 2, 2, 16] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 0 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 2 * q + 0 * 0 by omega) (show x 7 = 16 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 2 (0) (-24) 1 (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - 16 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = 16 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![-24, 2, 2, 2, 0, 2, 2, 16] : Fin 8 → ℤ) (![0, 0, 0, 0, 1, -1, -1, 1] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * z by omega) (show x 1 = 2 * q + 0 * z by omega) (show x 2 = 2 * q + 0 * z by omega) (show x 3 = 2 * q + 0 * z by omega) (show x 4 = 0 * q + 1 * z by omega) (show x 5 = 2 * q + -1 * z by omega) (show x 6 = 2 * q + -1 * z by omega) (show x 7 = 16 * q + 1 * z by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact T.not_up H 2 (1) (-24) 1 (by decide +kernel)
  · have hx := eq_affine (z := 0) (![-24, 2, 2, 2, 1, 1, 1, 17] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 1 * q + 0 * 0 by omega) (show x 5 = 1 * q + 0 * 0 by omega) (show x 6 = 1 * q + 0 * 0 by omega) (show x 7 = 17 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 2 (0) (-24) 1 (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - 17 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = 17 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![-24, 2, 2, 2, 1, 1, 1, 17] : Fin 8 → ℤ) (![0, 0, 0, 0, 1, -1, -1, 1] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * z by omega) (show x 1 = 2 * q + 0 * z by omega) (show x 2 = 2 * q + 0 * z by omega) (show x 3 = 2 * q + 0 * z by omega) (show x 4 = 1 * q + 1 * z by omega) (show x 5 = 1 * q + -1 * z by omega) (show x 6 = 1 * q + -1 * z by omega) (show x 7 = 17 * q + 1 * z by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact T.not_up H 2 (1) (-24) 1 (by decide +kernel)
  · have hx := eq_affine (z := 0) (![-24, 2, 2, 2, 2, 0, 0, 18] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 0 * q + 0 * 0 by omega) (show x 6 = 0 * q + 0 * 0 by omega) (show x 7 = 18 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 2 (0) (-24) 1 (by decide +kernel)

theorem bad13_3_12 : Bad13 0 7 [1, 0, 0, 0, 0, 0, 0, 0] 51851 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 2, 0, 2, 2, 2, 0, 3], []) by decide +kernel)
  have s0 := sum13_0 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 0 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have k6 : x 6 = 0 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have p7 := h.nonneg 7 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![-24, 2, 0, 2, 2, 2, 0, 19] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 0 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 0 * q + 0 * 0 by omega) (show x 7 = 19 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact h.not_jump H hl hg hg₂ (by decide +kernel)

theorem bad13_3_13 : Bad13 0 7 [1, 0, 0, 0, 0, 0, 0, 0] 2148060847 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 3, 2, 2, 2, 3, 0, 3], [[0, 1, 0, 0, 0, 1, 0, 0]]) by decide +kernel)
  have s0 := sum13_0 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have k6 : x 6 = 0 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have p7 := h.nonneg 7 (by decide)
  have r0 := hr [0, 1, 0, 0, 0, 1, 0, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0
  obtain ⟨w, hw⟩ : ∃ w, x 7 = 1 * w + 0 * q := ⟨(x 7 - 0 * q) / 1, by omega⟩
  rw [show ((13 - 1 : ℕ) : ℤ) = 12 from rfl] at f0
  have e0 : x 0 = 0 * w + -24 * q := by linear_combination f0
  have e1 : x 1 = 2 * w + -34 * q := mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 64 * f0 + 112 * k2 + 160 * k3 + 128 * k4 + 64 * k6 + 96 * r0 + 32 * hw)
  have e2 : x 2 = 0 * w + 2 * q := by linear_combination k2
  have e3 : x 3 = 0 * w + 2 * q := by linear_combination k3
  have e4 : x 4 = 0 * w + 2 * q := by linear_combination k4
  have e5 : x 5 = -2 * w + 36 * q := mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-64) * f0 + (-112) * k2 + (-160) * k3 + (-128) * k4 + (-64) * k6 + (-80) * r0 + (-32) * hw)
  have e6 : x 6 = 0 * w + 0 * q := by linear_combination k6
  have e7 : x 7 = 1 * w + 0 * q := by linear_combination hw
  clear s0 f0 k2 k3 k4 k6 r0 hw
  have hw2 : w = 17 * q ∨ (17 * q < w ∧ w < 18 * q) ∨ w = 18 * q := by omega
  rcases hw2 with hw2 | hw2 | hw2
  · have hx := eq_affine (z := 0) (![-24, 0, 2, 2, 2, 2, 0, 17] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * 0 by omega) (show x 1 = 0 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 0 * q + 0 * 0 by omega) (show x 7 = 17 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - 17 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = 17 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![-24, 0, 2, 2, 2, 2, 0, 17] : Fin 8 → ℤ) (![0, 2, 0, 0, 0, -2, 0, 1] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * z by omega) (show x 1 = 0 * q + 2 * z by omega) (show x 2 = 2 * q + 0 * z by omega) (show x 3 = 2 * q + 0 * z by omega) (show x 4 = 2 * q + 0 * z by omega) (show x 5 = 2 * q + -2 * z by omega) (show x 6 = 0 * q + 0 * z by omega) (show x 7 = 17 * q + 1 * z by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)
  · have hx := eq_affine (z := 0) (![-24, 2, 2, 2, 2, 0, 0, 18] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 0 * q + 0 * 0 by omega) (show x 6 = 0 * q + 0 * 0 by omega) (show x 7 = 18 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 2 (0) (-24) 1 (by decide +kernel)

theorem bad13_3_14 : Bad13 0 7 [1, 0, 0, 0, 0, 0, 0, 0] 324267971411771055 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 3, 2, 2, 2, 3, 3, 3], [[0, 1, 0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 1, 1, 0]]) by decide +kernel)
  have s0 := sum13_0 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have p7 := h.nonneg 7 (by decide)
  have r0 := hr [0, 1, 0, 0, 0, 1, 0, 0] (by decide) rfl
  have r1 := hr [0, 1, 0, 0, 0, 1, 1, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0 r1
  obtain ⟨w, hw⟩ : ∃ w, x 7 = 1 * w + 0 * q := ⟨(x 7 - 0 * q) / 1, by omega⟩
  rw [show ((13 - 1 : ℕ) : ℤ) = 12 from rfl] at f0
  have e0 : x 0 = 0 * w + -24 * q := by linear_combination f0
  have e1 : x 1 = 2 * w + -34 * q := mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 64 * f0 + 112 * k2 + 160 * k3 + 128 * k4 + 32 * r0 + 64 * r1 + 32 * hw)
  have e2 : x 2 = 0 * w + 2 * q := by linear_combination k2
  have e3 : x 3 = 0 * w + 2 * q := by linear_combination k3
  have e4 : x 4 = 0 * w + 2 * q := by linear_combination k4
  have e5 : x 5 = -2 * w + 36 * q := mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-64) * f0 + (-112) * k2 + (-160) * k3 + (-128) * k4 + (-16) * r0 + (-64) * r1 + (-32) * hw)
  have e6 : x 6 = 0 * w + 0 * q := by linear_combination (-1) * r0 + r1
  have e7 : x 7 = 1 * w + 0 * q := by linear_combination hw
  clear s0 f0 k2 k3 k4 r0 r1 hw
  have hw2 : w = 17 * q ∨ (17 * q < w ∧ w < 18 * q) ∨ w = 18 * q := by omega
  rcases hw2 with hw2 | hw2 | hw2
  · have hx := eq_affine (z := 0) (![-24, 0, 2, 2, 2, 2, 0, 17] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * 0 by omega) (show x 1 = 0 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 0 * q + 0 * 0 by omega) (show x 7 = 17 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - 17 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = 17 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![-24, 0, 2, 2, 2, 2, 0, 17] : Fin 8 → ℤ) (![0, 2, 0, 0, 0, -2, 0, 1] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * z by omega) (show x 1 = 0 * q + 2 * z by omega) (show x 2 = 2 * q + 0 * z by omega) (show x 3 = 2 * q + 0 * z by omega) (show x 4 = 2 * q + 0 * z by omega) (show x 5 = 2 * q + -2 * z by omega) (show x 6 = 0 * q + 0 * z by omega) (show x 7 = 17 * q + 1 * z by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)
  · have hx := eq_affine (z := 0) (![-24, 2, 2, 2, 2, 0, 0, 18] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 0 * q + 0 * 0 by omega) (show x 6 = 0 * q + 0 * 0 by omega) (show x 7 = 18 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 2 (0) (-24) 1 (by decide +kernel)

theorem bad13_3_15 : Bad13 0 7 [1, 0, 0, 0, 0, 0, 0, 0] 59947 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 2, 2, 0, 2, 2, 2, 3], []) by decide +kernel)
  have s0 := sum13_0 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 0 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have p7 := h.nonneg 7 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_scaled hq (![-24, 2, 2, 0, 2, 2, 2, 18] : Fin 8 → ℤ) (show x 0 = -24 * q by omega) (show x 1 = 2 * q by omega) (show x 2 = 2 * q by omega) (show x 3 = 0 * q by omega) (show x 4 = 2 * q by omega) (show x 5 = 2 * q by omega) (show x 6 = 2 * q by omega) (show x 7 = 18 * q by omega)
  exact T.not_twice hx 2 4 (by decide +kernel)

theorem bad13_3_16 : Bad13 0 7 [1, 0, 0, 0, 0, 0, 0, 0] 288793326142946043 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 2, 3, 3, 2, 2, 3, 3], [[0, 0, 1, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 1, 0]]) by decide +kernel)
  have s0 := sum13_0 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have p7 := h.nonneg 7 (by decide)
  have r0 := hr [0, 0, 1, 1, 0, 0, 0, 0] (by decide) rfl
  have r1 := hr [0, 0, 0, 1, 0, 0, 1, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0 r1
  obtain ⟨w, hw⟩ : ∃ w, x 7 = 1 * w + 0 * q := ⟨(x 7 - 0 * q) / 1, by omega⟩
  rw [show ((13 - 1 : ℕ) : ℤ) = 12 from rfl] at f0
  have e0 : x 0 = 0 * w + -24 * q := by linear_combination f0
  have e1 : x 1 = 0 * w + 2 * q := by linear_combination k1
  have e2 : x 2 = -2 * w + 38 * q := mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-64) * f0 + (-80) * k1 + (-128) * k4 + (-96) * k5 + (-96) * r0 + (-64) * r1 + (-32) * hw)
  have e3 : x 3 = 2 * w + -36 * q := mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 64 * f0 + 80 * k1 + 128 * k4 + 96 * k5 + 112 * r0 + 64 * r1 + 32 * hw)
  have e4 : x 4 = 0 * w + 2 * q := by linear_combination k4
  have e5 : x 5 = 0 * w + 2 * q := by linear_combination k5
  have e6 : x 6 = -2 * w + 38 * q := mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-64) * f0 + (-80) * k1 + (-128) * k4 + (-96) * k5 + (-112) * r0 + (-48) * r1 + (-32) * hw)
  have e7 : x 7 = 1 * w + 0 * q := by linear_combination hw
  clear s0 f0 k1 k4 k5 r0 r1 hw
  have hw2 : w = 18 * q ∨ (18 * q < w ∧ w < 19 * q) ∨ w = 19 * q := by omega
  rcases hw2 with hw2 | hw2 | hw2
  · have hx := eq_scaled hq (![-24, 2, 2, 0, 2, 2, 2, 18] : Fin 8 → ℤ) (show x 0 = -24 * q by omega) (show x 1 = 2 * q by omega) (show x 2 = 2 * q by omega) (show x 3 = 0 * q by omega) (show x 4 = 2 * q by omega) (show x 5 = 2 * q by omega) (show x 6 = 2 * q by omega) (show x 7 = 18 * q by omega)
    exact T.not_twice hx 2 4 (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - 18 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = 18 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![-24, 2, 2, 0, 2, 2, 2, 18] : Fin 8 → ℤ) (![0, 0, -2, 2, 0, 0, -2, 1] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * z by omega) (show x 1 = 2 * q + 0 * z by omega) (show x 2 = 2 * q + -2 * z by omega) (show x 3 = 0 * q + 2 * z by omega) (show x 4 = 2 * q + 0 * z by omega) (show x 5 = 2 * q + 0 * z by omega) (show x 6 = 2 * q + -2 * z by omega) (show x 7 = 18 * q + 1 * z by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)
  · have hx := eq_affine (z := 0) (![-24, 2, 0, 2, 2, 2, 0, 19] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 0 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 0 * q + 0 * 0 by omega) (show x 7 = 19 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)

theorem bad13_3_17 : Bad13 0 7 [1, 0, 0, 0, 0, 0, 0, 0] 58019 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 0, 2, 2, 2, 0, 2, 3], []) by decide +kernel)
  have s0 := sum13_0 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k1 : x 1 = 0 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 0 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have p7 := h.nonneg 7 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![-24, 0, 2, 2, 2, 0, 2, 19] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * 0 by omega) (show x 1 = 0 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 0 * q + 0 * 0 by omega) (show x 6 = 2 * q + 0 * 0 by omega) (show x 7 = 19 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact h.not_jump H hl hg hg₂ (by decide +kernel)

theorem bad13_3_18 : Bad13 0 7 [1, 0, 0, 0, 0, 0, 0, 0] 36591747006525167 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 3, 2, 3, 2, 3, 2, 3], [[0, 1, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 1, 0, 0]]) by decide +kernel)
  have s0 := sum13_0 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have p7 := h.nonneg 7 (by decide)
  have r0 := hr [0, 1, 0, 1, 0, 0, 0, 0] (by decide) rfl
  have r1 := hr [0, 0, 0, 1, 0, 1, 0, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0 r1
  obtain ⟨w, hw⟩ : ∃ w, x 7 = 1 * w + 0 * q := ⟨(x 7 - 0 * q) / 1, by omega⟩
  rw [show ((13 - 1 : ℕ) : ℤ) = 12 from rfl] at f0
  have e0 : x 0 = 0 * w + -24 * q := by linear_combination f0
  have e1 : x 1 = -2 * w + 38 * q := mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-64) * f0 + (-112) * k2 + (-128) * k4 + (-64) * k6 + (-64) * r0 + (-96) * r1 + (-32) * hw)
  have e2 : x 2 = 0 * w + 2 * q := by linear_combination k2
  have e3 : x 3 = 2 * w + -36 * q := mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 64 * f0 + 112 * k2 + 128 * k4 + 64 * k6 + 80 * r0 + 96 * r1 + 32 * hw)
  have e4 : x 4 = 0 * w + 2 * q := by linear_combination k4
  have e5 : x 5 = -2 * w + 38 * q := mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-64) * f0 + (-112) * k2 + (-128) * k4 + (-64) * k6 + (-80) * r0 + (-80) * r1 + (-32) * hw)
  have e6 : x 6 = 0 * w + 2 * q := by linear_combination k6
  have e7 : x 7 = 1 * w + 0 * q := by linear_combination hw
  clear s0 f0 k2 k4 k6 r0 r1 hw
  have hw2 : w = 18 * q ∨ (18 * q < w ∧ w < 19 * q) ∨ w = 19 * q := by omega
  rcases hw2 with hw2 | hw2 | hw2
  · have hx := eq_scaled hq (![-24, 2, 2, 0, 2, 2, 2, 18] : Fin 8 → ℤ) (show x 0 = -24 * q by omega) (show x 1 = 2 * q by omega) (show x 2 = 2 * q by omega) (show x 3 = 0 * q by omega) (show x 4 = 2 * q by omega) (show x 5 = 2 * q by omega) (show x 6 = 2 * q by omega) (show x 7 = 18 * q by omega)
    exact T.not_twice hx 2 4 (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - 18 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = 18 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![-24, 2, 2, 0, 2, 2, 2, 18] : Fin 8 → ℤ) (![0, -2, 0, 2, 0, -2, 0, 1] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * z by omega) (show x 1 = 2 * q + -2 * z by omega) (show x 2 = 2 * q + 0 * z by omega) (show x 3 = 0 * q + 2 * z by omega) (show x 4 = 2 * q + 0 * z by omega) (show x 5 = 2 * q + -2 * z by omega) (show x 6 = 2 * q + 0 * z by omega) (show x 7 = 18 * q + 1 * z by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)
  · have hx := eq_affine (z := 0) (![-24, 0, 2, 2, 2, 0, 2, 19] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * 0 by omega) (show x 1 = 0 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 0 * q + 0 * 0 by omega) (show x 6 = 2 * q + 0 * 0 by omega) (show x 7 = 19 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)

theorem bad13_3_19 : Bad13 0 7 [1, 0, 0, 0, 0, 0, 0, 0] 51371 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 2, 2, 2, 0, 2, 0, 3], []) by decide +kernel)
  have s0 := sum13_0 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 0 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have k6 : x 6 = 0 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have p7 := h.nonneg 7 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![-24, 2, 2, 2, 0, 2, 0, 20] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 0 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 0 * q + 0 * 0 by omega) (show x 7 = 20 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_down H 2 (0) (4) 2 (by decide +kernel)

theorem bad13_3_20 : Bad13 0 7 [1, 0, 0, 0, 0, 0, 0, 0] 288793326407187435 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 2, 2, 3, 3, 2, 3, 3], [[0, 0, 0, 1, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0, 1, 0]]) by decide +kernel)
  have s0 := sum13_0 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have p7 := h.nonneg 7 (by decide)
  have r0 := hr [0, 0, 0, 1, 1, 0, 0, 0] (by decide) rfl
  have r1 := hr [0, 0, 0, 1, 0, 0, 1, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0 r1
  obtain ⟨w, hw⟩ : ∃ w, x 7 = 1 * w + 0 * q := ⟨(x 7 - 0 * q) / 1, by omega⟩
  rw [show ((13 - 1 : ℕ) : ℤ) = 12 from rfl] at f0
  have e0 : x 0 = 0 * w + -24 * q := by linear_combination f0
  have e1 : x 1 = 0 * w + 2 * q := by linear_combination k1
  have e2 : x 2 = 0 * w + 2 * q := by linear_combination k2
  have e3 : x 3 = 1 * w + -18 * q := mul_left_cancel₀ (show (32 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 64 * f0 + 80 * k1 + 112 * k2 + 96 * k5 + 128 * r0 + 64 * r1 + 32 * hw)
  have e4 : x 4 = -1 * w + 20 * q := mul_left_cancel₀ (show (32 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-64) * f0 + (-80) * k1 + (-112) * k2 + (-96) * k5 + (-96) * r0 + (-64) * r1 + (-32) * hw)
  have e5 : x 5 = 0 * w + 2 * q := by linear_combination k5
  have e6 : x 6 = -1 * w + 20 * q := mul_left_cancel₀ (show (32 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-64) * f0 + (-80) * k1 + (-112) * k2 + (-96) * k5 + (-128) * r0 + (-32) * r1 + (-32) * hw)
  have e7 : x 7 = 1 * w + 0 * q := by linear_combination hw
  clear s0 f0 k1 k2 k5 r0 r1 hw
  have hw2 : w = 18 * q ∨ (18 * q < w ∧ w < 19 * q) ∨ w = 19 * q ∨ (19 * q < w ∧ w < 20 * q) ∨ w = 20 * q := by omega
  rcases hw2 with hw2 | hw2 | hw2 | hw2 | hw2
  · have hx := eq_scaled hq (![-24, 2, 2, 0, 2, 2, 2, 18] : Fin 8 → ℤ) (show x 0 = -24 * q by omega) (show x 1 = 2 * q by omega) (show x 2 = 2 * q by omega) (show x 3 = 0 * q by omega) (show x 4 = 2 * q by omega) (show x 5 = 2 * q by omega) (show x 6 = 2 * q by omega) (show x 7 = 18 * q by omega)
    exact T.not_twice hx 2 4 (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - 18 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = 18 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![-24, 2, 2, 0, 2, 2, 2, 18] : Fin 8 → ℤ) (![0, 0, 0, 1, -1, 0, -1, 1] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * z by omega) (show x 1 = 2 * q + 0 * z by omega) (show x 2 = 2 * q + 0 * z by omega) (show x 3 = 0 * q + 1 * z by omega) (show x 4 = 2 * q + -1 * z by omega) (show x 5 = 2 * q + 0 * z by omega) (show x 6 = 2 * q + -1 * z by omega) (show x 7 = 18 * q + 1 * z by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact T.not_down H 1 (1) (18) 4 (by decide +kernel)
  · have hx := eq_affine (z := 0) (![-24, 2, 2, 1, 1, 2, 1, 19] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 1 * q + 0 * 0 by omega) (show x 4 = 1 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 1 * q + 0 * 0 by omega) (show x 7 = 19 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 2 (0) (-7) 1 (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - 19 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = 19 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![-24, 2, 2, 1, 1, 2, 1, 19] : Fin 8 → ℤ) (![0, 0, 0, 1, -1, 0, -1, 1] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * z by omega) (show x 1 = 2 * q + 0 * z by omega) (show x 2 = 2 * q + 0 * z by omega) (show x 3 = 1 * q + 1 * z by omega) (show x 4 = 1 * q + -1 * z by omega) (show x 5 = 2 * q + 0 * z by omega) (show x 6 = 1 * q + -1 * z by omega) (show x 7 = 19 * q + 1 * z by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact T.not_down H 1 (1) (18) 4 (by decide +kernel)
  · have hx := eq_affine (z := 0) (![-24, 2, 2, 2, 0, 2, 0, 20] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 0 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 0 * q + 0 * 0 by omega) (show x 7 = 20 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_down H 2 (0) (4) 2 (by decide +kernel)

theorem bad13_3_21 : Bad13 0 7 [1, 0, 0, 0, 0, 0, 0, 0] 680168388018215502540719 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 3, 2, 2, 3, 3, 2, 3], [[0, 1, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 1, 0, 0], [0, 1, 0, 0, 1, 1, 0, 0]]) by decide +kernel)
  have s0 := sum13_0 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have p7 := h.nonneg 7 (by decide)
  have r0 := hr [0, 1, 0, 0, 1, 0, 0, 0] (by decide) rfl
  have r1 := hr [0, 0, 0, 0, 1, 1, 0, 0] (by decide) rfl
  have r2 := hr [0, 1, 0, 0, 1, 1, 0, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0 r1 r2
  have hx := eq_affine (z := 0) (![-24, 0, 2, 2, 2, 0, 2, 19] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * 0 by omega) (show x 1 = 0 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 0 * q + 0 * 0 by omega) (show x 6 = 2 * q + 0 * 0 by omega) (show x 7 = 19 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact h.not_jump H hl hg hg₂ (by decide +kernel)

theorem bad13_3_22 : Bad13 0 7 [1, 0, 0, 0, 0, 0, 0, 0] 5440166228798228201537455 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 3, 2, 2, 3, 3, 3, 3], [[0, 1, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 0, 1, 1, 0]]) by decide +kernel)
  have s0 := sum13_0 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have p7 := h.nonneg 7 (by decide)
  have r0 := hr [0, 1, 0, 0, 1, 0, 0, 0] (by decide) rfl
  have r1 := hr [0, 0, 0, 0, 1, 1, 0, 0] (by decide) rfl
  have r2 := hr [0, 0, 0, 0, 0, 1, 1, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0 r1 r2
  obtain ⟨w, hw⟩ : ∃ w, x 7 = 1 * w + 0 * q := ⟨(x 7 - 0 * q) / 1, by omega⟩
  rw [show ((13 - 1 : ℕ) : ℤ) = 12 from rfl] at f0
  have e0 : x 0 = 0 * w + -24 * q := by linear_combination f0
  have e1 : x 1 = 2 * w + -38 * q := mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 64 * f0 + 112 * k2 + 160 * k3 + 96 * r0 + 32 * r1 + 64 * r2 + 32 * hw)
  have e2 : x 2 = 0 * w + 2 * q := by linear_combination k2
  have e3 : x 3 = 0 * w + 2 * q := by linear_combination k3
  have e4 : x 4 = -2 * w + 40 * q := mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-64) * f0 + (-112) * k2 + (-160) * k3 + (-80) * r0 + (-32) * r1 + (-64) * r2 + (-32) * hw)
  have e5 : x 5 = 2 * w + -38 * q := mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 64 * f0 + 112 * k2 + 160 * k3 + 80 * r0 + 48 * r1 + 64 * r2 + 32 * hw)
  have e6 : x 6 = -2 * w + 40 * q := mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-64) * f0 + (-112) * k2 + (-160) * k3 + (-80) * r0 + (-48) * r1 + (-48) * r2 + (-32) * hw)
  have e7 : x 7 = 1 * w + 0 * q := by linear_combination hw
  clear s0 f0 k2 k3 r0 r1 r2 hw
  have hw2 : w = 19 * q ∨ (19 * q < w ∧ w < 20 * q) ∨ w = 20 * q := by omega
  rcases hw2 with hw2 | hw2 | hw2
  · have hx := eq_affine (z := 0) (![-24, 0, 2, 2, 2, 0, 2, 19] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * 0 by omega) (show x 1 = 0 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 0 * q + 0 * 0 by omega) (show x 6 = 2 * q + 0 * 0 by omega) (show x 7 = 19 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - 19 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = 19 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![-24, 0, 2, 2, 2, 0, 2, 19] : Fin 8 → ℤ) (![0, 2, 0, 0, -2, 2, -2, 1] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * z by omega) (show x 1 = 0 * q + 2 * z by omega) (show x 2 = 2 * q + 0 * z by omega) (show x 3 = 2 * q + 0 * z by omega) (show x 4 = 2 * q + -2 * z by omega) (show x 5 = 0 * q + 2 * z by omega) (show x 6 = 2 * q + -2 * z by omega) (show x 7 = 19 * q + 1 * z by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)
  · have hx := eq_affine (z := 0) (![-24, 2, 2, 2, 0, 2, 0, 20] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 0 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 0 * q + 0 * 0 by omega) (show x 7 = 20 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_down H 2 (0) (4) 2 (by decide +kernel)

theorem bad13_3_23 : Bad13 0 7 [1, 0, 0, 0, 0, 0, 0, 0] 4835850892943503290597295 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 3, 2, 2, 3, 3, 3, 3], [[0, 1, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 1, 0, 0], [0, 1, 0, 0, 0, 0, 1, 0]]) by decide +kernel)
  have s0 := sum13_0 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have p7 := h.nonneg 7 (by decide)
  have r0 := hr [0, 1, 0, 0, 1, 0, 0, 0] (by decide) rfl
  have r1 := hr [0, 0, 0, 0, 1, 1, 0, 0] (by decide) rfl
  have r2 := hr [0, 1, 0, 0, 0, 0, 1, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0 r1 r2
  obtain ⟨w, hw⟩ : ∃ w, x 7 = 1 * w + 0 * q := ⟨(x 7 - 0 * q) / 1, by omega⟩
  rw [show ((13 - 1 : ℕ) : ℤ) = 12 from rfl] at f0
  have e0 : x 0 = 0 * w + -24 * q := by linear_combination f0
  have e1 : x 1 = 2 * w + -38 * q := mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 64 * f0 + 112 * k2 + 160 * k3 + 32 * r0 + 96 * r1 + 64 * r2 + 32 * hw)
  have e2 : x 2 = 0 * w + 2 * q := by linear_combination k2
  have e3 : x 3 = 0 * w + 2 * q := by linear_combination k3
  have e4 : x 4 = -2 * w + 40 * q := mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-64) * f0 + (-112) * k2 + (-160) * k3 + (-16) * r0 + (-96) * r1 + (-64) * r2 + (-32) * hw)
  have e5 : x 5 = 2 * w + -38 * q := mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 64 * f0 + 112 * k2 + 160 * k3 + 16 * r0 + 112 * r1 + 64 * r2 + 32 * hw)
  have e6 : x 6 = -2 * w + 40 * q := mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-64) * f0 + (-112) * k2 + (-160) * k3 + (-32) * r0 + (-96) * r1 + (-48) * r2 + (-32) * hw)
  have e7 : x 7 = 1 * w + 0 * q := by linear_combination hw
  clear s0 f0 k2 k3 r0 r1 r2 hw
  have hw2 : w = 19 * q ∨ (19 * q < w ∧ w < 20 * q) ∨ w = 20 * q := by omega
  rcases hw2 with hw2 | hw2 | hw2
  · have hx := eq_affine (z := 0) (![-24, 0, 2, 2, 2, 0, 2, 19] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * 0 by omega) (show x 1 = 0 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 0 * q + 0 * 0 by omega) (show x 6 = 2 * q + 0 * 0 by omega) (show x 7 = 19 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - 19 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = 19 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![-24, 0, 2, 2, 2, 0, 2, 19] : Fin 8 → ℤ) (![0, 2, 0, 0, -2, 2, -2, 1] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * z by omega) (show x 1 = 0 * q + 2 * z by omega) (show x 2 = 2 * q + 0 * z by omega) (show x 3 = 2 * q + 0 * z by omega) (show x 4 = 2 * q + -2 * z by omega) (show x 5 = 0 * q + 2 * z by omega) (show x 6 = 2 * q + -2 * z by omega) (show x 7 = 19 * q + 1 * z by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)
  · have hx := eq_affine (z := 0) (![-24, 2, 2, 2, 0, 2, 0, 20] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 0 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 0 * q + 0 * 0 by omega) (show x 7 = 20 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_down H 2 (0) (4) 2 (by decide +kernel)

theorem bad13_3_24 : Bad13 0 7 [1, 0, 1, 0, 0, 0, 0, 0] 60075 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 2, 2, 2, 2, 2, 2, 3], []) by decide +kernel)
  have s0 := sum13_0 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have p7 := h.nonneg 7 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![-26, 2, 2, 2, 2, 2, 2, 12] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -26 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 2 * q + 0 * 0 by omega) (show x 7 = 12 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 2 (0) (-22) 1 (by decide +kernel)

theorem bad13_3_25 : Bad13 0 7 [1, 0, 1, 0, 0, 0, 0, 0] 60043 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 2, 0, 2, 2, 2, 2, 3], []) by decide +kernel)
  have s0 := sum13_0 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 0 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have p7 := h.nonneg 7 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![-24, 2, 0, 2, 2, 2, 2, 15] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 0 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 2 * q + 0 * 0 by omega) (show x 7 = 15 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact h.not_jump H hl hg hg₂ (by decide +kernel)

theorem bad13_3_26 : Bad13 0 7 [1, 0, 1, 0, 0, 0, 0, 0] 51883 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 2, 2, 2, 2, 2, 0, 3], []) by decide +kernel)
  have s0 := sum13_0 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have k6 : x 6 = 0 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have p7 := h.nonneg 7 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![-26, 2, 2, 2, 2, 2, 0, 16] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -26 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 0 * q + 0 * 0 by omega) (show x 7 = 16 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 2 (0) (-24) 1 (by decide +kernel)

theorem bad13_3_27 : Bad13 0 7 [1, 0, 1, 0, 0, 0, 0, 0] 17184127675 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 2, 3, 2, 2, 2, 3, 3], [[0, 0, 1, 0, 0, 0, 1, 0]]) by decide +kernel)
  have s0 := sum13_0 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have p7 := h.nonneg 7 (by decide)
  have r0 := hr [0, 0, 1, 0, 0, 0, 1, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0
  obtain ⟨w, hw⟩ : ∃ w, x 7 = 1 * w + 0 * q := ⟨(x 7 - 0 * q) / 1, by omega⟩
  rw [show ((13 - 1 : ℕ) : ℤ) = 12 from rfl] at f0
  have e0 : x 0 = -2 * w + 6 * q := mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-48) * f0 + (-80) * k1 + (-160) * k3 + (-128) * k4 + (-96) * k5 + (-64) * r0 + (-32) * hw)
  have e1 : x 1 = 0 * w + 2 * q := by linear_combination k1
  have e2 : x 2 = 2 * w + -30 * q := mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 64 * f0 + 80 * k1 + 160 * k3 + 128 * k4 + 96 * k5 + 64 * r0 + 32 * hw)
  have e3 : x 3 = 0 * w + 2 * q := by linear_combination k3
  have e4 : x 4 = 0 * w + 2 * q := by linear_combination k4
  have e5 : x 5 = 0 * w + 2 * q := by linear_combination k5
  have e6 : x 6 = -2 * w + 32 * q := mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-64) * f0 + (-80) * k1 + (-160) * k3 + (-128) * k4 + (-96) * k5 + (-48) * r0 + (-32) * hw)
  have e7 : x 7 = 1 * w + 0 * q := by linear_combination hw
  clear s0 f0 k1 k3 k4 k5 r0 hw
  have hw2 : w = 15 * q ∨ (15 * q < w ∧ w < 16 * q) ∨ w = 16 * q := by omega
  rcases hw2 with hw2 | hw2 | hw2
  · have hx := eq_affine (z := 0) (![-24, 2, 0, 2, 2, 2, 2, 15] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 0 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 2 * q + 0 * 0 by omega) (show x 7 = 15 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - 15 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = 15 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![-24, 2, 0, 2, 2, 2, 2, 15] : Fin 8 → ℤ) (![-2, 0, 2, 0, 0, 0, -2, 1] : Fin 8 → ℤ) (show x 0 = -24 * q + -2 * z by omega) (show x 1 = 2 * q + 0 * z by omega) (show x 2 = 0 * q + 2 * z by omega) (show x 3 = 2 * q + 0 * z by omega) (show x 4 = 2 * q + 0 * z by omega) (show x 5 = 2 * q + 0 * z by omega) (show x 6 = 2 * q + -2 * z by omega) (show x 7 = 15 * q + 1 * z by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)
  · have hx := eq_affine (z := 0) (![-26, 2, 2, 2, 2, 2, 0, 16] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -26 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 0 * q + 0 * 0 by omega) (show x 7 = 16 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 2 (0) (-24) 1 (by decide +kernel)

theorem bad13_3_28 : Bad13 0 7 [1, 0, 1, 0, 0, 0, 0, 0] 60067 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 0, 2, 2, 2, 2, 2, 3], []) by decide +kernel)
  have s0 := sum13_0 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k1 : x 1 = 0 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have p7 := h.nonneg 7 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![-26, 0, 2, 2, 2, 2, 2, 17] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -26 * q + 0 * 0 by omega) (show x 1 = 0 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 2 * q + 0 * 0 by omega) (show x 7 = 17 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact h.not_jump H hl hg hg₂ (by decide +kernel)

theorem bad13_3_29 : Bad13 0 7 [1, 0, 1, 0, 0, 0, 0, 0] 58027 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 2, 2, 2, 2, 0, 2, 3], []) by decide +kernel)
  have s0 := sum13_0 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 0 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have p7 := h.nonneg 7 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![-26, 2, 2, 2, 2, 0, 2, 18] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -26 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 0 * q + 0 * 0 by omega) (show x 6 = 2 * q + 0 * 0 by omega) (show x 7 = 18 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_down H 2 (0) (6) 2 (by decide +kernel)

theorem bad13_3_30 : Bad13 0 7 [1, 0, 1, 0, 0, 0, 0, 0] 2148069039 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 3, 2, 2, 2, 3, 2, 3], [[0, 1, 0, 0, 0, 1, 0, 0]]) by decide +kernel)
  have s0 := sum13_0 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have p7 := h.nonneg 7 (by decide)
  have r0 := hr [0, 1, 0, 0, 0, 1, 0, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0
  obtain ⟨w, hw⟩ : ∃ w, x 7 = 1 * w + 0 * q := ⟨(x 7 - 0 * q) / 1, by omega⟩
  rw [show ((13 - 1 : ℕ) : ℤ) = 12 from rfl] at f0
  have e0 : x 0 = 0 * w + -26 * q := by linear_combination f0 + (-1) * k2
  have e1 : x 1 = 2 * w + -34 * q := mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 64 * f0 + 48 * k2 + 160 * k3 + 128 * k4 + 64 * k6 + 96 * r0 + 32 * hw)
  have e2 : x 2 = 0 * w + 2 * q := by linear_combination k2
  have e3 : x 3 = 0 * w + 2 * q := by linear_combination k3
  have e4 : x 4 = 0 * w + 2 * q := by linear_combination k4
  have e5 : x 5 = -2 * w + 36 * q := mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-64) * f0 + (-48) * k2 + (-160) * k3 + (-128) * k4 + (-64) * k6 + (-80) * r0 + (-32) * hw)
  have e6 : x 6 = 0 * w + 2 * q := by linear_combination k6
  have e7 : x 7 = 1 * w + 0 * q := by linear_combination hw
  clear s0 f0 k2 k3 k4 k6 r0 hw
  have hw2 : w = 17 * q ∨ (17 * q < w ∧ w < 18 * q) ∨ w = 18 * q := by omega
  rcases hw2 with hw2 | hw2 | hw2
  · have hx := eq_affine (z := 0) (![-26, 0, 2, 2, 2, 2, 2, 17] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -26 * q + 0 * 0 by omega) (show x 1 = 0 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 2 * q + 0 * 0 by omega) (show x 7 = 17 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - 17 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = 17 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![-26, 0, 2, 2, 2, 2, 2, 17] : Fin 8 → ℤ) (![0, 2, 0, 0, 0, -2, 0, 1] : Fin 8 → ℤ) (show x 0 = -26 * q + 0 * z by omega) (show x 1 = 0 * q + 2 * z by omega) (show x 2 = 2 * q + 0 * z by omega) (show x 3 = 2 * q + 0 * z by omega) (show x 4 = 2 * q + 0 * z by omega) (show x 5 = 2 * q + -2 * z by omega) (show x 6 = 2 * q + 0 * z by omega) (show x 7 = 17 * q + 1 * z by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)
  · have hx := eq_affine (z := 0) (![-26, 2, 2, 2, 2, 0, 2, 18] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -26 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 0 * q + 0 * 0 by omega) (show x 6 = 2 * q + 0 * 0 by omega) (show x 7 = 18 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_down H 2 (0) (6) 2 (by decide +kernel)

theorem bad13_3_31 : Bad13 0 7 [1, 0, 1, 0, 0, 0, 0, 0] 51851 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 2, 0, 2, 2, 2, 0, 3], []) by decide +kernel)
  have s0 := sum13_0 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 0 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have k6 : x 6 = 0 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have p7 := h.nonneg 7 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![-24, 2, 0, 2, 2, 2, 0, 19] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 0 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 0 * q + 0 * 0 by omega) (show x 7 = 19 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact h.not_jump H hl hg hg₂ (by decide +kernel)

theorem bad13_3_32 : Bad13 0 7 [1, 0, 1, 0, 0, 0, 0, 0] 324259175322418875 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 2, 3, 2, 2, 3, 3, 3], [[0, 0, 1, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1, 1, 0]]) by decide +kernel)
  have s0 := sum13_0 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have p7 := h.nonneg 7 (by decide)
  have r0 := hr [0, 0, 1, 0, 0, 1, 0, 0] (by decide) rfl
  have r1 := hr [0, 0, 0, 0, 0, 1, 1, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0 r1
  obtain ⟨w, hw⟩ : ∃ w, x 7 = 1 * w + 0 * q := ⟨(x 7 - 0 * q) / 1, by omega⟩
  rw [show ((13 - 1 : ℕ) : ℤ) = 12 from rfl] at f0
  have e0 : x 0 = 2 * w + -62 * q := mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 80 * f0 + 80 * k1 + 160 * k3 + 128 * k4 + 32 * r0 + 64 * r1 + 32 * hw)
  have e1 : x 1 = 0 * w + 2 * q := by linear_combination k1
  have e2 : x 2 = -2 * w + 38 * q := mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-64) * f0 + (-80) * k1 + (-160) * k3 + (-128) * k4 + (-32) * r0 + (-64) * r1 + (-32) * hw)
  have e3 : x 3 = 0 * w + 2 * q := by linear_combination k3
  have e4 : x 4 = 0 * w + 2 * q := by linear_combination k4
  have e5 : x 5 = 2 * w + -36 * q := mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 64 * f0 + 80 * k1 + 160 * k3 + 128 * k4 + 48 * r0 + 64 * r1 + 32 * hw)
  have e6 : x 6 = -2 * w + 38 * q := mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-64) * f0 + (-80) * k1 + (-160) * k3 + (-128) * k4 + (-48) * r0 + (-48) * r1 + (-32) * hw)
  have e7 : x 7 = 1 * w + 0 * q := by linear_combination hw
  clear s0 f0 k1 k3 k4 r0 r1 hw
  have hw2 : w = 18 * q ∨ (18 * q < w ∧ w < 19 * q) ∨ w = 19 * q := by omega
  rcases hw2 with hw2 | hw2 | hw2
  · have hx := eq_affine (z := 0) (![-26, 2, 2, 2, 2, 0, 2, 18] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -26 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 0 * q + 0 * 0 by omega) (show x 6 = 2 * q + 0 * 0 by omega) (show x 7 = 18 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_down H 2 (0) (6) 2 (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - 18 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = 18 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![-26, 2, 2, 2, 2, 0, 2, 18] : Fin 8 → ℤ) (![2, 0, -2, 0, 0, 2, -2, 1] : Fin 8 → ℤ) (show x 0 = -26 * q + 2 * z by omega) (show x 1 = 2 * q + 0 * z by omega) (show x 2 = 2 * q + -2 * z by omega) (show x 3 = 2 * q + 0 * z by omega) (show x 4 = 2 * q + 0 * z by omega) (show x 5 = 0 * q + 2 * z by omega) (show x 6 = 2 * q + -2 * z by omega) (show x 7 = 18 * q + 1 * z by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)
  · have hx := eq_affine (z := 0) (![-24, 2, 0, 2, 2, 2, 0, 19] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -24 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 0 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 0 * q + 0 * 0 by omega) (show x 7 = 19 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)

theorem bad13_3_33 : Bad13 0 7 [1, 0, 1, 0, 0, 0, 0, 0] 59563 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 2, 2, 2, 0, 2, 2, 3], []) by decide +kernel)
  have s0 := sum13_0 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 0 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have p7 := h.nonneg 7 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![-26, 2, 2, 2, 0, 2, 2, 20] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -26 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 0 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 2 * q + 0 * 0 by omega) (show x 7 = 20 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 2 (0) (-28) 1 (by decide +kernel)

theorem bad13_3_34 : Bad13 0 7 [1, 0, 1, 0, 0, 0, 0, 0] 51875 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 0, 2, 2, 2, 2, 0, 3], []) by decide +kernel)
  have s0 := sum13_0 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k1 : x 1 = 0 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have k6 : x 6 = 0 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have p7 := h.nonneg 7 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![-26, 0, 2, 2, 2, 2, 0, 21] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -26 * q + 0 * 0 by omega) (show x 1 = 0 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 0 * q + 0 * 0 by omega) (show x 7 = 21 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact h.not_jump H hl hg hg₂ (by decide +kernel)

theorem bad13_3_35 : Bad13 0 7 [1, 0, 1, 0, 0, 0, 0, 0] 292733976048106415 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 3, 2, 2, 3, 2, 3, 3], [[0, 1, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 1, 0]]) by decide +kernel)
  have s0 := sum13_0 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have p7 := h.nonneg 7 (by decide)
  have r0 := hr [0, 1, 0, 0, 1, 0, 0, 0] (by decide) rfl
  have r1 := hr [0, 0, 0, 0, 1, 0, 1, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0 r1
  obtain ⟨w, hw⟩ : ∃ w, x 7 = 1 * w + 0 * q := ⟨(x 7 - 0 * q) / 1, by omega⟩
  rw [show ((13 - 1 : ℕ) : ℤ) = 12 from rfl] at f0
  have e0 : x 0 = 0 * w + -26 * q := by linear_combination f0 + (-1) * k2
  have e1 : x 1 = -2 * w + 42 * q := mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-64) * f0 + (-48) * k2 + (-160) * k3 + (-96) * k5 + (-64) * r0 + (-64) * r1 + (-32) * hw)
  have e2 : x 2 = 0 * w + 2 * q := by linear_combination k2
  have e3 : x 3 = 0 * w + 2 * q := by linear_combination k3
  have e4 : x 4 = 2 * w + -40 * q := mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 64 * f0 + 48 * k2 + 160 * k3 + 96 * k5 + 80 * r0 + 64 * r1 + 32 * hw)
  have e5 : x 5 = 0 * w + 2 * q := by linear_combination k5
  have e6 : x 6 = -2 * w + 42 * q := mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-64) * f0 + (-48) * k2 + (-160) * k3 + (-96) * k5 + (-80) * r0 + (-48) * r1 + (-32) * hw)
  have e7 : x 7 = 1 * w + 0 * q := by linear_combination hw
  clear s0 f0 k2 k3 k5 r0 r1 hw
  have hw2 : w = 20 * q ∨ (20 * q < w ∧ w < 21 * q) ∨ w = 21 * q := by omega
  rcases hw2 with hw2 | hw2 | hw2
  · have hx := eq_affine (z := 0) (![-26, 2, 2, 2, 0, 2, 2, 20] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -26 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 0 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 2 * q + 0 * 0 by omega) (show x 7 = 20 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 2 (0) (-28) 1 (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - 20 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = 20 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![-26, 2, 2, 2, 0, 2, 2, 20] : Fin 8 → ℤ) (![0, -2, 0, 0, 2, 0, -2, 1] : Fin 8 → ℤ) (show x 0 = -26 * q + 0 * z by omega) (show x 1 = 2 * q + -2 * z by omega) (show x 2 = 2 * q + 0 * z by omega) (show x 3 = 2 * q + 0 * z by omega) (show x 4 = 0 * q + 2 * z by omega) (show x 5 = 2 * q + 0 * z by omega) (show x 6 = 2 * q + -2 * z by omega) (show x 7 = 20 * q + 1 * z by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)
  · have hx := eq_affine (z := 0) (![-26, 0, 2, 2, 2, 2, 0, 21] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -26 * q + 0 * 0 by omega) (show x 1 = 0 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 0 * q + 0 * 0 by omega) (show x 7 = 21 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)

theorem bad13_3_36 : Bad13 0 7 [1, 0, 1, 0, 0, 0, 0, 0] 49835 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 2, 2, 2, 2, 0, 0, 3], []) by decide +kernel)
  have s0 := sum13_0 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 0 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have k6 : x 6 = 0 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have p7 := h.nonneg 7 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![-26, 2, 2, 2, 2, 0, 0, 22] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -26 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 0 * q + 0 * 0 by omega) (show x 6 = 0 * q + 0 * 0 by omega) (show x 7 = 22 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 2 (0) (-28) 1 (by decide +kernel)

end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
