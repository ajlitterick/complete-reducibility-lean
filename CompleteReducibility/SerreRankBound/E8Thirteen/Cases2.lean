/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.E8Thirteen.Base

/-!
# Type `E₈` in characteristic `13`: the states at the end of the chains, part 2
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

theorem bad13_3_37 : Bad13 0 7 [1, 0, 1, 0, 0, 0, 0, 0] 292733978195066795 := by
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
  have e0 : x 0 = 0 * w + -26 * q := by linear_combination f0 + (-1) * k2
  have e1 : x 1 = 0 * w + 2 * q := by linear_combination k1
  have e2 : x 2 = 0 * w + 2 * q := by linear_combination k2
  have e3 : x 3 = 0 * w + 2 * q := by linear_combination k3
  have e4 : x 4 = 1 * w + -20 * q := mul_left_cancel₀ (show (32 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 64 * f0 + 80 * k1 + 48 * k2 + 160 * k3 + 96 * r0 + 64 * r1 + 32 * hw)
  have e5 : x 5 = -1 * w + 22 * q := mul_left_cancel₀ (show (32 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-64) * f0 + (-80) * k1 + (-48) * k2 + (-160) * k3 + (-64) * r0 + (-64) * r1 + (-32) * hw)
  have e6 : x 6 = -1 * w + 22 * q := mul_left_cancel₀ (show (32 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-64) * f0 + (-80) * k1 + (-48) * k2 + (-160) * k3 + (-96) * r0 + (-32) * r1 + (-32) * hw)
  have e7 : x 7 = 1 * w + 0 * q := by linear_combination hw
  clear s0 f0 k1 k2 k3 r0 r1 hw
  have hw2 : w = 20 * q ∨ (20 * q < w ∧ w < 21 * q) ∨ w = 21 * q ∨ (21 * q < w ∧ w < 22 * q) ∨ w = 22 * q := by omega
  rcases hw2 with hw2 | hw2 | hw2 | hw2 | hw2
  · have hx := eq_affine (z := 0) (![-26, 2, 2, 2, 0, 2, 2, 20] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -26 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 0 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 2 * q + 0 * 0 by omega) (show x 7 = 20 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 2 (0) (-28) 1 (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - 20 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = 20 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![-26, 2, 2, 2, 0, 2, 2, 20] : Fin 8 → ℤ) (![0, 0, 0, 0, 1, -1, -1, 1] : Fin 8 → ℤ) (show x 0 = -26 * q + 0 * z by omega) (show x 1 = 2 * q + 0 * z by omega) (show x 2 = 2 * q + 0 * z by omega) (show x 3 = 2 * q + 0 * z by omega) (show x 4 = 0 * q + 1 * z by omega) (show x 5 = 2 * q + -1 * z by omega) (show x 6 = 2 * q + -1 * z by omega) (show x 7 = 20 * q + 1 * z by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact T.not_up H 2 (1) (-28) 1 (by decide +kernel)
  · have hx := eq_affine (z := 0) (![-26, 2, 2, 2, 1, 1, 1, 21] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -26 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 1 * q + 0 * 0 by omega) (show x 5 = 1 * q + 0 * 0 by omega) (show x 6 = 1 * q + 0 * 0 by omega) (show x 7 = 21 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 2 (0) (-28) 1 (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - 21 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = 21 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![-26, 2, 2, 2, 1, 1, 1, 21] : Fin 8 → ℤ) (![0, 0, 0, 0, 1, -1, -1, 1] : Fin 8 → ℤ) (show x 0 = -26 * q + 0 * z by omega) (show x 1 = 2 * q + 0 * z by omega) (show x 2 = 2 * q + 0 * z by omega) (show x 3 = 2 * q + 0 * z by omega) (show x 4 = 1 * q + 1 * z by omega) (show x 5 = 1 * q + -1 * z by omega) (show x 6 = 1 * q + -1 * z by omega) (show x 7 = 21 * q + 1 * z by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact T.not_up H 2 (1) (-28) 1 (by decide +kernel)
  · have hx := eq_affine (z := 0) (![-26, 2, 2, 2, 2, 0, 0, 22] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -26 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 0 * q + 0 * 0 by omega) (show x 6 = 0 * q + 0 * 0 by omega) (show x 7 = 22 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 2 (0) (-28) 1 (by decide +kernel)

theorem bad13_3_38 : Bad13 0 7 [1, 0, 1, 0, 0, 0, 0, 0] 2148060847 := by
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
  have e0 : x 0 = 0 * w + -26 * q := by linear_combination f0 + (-1) * k2
  have e1 : x 1 = 2 * w + -42 * q := mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 64 * f0 + 48 * k2 + 160 * k3 + 128 * k4 + 64 * k6 + 96 * r0 + 32 * hw)
  have e2 : x 2 = 0 * w + 2 * q := by linear_combination k2
  have e3 : x 3 = 0 * w + 2 * q := by linear_combination k3
  have e4 : x 4 = 0 * w + 2 * q := by linear_combination k4
  have e5 : x 5 = -2 * w + 44 * q := mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-64) * f0 + (-48) * k2 + (-160) * k3 + (-128) * k4 + (-64) * k6 + (-80) * r0 + (-32) * hw)
  have e6 : x 6 = 0 * w + 0 * q := by linear_combination k6
  have e7 : x 7 = 1 * w + 0 * q := by linear_combination hw
  clear s0 f0 k2 k3 k4 k6 r0 hw
  have hw2 : w = 21 * q ∨ (21 * q < w ∧ w < 22 * q) ∨ w = 22 * q := by omega
  rcases hw2 with hw2 | hw2 | hw2
  · have hx := eq_affine (z := 0) (![-26, 0, 2, 2, 2, 2, 0, 21] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -26 * q + 0 * 0 by omega) (show x 1 = 0 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 0 * q + 0 * 0 by omega) (show x 7 = 21 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - 21 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = 21 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![-26, 0, 2, 2, 2, 2, 0, 21] : Fin 8 → ℤ) (![0, 2, 0, 0, 0, -2, 0, 1] : Fin 8 → ℤ) (show x 0 = -26 * q + 0 * z by omega) (show x 1 = 0 * q + 2 * z by omega) (show x 2 = 2 * q + 0 * z by omega) (show x 3 = 2 * q + 0 * z by omega) (show x 4 = 2 * q + 0 * z by omega) (show x 5 = 2 * q + -2 * z by omega) (show x 6 = 0 * q + 0 * z by omega) (show x 7 = 21 * q + 1 * z by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)
  · have hx := eq_affine (z := 0) (![-26, 2, 2, 2, 2, 0, 0, 22] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -26 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 0 * q + 0 * 0 by omega) (show x 6 = 0 * q + 0 * 0 by omega) (show x 7 = 22 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 2 (0) (-28) 1 (by decide +kernel)

theorem bad13_3_39 : Bad13 0 7 [1, 0, 1, 0, 0, 0, 0, 0] 324267971411771055 := by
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
  have e0 : x 0 = 0 * w + -26 * q := by linear_combination f0 + (-1) * k2
  have e1 : x 1 = 2 * w + -42 * q := mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 64 * f0 + 48 * k2 + 160 * k3 + 128 * k4 + 32 * r0 + 64 * r1 + 32 * hw)
  have e2 : x 2 = 0 * w + 2 * q := by linear_combination k2
  have e3 : x 3 = 0 * w + 2 * q := by linear_combination k3
  have e4 : x 4 = 0 * w + 2 * q := by linear_combination k4
  have e5 : x 5 = -2 * w + 44 * q := mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-64) * f0 + (-48) * k2 + (-160) * k3 + (-128) * k4 + (-16) * r0 + (-64) * r1 + (-32) * hw)
  have e6 : x 6 = 0 * w + 0 * q := by linear_combination (-1) * r0 + r1
  have e7 : x 7 = 1 * w + 0 * q := by linear_combination hw
  clear s0 f0 k2 k3 k4 r0 r1 hw
  have hw2 : w = 21 * q ∨ (21 * q < w ∧ w < 22 * q) ∨ w = 22 * q := by omega
  rcases hw2 with hw2 | hw2 | hw2
  · have hx := eq_affine (z := 0) (![-26, 0, 2, 2, 2, 2, 0, 21] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -26 * q + 0 * 0 by omega) (show x 1 = 0 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 0 * q + 0 * 0 by omega) (show x 7 = 21 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - 21 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = 21 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![-26, 0, 2, 2, 2, 2, 0, 21] : Fin 8 → ℤ) (![0, 2, 0, 0, 0, -2, 0, 1] : Fin 8 → ℤ) (show x 0 = -26 * q + 0 * z by omega) (show x 1 = 0 * q + 2 * z by omega) (show x 2 = 2 * q + 0 * z by omega) (show x 3 = 2 * q + 0 * z by omega) (show x 4 = 2 * q + 0 * z by omega) (show x 5 = 2 * q + -2 * z by omega) (show x 6 = 0 * q + 0 * z by omega) (show x 7 = 21 * q + 1 * z by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)
  · have hx := eq_affine (z := 0) (![-26, 2, 2, 2, 2, 0, 0, 22] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -26 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 0 * q + 0 * 0 by omega) (show x 6 = 0 * q + 0 * 0 by omega) (show x 7 = 22 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 2 (0) (-28) 1 (by decide +kernel)

theorem bad13_3_40 : Bad13 0 7 [1, 0, 1, 1, 0, 0, 0, 0] 60075 := by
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
  have hx := eq_scaled hq (![-28, 2, 2, 2, 2, 2, 2, 16] : Fin 8 → ℤ) (show x 0 = -28 * q by omega) (show x 1 = 2 * q by omega) (show x 2 = 2 * q by omega) (show x 3 = 2 * q by omega) (show x 4 = 2 * q by omega) (show x 5 = 2 * q by omega) (show x 6 = 2 * q by omega) (show x 7 = 16 * q by omega)
  exact h.not_short hx hl (by decide +kernel)

theorem bad13_3_41 : Bad13 0 7 [1, 0, 1, 1, 0, 0, 0, 0] 60043 := by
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
  have hx := eq_affine (z := 0) (![-26, 2, 0, 2, 2, 2, 2, 19] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -26 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 0 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 2 * q + 0 * 0 by omega) (show x 7 = 19 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact h.not_jump H hl hg hg₂ (by decide +kernel)

theorem bad13_3_42 : Bad13 0 7 [1, 0, 1, 1, 0, 0, 0, 0] 51883 := by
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
  have hx := eq_affine (z := 0) (![-28, 2, 2, 2, 2, 2, 0, 20] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -28 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 0 * q + 0 * 0 by omega) (show x 7 = 20 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 2 (0) (-28) 1 (by decide +kernel)

theorem bad13_3_43 : Bad13 0 7 [1, 0, 1, 1, 0, 0, 0, 0] 17184127675 := by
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
  have e0 : x 0 = -2 * w + 12 * q := mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-48) * f0 + (-80) * k1 + (-112) * k3 + (-128) * k4 + (-96) * k5 + (-64) * r0 + (-32) * hw)
  have e1 : x 1 = 0 * w + 2 * q := by linear_combination k1
  have e2 : x 2 = 2 * w + -38 * q := mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 64 * f0 + 80 * k1 + 96 * k3 + 128 * k4 + 96 * k5 + 64 * r0 + 32 * hw)
  have e3 : x 3 = 0 * w + 2 * q := by linear_combination k3
  have e4 : x 4 = 0 * w + 2 * q := by linear_combination k4
  have e5 : x 5 = 0 * w + 2 * q := by linear_combination k5
  have e6 : x 6 = -2 * w + 40 * q := mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-64) * f0 + (-80) * k1 + (-96) * k3 + (-128) * k4 + (-96) * k5 + (-48) * r0 + (-32) * hw)
  have e7 : x 7 = 1 * w + 0 * q := by linear_combination hw
  clear s0 f0 k1 k3 k4 k5 r0 hw
  have hw2 : w = 19 * q ∨ (19 * q < w ∧ w < 20 * q) ∨ w = 20 * q := by omega
  rcases hw2 with hw2 | hw2 | hw2
  · have hx := eq_affine (z := 0) (![-26, 2, 0, 2, 2, 2, 2, 19] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -26 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 0 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 2 * q + 0 * 0 by omega) (show x 7 = 19 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - 19 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = 19 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![-26, 2, 0, 2, 2, 2, 2, 19] : Fin 8 → ℤ) (![-2, 0, 2, 0, 0, 0, -2, 1] : Fin 8 → ℤ) (show x 0 = -26 * q + -2 * z by omega) (show x 1 = 2 * q + 0 * z by omega) (show x 2 = 0 * q + 2 * z by omega) (show x 3 = 2 * q + 0 * z by omega) (show x 4 = 2 * q + 0 * z by omega) (show x 5 = 2 * q + 0 * z by omega) (show x 6 = 2 * q + -2 * z by omega) (show x 7 = 19 * q + 1 * z by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)
  · have hx := eq_affine (z := 0) (![-28, 2, 2, 2, 2, 2, 0, 20] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -28 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 0 * q + 0 * 0 by omega) (show x 7 = 20 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 2 (0) (-28) 1 (by decide +kernel)

theorem bad13_3_44 : Bad13 0 7 [1, 0, 1, 1, 0, 0, 0, 0] 60067 := by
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
  have hx := eq_affine (z := 0) (![-28, 0, 2, 2, 2, 2, 2, 21] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -28 * q + 0 * 0 by omega) (show x 1 = 0 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 2 * q + 0 * 0 by omega) (show x 7 = 21 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact h.not_jump H hl hg hg₂ (by decide +kernel)

theorem bad13_3_45 : Bad13 0 7 [1, 0, 1, 1, 0, 0, 0, 0] 58027 := by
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
  have hx := eq_affine (z := 0) (![-28, 2, 2, 2, 2, 0, 2, 22] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -28 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 0 * q + 0 * 0 by omega) (show x 6 = 2 * q + 0 * 0 by omega) (show x 7 = 22 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 2 (0) (-30) 1 (by decide +kernel)

theorem bad13_3_46 : Bad13 0 7 [1, 0, 1, 1, 0, 0, 0, 0] 2148069039 := by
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
  have e0 : x 0 = 0 * w + -28 * q := by linear_combination f0 + (-1) * k2 + (-1) * k3
  have e1 : x 1 = 2 * w + -42 * q := mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 64 * f0 + 48 * k2 + 96 * k3 + 128 * k4 + 64 * k6 + 96 * r0 + 32 * hw)
  have e2 : x 2 = 0 * w + 2 * q := by linear_combination k2
  have e3 : x 3 = 0 * w + 2 * q := by linear_combination k3
  have e4 : x 4 = 0 * w + 2 * q := by linear_combination k4
  have e5 : x 5 = -2 * w + 44 * q := mul_left_cancel₀ (show (16 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-64) * f0 + (-48) * k2 + (-96) * k3 + (-128) * k4 + (-64) * k6 + (-80) * r0 + (-32) * hw)
  have e6 : x 6 = 0 * w + 2 * q := by linear_combination k6
  have e7 : x 7 = 1 * w + 0 * q := by linear_combination hw
  clear s0 f0 k2 k3 k4 k6 r0 hw
  have hw2 : w = 21 * q ∨ (21 * q < w ∧ w < 22 * q) ∨ w = 22 * q := by omega
  rcases hw2 with hw2 | hw2 | hw2
  · have hx := eq_affine (z := 0) (![-28, 0, 2, 2, 2, 2, 2, 21] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -28 * q + 0 * 0 by omega) (show x 1 = 0 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 2 * q + 0 * 0 by omega) (show x 7 = 21 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - 21 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = 21 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![-28, 0, 2, 2, 2, 2, 2, 21] : Fin 8 → ℤ) (![0, 2, 0, 0, 0, -2, 0, 1] : Fin 8 → ℤ) (show x 0 = -28 * q + 0 * z by omega) (show x 1 = 0 * q + 2 * z by omega) (show x 2 = 2 * q + 0 * z by omega) (show x 3 = 2 * q + 0 * z by omega) (show x 4 = 2 * q + 0 * z by omega) (show x 5 = 2 * q + -2 * z by omega) (show x 6 = 2 * q + 0 * z by omega) (show x 7 = 21 * q + 1 * z by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)
  · have hx := eq_affine (z := 0) (![-28, 2, 2, 2, 2, 0, 2, 22] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -28 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 0 * q + 0 * 0 by omega) (show x 6 = 2 * q + 0 * 0 by omega) (show x 7 = 22 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 2 (0) (-30) 1 (by decide +kernel)

theorem bad13_3_47 : Bad13 0 7 [1, 0, 1, 1, 1, 0, 0, 0] 60075 := by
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
  have hx := eq_affine (z := 0) (![-30, 2, 2, 2, 2, 2, 2, 20] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -30 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 2 * q + 0 * 0 by omega) (show x 7 = 20 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 2 (0) (-30) 1 (by decide +kernel)

theorem bad13_3_48 : Bad13 0 7 [1, 0, 1, 1, 1, 0, 0, 0] 51883 := by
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
  have hx := eq_affine (z := 0) (![-30, 2, 2, 2, 2, 2, 0, 24] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -30 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 0 * q + 0 * 0 by omega) (show x 7 = 24 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 2 (0) (-32) 1 (by decide +kernel)

theorem bad13_3_49 : Bad13 0 7 [1, 1, 1, 1, 0, 0, 0, 0] 60075 := by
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
  have hx := eq_affine (z := 0) (![-30, 2, 2, 2, 2, 2, 2, 20] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -30 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 2 * q + 0 * 0 by omega) (show x 7 = 20 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 2 (0) (-30) 1 (by decide +kernel)

theorem bad13_3_50 : Bad13 0 7 [1, 1, 1, 1, 0, 0, 0, 0] 60067 := by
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
  have hx := eq_affine (z := 0) (![-28, 0, 2, 2, 2, 2, 2, 21] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -28 * q + 0 * 0 by omega) (show x 1 = 0 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 2 * q + 0 * 0 by omega) (show x 7 = 21 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact h.not_jump H hl hg hg₂ (by decide +kernel)

theorem bad13_3_51 : Bad13 0 7 [1, 1, 1, 1, 0, 0, 0, 0] 51883 := by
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
  have hx := eq_affine (z := 0) (![-30, 2, 2, 2, 2, 2, 0, 24] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -30 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 0 * q + 0 * 0 by omega) (show x 7 = 24 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 2 (0) (-32) 1 (by decide +kernel)

theorem bad13_3_52 : Bad13 0 7 [1, 1, 1, 1, 0, 0, 0, 0] 17180457647 := by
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
  obtain ⟨w, hw⟩ : ∃ w, x 7 = 3 * w + 0 * q := ⟨(x 7 - 0 * q) / 3, by omega⟩
  rw [show ((13 - 1 : ℕ) : ℤ) = 12 from rfl] at f0
  have e0 : x 0 = -2 * w + -14 * q := mul_left_cancel₀ (show (48 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-16) * f0 + (-96) * k2 + (-144) * k3 + (-128) * k4 + (-96) * k5 + (-64) * r0 + (-32) * hw)
  have e1 : x 1 = 2 * w + -14 * q := mul_left_cancel₀ (show (48 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 64 * f0 + 48 * k2 + 96 * k3 + 128 * k4 + 96 * k5 + 64 * r0 + 32 * hw)
  have e2 : x 2 = 0 * w + 2 * q := by linear_combination k2
  have e3 : x 3 = 0 * w + 2 * q := by linear_combination k3
  have e4 : x 4 = 0 * w + 2 * q := by linear_combination k4
  have e5 : x 5 = 0 * w + 2 * q := by linear_combination k5
  have e6 : x 6 = -2 * w + 16 * q := mul_left_cancel₀ (show (48 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-64) * f0 + (-48) * k2 + (-96) * k3 + (-128) * k4 + (-96) * k5 + (-16) * r0 + (-32) * hw)
  have e7 : x 7 = 3 * w + 0 * q := by linear_combination hw
  clear s0 f0 k2 k3 k4 k5 r0 hw
  have hw2 : w = 7 * q ∨ (7 * q < w ∧ w < 8 * q) ∨ w = 8 * q := by omega
  rcases hw2 with hw2 | hw2 | hw2
  · have hx := eq_affine (z := 0) (![-28, 0, 2, 2, 2, 2, 2, 21] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -28 * q + 0 * 0 by omega) (show x 1 = 0 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 2 * q + 0 * 0 by omega) (show x 7 = 21 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - 7 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = 7 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![-28, 0, 2, 2, 2, 2, 2, 21] : Fin 8 → ℤ) (![-2, 2, 0, 0, 0, 0, -2, 3] : Fin 8 → ℤ) (show x 0 = -28 * q + -2 * z by omega) (show x 1 = 0 * q + 2 * z by omega) (show x 2 = 2 * q + 0 * z by omega) (show x 3 = 2 * q + 0 * z by omega) (show x 4 = 2 * q + 0 * z by omega) (show x 5 = 2 * q + 0 * z by omega) (show x 6 = 2 * q + -2 * z by omega) (show x 7 = 21 * q + 3 * z by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)
  · have hx := eq_affine (z := 0) (![-30, 2, 2, 2, 2, 2, 0, 24] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -30 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 0 * q + 0 * 0 by omega) (show x 7 = 24 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 2 (0) (-32) 1 (by decide +kernel)

theorem bad13_3_53 : Bad13 0 7 [1, 0, 1, 1, 1, 1, 0, 0] 60075 := by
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
  have hx := eq_affine (z := 0) (![-32, 2, 2, 2, 2, 2, 2, 24] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -32 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 2 * q + 0 * 0 by omega) (show x 7 = 24 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 2 (0) (-34) 1 (by decide +kernel)

theorem bad13_3_54 : Bad13 0 7 [1, 1, 1, 1, 1, 0, 0, 0] 60075 := by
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
  have hx := eq_affine (z := 0) (![-32, 2, 2, 2, 2, 2, 2, 24] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = -32 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 2 * q + 0 * 0 by omega) (show x 7 = 24 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 0 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 2 (0) (-34) 1 (by decide +kernel)

theorem bad13_4_0 : Bad13 1 7 [0, 1, 0, 0, 0, 0, 0, 0] 60078 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 3, 2, 2, 2, 2, 2, 3], []) by decide +kernel)
  have s0 := sum13_1 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 2 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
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
  have hx := eq_affine (z := 0) (![2, -24, 2, 2, 2, 2, 2, 26] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = -24 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 2 * q + 0 * 0 by omega) (show x 7 = 26 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 1 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 3 (0) (-10) 7 (by decide +kernel)

theorem bad13_4_1 : Bad13 1 7 [0, 1, 0, 0, 0, 0, 0, 0] 60076 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([0, 3, 2, 2, 2, 2, 2, 3], []) by decide +kernel)
  have s0 := sum13_1 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 0 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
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
  omega

theorem bad13_4_2 : Bad13 1 7 [0, 1, 0, 0, 0, 0, 0, 0] 51886 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 3, 2, 2, 2, 2, 0, 3], []) by decide +kernel)
  have s0 := sum13_1 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 2 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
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
  have hx := eq_affine (z := 0) (![2, -24, 2, 2, 2, 2, 0, 30] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = -24 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 0 * q + 0 * 0 by omega) (show x 7 = 30 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 1 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact h.not_jump H hl hg hg₂ (by decide +kernel)

theorem bad13_4_3 : Bad13 1 7 [0, 1, 0, 0, 0, 0, 0, 0] 17179998895 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 3, 2, 2, 2, 2, 3, 3], [[1, 0, 0, 0, 0, 0, 1, 0]]) by decide +kernel)
  have s0 := sum13_1 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have p0 := h.nonneg 0 (by decide)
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
  have r0 := hr [1, 0, 0, 0, 0, 0, 1, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0
  obtain ⟨w, hw⟩ : ∃ w, x 7 = 1 * w + 0 * q := ⟨(x 7 - 0 * q) / 1, by omega⟩
  rw [show ((13 - 1 : ℕ) : ℤ) = 12 from rfl] at f0
  have e0 : x 0 = 3 * w + -88 * q := mul_left_cancel₀ (show (7 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 56 * f0 + 70 * k2 + 105 * k3 + 84 * k4 + 63 * k5 + 42 * r0 + 21 * hw)
  have e1 : x 1 = 0 * w + -24 * q := by linear_combination f0
  have e2 : x 2 = 0 * w + 2 * q := by linear_combination k2
  have e3 : x 3 = 0 * w + 2 * q := by linear_combination k3
  have e4 : x 4 = 0 * w + 2 * q := by linear_combination k4
  have e5 : x 5 = 0 * w + 2 * q := by linear_combination k5
  have e6 : x 6 = -3 * w + 90 * q := mul_left_cancel₀ (show (7 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-56) * f0 + (-70) * k2 + (-105) * k3 + (-84) * k4 + (-63) * k5 + (-35) * r0 + (-21) * hw)
  have e7 : x 7 = 1 * w + 0 * q := by linear_combination hw
  clear s0 f0 k2 k3 k4 k5 r0 hw
  have hw2 : (29 * q < w ∧ w < 30 * q) ∨ w = 30 * q := by omega
  rcases hw2 with hw2 | hw2
  · obtain ⟨z, hz⟩ : ∃ z, z = w - 29 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = 29 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![-1, -24, 2, 2, 2, 2, 3, 29] : Fin 8 → ℤ) (![3, 0, 0, 0, 0, 0, -3, 1] : Fin 8 → ℤ) (show x 0 = -1 * q + 3 * z by omega) (show x 1 = -24 * q + 0 * z by omega) (show x 2 = 2 * q + 0 * z by omega) (show x 3 = 2 * q + 0 * z by omega) (show x 4 = 2 * q + 0 * z by omega) (show x 5 = 2 * q + 0 * z by omega) (show x 6 = 3 * q + -3 * z by omega) (show x 7 = 29 * q + 1 * z by omega)
    have H : Hyp 13 i 8 1 7 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)
  · have hx := eq_affine (z := 0) (![2, -24, 2, 2, 2, 2, 0, 30] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = -24 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 0 * q + 0 * 0 by omega) (show x 7 = 30 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 1 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)

theorem bad13_4_4 : Bad13 1 7 [0, 1, 0, 1, 0, 0, 0, 0] 60078 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 3, 2, 2, 2, 2, 2, 3], []) by decide +kernel)
  have s0 := sum13_1 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 2 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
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
  omega

theorem bad13_5_0 : Bad13 5 7 [0, 0, 0, 0, 0, 1, 0, 0] 61098 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 2, 2, 2, 2, 3, 2, 3], []) by decide +kernel)
  have s0 := sum13_5 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 2 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have p7 := h.nonneg 7 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![2, 2, 2, 2, 2, -24, 2, 38] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = -24 * q + 0 * 0 by omega) (show x 6 = 2 * q + 0 * 0 by omega) (show x 7 = 38 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 5 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact h.not_jump H hl hg hg₂ (by decide +kernel)

theorem bad13_6_0 : Bad13 6 0 [1, 0, 1, 1, 1, 1, 1, 0] 47787 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 2, 2, 2, 2, 2, 3, 2], []) by decide +kernel)
  have s0 := sum13_6 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have p0 := h.nonneg 0 (by decide)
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
  have k7 : x 7 = 2 * q := hk 7 (by decide)
  have p7 := h.nonneg 7 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  omega

theorem bad13_7_0 : Bad13 6 5 [0, 0, 0, 0, 0, 1, 1, 0] 48810 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 2, 2, 2, 2, 3, 3, 2], []) by decide +kernel)
  have s0 := sum13_6 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 2 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have k7 : x 7 = 2 * q := hk 7 (by decide)
  have p7 := h.nonneg 7 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![2, 2, 2, 2, 2, 29, -53, 2] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 29 * q + 0 * 0 by omega) (show x 6 = -53 * q + 0 * 0 by omega) (show x 7 = 2 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 6 5 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact h.not_jump H hl hg hg₂ (by decide +kernel)

theorem bad13_8_0 : Bad13 6 7 [0, 0, 0, 0, 0, 0, 1, 0] 64170 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 2, 2, 2, 2, 2, 3, 3], []) by decide +kernel)
  have s0 := sum13_6 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 2 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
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
  have p7 := h.nonneg 7 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![2, 2, 2, 2, 2, 2, -24, 16] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = -24 * q + 0 * 0 by omega) (show x 7 = 16 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 6 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 3 (0) (-8) 1 (by decide +kernel)

theorem bad13_8_1 : Bad13 6 7 [0, 0, 0, 0, 0, 0, 1, 0] 64168 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([0, 2, 2, 2, 2, 2, 3, 3], []) by decide +kernel)
  have s0 := sum13_6 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 0 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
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
  have p7 := h.nonneg 7 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  omega

theorem bad13_8_2 : Bad13 6 7 [0, 0, 0, 0, 0, 0, 1, 0] 64162 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 0, 2, 2, 2, 2, 3, 3], []) by decide +kernel)
  have s0 := sum13_6 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 2 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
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
  have p7 := h.nonneg 7 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![2, 0, 2, 2, 2, 2, -24, 20] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 0 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = -24 * q + 0 * 0 by omega) (show x 7 = 20 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 6 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 3 (0) (-10) 1 (by decide +kernel)

theorem bad13_8_3 : Bad13 6 7 [0, 0, 0, 0, 0, 0, 1, 0] 653999 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 3, 2, 2, 2, 2, 3, 3], [[1, 1, 0, 0, 0, 0, 0, 0]]) by decide +kernel)
  have s0 := sum13_6 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have p0 := h.nonneg 0 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p7 := h.nonneg 7 (by decide)
  have r0 := hr [1, 1, 0, 0, 0, 0, 0, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0
  obtain ⟨w, hw⟩ : ∃ w, x 7 = 2 * w + 0 * q := ⟨(x 7 - 0 * q) / 2, by omega⟩
  rw [show ((13 - 1 : ℕ) : ℤ) = 12 from rfl] at f0
  have e0 : x 0 = 3 * w + -28 * q := mul_left_cancel₀ (show (18 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 54 * f0 + 72 * k2 + 108 * k3 + 90 * k4 + 72 * k5 + 54 * r0 + 27 * hw)
  have e1 : x 1 = -3 * w + 30 * q := mul_left_cancel₀ (show (18 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-54) * f0 + (-72) * k2 + (-108) * k3 + (-90) * k4 + (-72) * k5 + (-36) * r0 + (-27) * hw)
  have e2 : x 2 = 0 * w + 2 * q := by linear_combination k2
  have e3 : x 3 = 0 * w + 2 * q := by linear_combination k3
  have e4 : x 4 = 0 * w + 2 * q := by linear_combination k4
  have e5 : x 5 = 0 * w + 2 * q := by linear_combination k5
  have e6 : x 6 = 0 * w + -24 * q := by linear_combination f0
  have e7 : x 7 = 2 * w + 0 * q := by linear_combination hw
  clear s0 f0 k2 k3 k4 k5 r0 hw
  have hw2 : (9 * q < w ∧ w < 10 * q) ∨ w = 10 * q := by omega
  rcases hw2 with hw2 | hw2
  · obtain ⟨z, hz⟩ : ∃ z, z = w - 9 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = 9 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![-1, 3, 2, 2, 2, 2, -24, 18] : Fin 8 → ℤ) (![3, -3, 0, 0, 0, 0, 0, 2] : Fin 8 → ℤ) (show x 0 = -1 * q + 3 * z by omega) (show x 1 = 3 * q + -3 * z by omega) (show x 2 = 2 * q + 0 * z by omega) (show x 3 = 2 * q + 0 * z by omega) (show x 4 = 2 * q + 0 * z by omega) (show x 5 = 2 * q + 0 * z by omega) (show x 6 = -24 * q + 0 * z by omega) (show x 7 = 18 * q + 2 * z by omega)
    have H : Hyp 13 i 8 6 7 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)
  · have hx := eq_affine (z := 0) (![2, 0, 2, 2, 2, 2, -24, 20] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 0 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = -24 * q + 0 * 0 by omega) (show x 7 = 20 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 6 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 3 (0) (-10) 1 (by decide +kernel)

theorem bad13_8_4 : Bad13 6 7 [0, 0, 0, 0, 0, 0, 1, 0] 64138 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 2, 0, 2, 2, 2, 3, 3], []) by decide +kernel)
  have s0 := sum13_6 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 2 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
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
  have p7 := h.nonneg 7 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  omega

theorem bad13_8_5 : Bad13 6 7 [0, 0, 0, 0, 0, 0, 1, 0] 62122 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 2, 2, 2, 2, 0, 3, 3], []) by decide +kernel)
  have s0 := sum13_6 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 2 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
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
  have p7 := h.nonneg 7 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  omega

theorem bad13_8_6 : Bad13 6 7 [0, 0, 0, 0, 0, 0, 1, 0] 63658 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 2, 2, 2, 0, 2, 3, 3], []) by decide +kernel)
  have s0 := sum13_6 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 2 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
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
  have p7 := h.nonneg 7 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  omega

theorem bad13_8_7 : Bad13 6 7 [0, 0, 0, 0, 0, 0, 1, 0] 64160 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([0, 0, 2, 2, 2, 2, 3, 3], []) by decide +kernel)
  have s0 := sum13_6 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 0 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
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
  have p7 := h.nonneg 7 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  omega

theorem bad13_8_8 : Bad13 6 7 [0, 0, 0, 0, 0, 0, 1, 0] 62120 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([0, 2, 2, 2, 2, 0, 3, 3], []) by decide +kernel)
  have s0 := sum13_6 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 0 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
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
  have p7 := h.nonneg 7 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![0, 2, 2, 2, 2, 0, -24, 24] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 0 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 0 * q + 0 * 0 by omega) (show x 6 = -24 * q + 0 * 0 by omega) (show x 7 = 24 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 6 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 3 (0) (-12) 1 (by decide +kernel)

theorem bad13_8_9 : Bad13 6 7 [0, 0, 0, 0, 0, 0, 1, 0] 40532396914900907 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 2, 2, 2, 3, 3, 3, 3], [[1, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 1, 0, 0]]) by decide +kernel)
  have s0 := sum13_6 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have p0 := h.nonneg 0 (by decide)
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p7 := h.nonneg 7 (by decide)
  have r0 := hr [1, 0, 0, 0, 1, 0, 0, 0] (by decide) rfl
  have r1 := hr [0, 0, 0, 0, 1, 1, 0, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0 r1
  obtain ⟨w, hw⟩ : ∃ w, x 7 = 2 * w + 0 * q := ⟨(x 7 - 0 * q) / 2, by omega⟩
  rw [show ((13 - 1 : ℕ) : ℤ) = 12 from rfl] at f0
  have e0 : x 0 = -3 * w + 36 * q := mul_left_cancel₀ (show (18 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-54) * f0 + (-54) * k1 + (-72) * k2 + (-108) * k3 + (-18) * r0 + (-72) * r1 + (-27) * hw)
  have e1 : x 1 = 0 * w + 2 * q := by linear_combination k1
  have e2 : x 2 = 0 * w + 2 * q := by linear_combination k2
  have e3 : x 3 = 0 * w + 2 * q := by linear_combination k3
  have e4 : x 4 = 3 * w + -34 * q := mul_left_cancel₀ (show (18 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 54 * f0 + 54 * k1 + 72 * k2 + 108 * k3 + 36 * r0 + 72 * r1 + 27 * hw)
  have e5 : x 5 = -3 * w + 36 * q := mul_left_cancel₀ (show (18 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-54) * f0 + (-54) * k1 + (-72) * k2 + (-108) * k3 + (-36) * r0 + (-54) * r1 + (-27) * hw)
  have e6 : x 6 = 0 * w + -24 * q := by linear_combination f0
  have e7 : x 7 = 2 * w + 0 * q := by linear_combination hw
  clear s0 f0 k1 k2 k3 r0 r1 hw
  have hw2 : (11 * q < w ∧ w < 12 * q) ∨ w = 12 * q := by omega
  rcases hw2 with hw2 | hw2
  · obtain ⟨z, hz⟩ : ∃ z, z = w - 11 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = 11 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![3, 2, 2, 2, -1, 3, -24, 22] : Fin 8 → ℤ) (![-3, 0, 0, 0, 3, -3, 0, 2] : Fin 8 → ℤ) (show x 0 = 3 * q + -3 * z by omega) (show x 1 = 2 * q + 0 * z by omega) (show x 2 = 2 * q + 0 * z by omega) (show x 3 = 2 * q + 0 * z by omega) (show x 4 = -1 * q + 3 * z by omega) (show x 5 = 3 * q + -3 * z by omega) (show x 6 = -24 * q + 0 * z by omega) (show x 7 = 22 * q + 2 * z by omega)
    have H : Hyp 13 i 8 6 7 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)
  · have hx := eq_affine (z := 0) (![0, 2, 2, 2, 2, 0, -24, 24] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 0 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 0 * q + 0 * 0 by omega) (show x 6 = -24 * q + 0 * 0 by omega) (show x 7 = 24 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 6 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 3 (0) (-12) 1 (by decide +kernel)

theorem bad13_8_10 : Bad13 6 7 [0, 0, 0, 0, 0, 0, 1, 0] 64136 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([0, 2, 0, 2, 2, 2, 3, 3], []) by decide +kernel)
  have s0 := sum13_6 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 0 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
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
  have p7 := h.nonneg 7 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![0, 2, 0, 2, 2, 2, -24, 24] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 0 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 0 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = -24 * q + 0 * 0 by omega) (show x 7 = 24 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 6 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact h.not_jump H hl hg hg₂ (by decide +kernel)

theorem bad13_8_11 : Bad13 6 7 [0, 0, 0, 0, 0, 0, 1, 0] 64042 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 2, 2, 0, 2, 2, 3, 3], []) by decide +kernel)
  have s0 := sum13_6 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 2 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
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
  have p7 := h.nonneg 7 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![2, 2, 2, 0, 2, 2, -24, 24] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 0 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = -24 * q + 0 * 0 by omega) (show x 7 = 24 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 6 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 3 (0) (-12) 1 (by decide +kernel)

theorem bad13_8_12 : Bad13 6 7 [0, 0, 0, 0, 0, 0, 1, 0] 633318731283195 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 2, 3, 3, 2, 2, 3, 3], [[1, 0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0, 0, 0]]) by decide +kernel)
  have s0 := sum13_6 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have p0 := h.nonneg 0 (by decide)
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p7 := h.nonneg 7 (by decide)
  have r0 := hr [1, 0, 0, 1, 0, 0, 0, 0] (by decide) rfl
  have r1 := hr [0, 0, 1, 1, 0, 0, 0, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0 r1
  obtain ⟨w, hw⟩ : ∃ w, x 3 = 1 * w + 0 * q := ⟨(x 3 - 0 * q) / 1, by omega⟩
  rw [show ((13 - 1 : ℕ) : ℤ) = 12 from rfl] at f0
  have e0 : x 0 = -1 * w + 2 * q := by linear_combination r0 + (-1) * hw
  have e1 : x 1 = 0 * w + 2 * q := by linear_combination k1
  have e2 : x 2 = -1 * w + 2 * q := by linear_combination r1 + (-1) * hw
  have e3 : x 3 = 1 * w + 0 * q := by linear_combination hw
  have e4 : x 4 = 0 * w + 2 * q := by linear_combination k4
  have e5 : x 5 = 0 * w + 2 * q := by linear_combination k5
  have e6 : x 6 = 0 * w + -24 * q := by linear_combination f0
  have e7 : x 7 = 0 * w + 24 * q := mul_left_cancel₀ (show (27 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-54) * f0 + (-54) * k1 + (-90) * k4 + (-72) * k5 + (-36) * r0 + (-72) * r1)
  clear s0 f0 k1 k4 k5 r0 r1 hw
  have hw2 : w = 0 * q ∨ (0 * q < w ∧ w < 1 * q) ∨ w = 1 * q ∨ (1 * q < w ∧ w < 2 * q) ∨ w = 2 * q := by omega
  rcases hw2 with hw2 | hw2 | hw2 | hw2 | hw2
  · have hx := eq_affine (z := 0) (![2, 2, 2, 0, 2, 2, -24, 24] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 0 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = -24 * q + 0 * 0 by omega) (show x 7 = 24 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 6 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 3 (0) (-12) 1 (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - 0 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = 0 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![2, 2, 2, 0, 2, 2, -24, 24] : Fin 8 → ℤ) (![-1, 0, -1, 1, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + -1 * z by omega) (show x 1 = 2 * q + 0 * z by omega) (show x 2 = 2 * q + -1 * z by omega) (show x 3 = 0 * q + 1 * z by omega) (show x 4 = 2 * q + 0 * z by omega) (show x 5 = 2 * q + 0 * z by omega) (show x 6 = -24 * q + 0 * z by omega) (show x 7 = 24 * q + 0 * z by omega)
    have H : Hyp 13 i 8 6 7 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)
  · have hx := eq_affine (z := 0) (![1, 2, 1, 1, 2, 2, -24, 24] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 1 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 1 * q + 0 * 0 by omega) (show x 3 = 1 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = -24 * q + 0 * 0 by omega) (show x 7 = 24 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 6 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - 1 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = 1 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![1, 2, 1, 1, 2, 2, -24, 24] : Fin 8 → ℤ) (![-1, 0, -1, 1, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 1 * q + -1 * z by omega) (show x 1 = 2 * q + 0 * z by omega) (show x 2 = 1 * q + -1 * z by omega) (show x 3 = 1 * q + 1 * z by omega) (show x 4 = 2 * q + 0 * z by omega) (show x 5 = 2 * q + 0 * z by omega) (show x 6 = -24 * q + 0 * z by omega) (show x 7 = 24 * q + 0 * z by omega)
    have H : Hyp 13 i 8 6 7 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)
  · have hx := eq_affine (z := 0) (![0, 2, 0, 2, 2, 2, -24, 24] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 0 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 0 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = -24 * q + 0 * 0 by omega) (show x 7 = 24 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 6 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)

theorem bad13_8_13 : Bad13 6 7 [0, 0, 0, 0, 0, 0, 1, 0] 62114 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 0, 2, 2, 2, 0, 3, 3], []) by decide +kernel)
  have s0 := sum13_6 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 2 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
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
  have p7 := h.nonneg 7 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  omega

theorem bad13_8_14 : Bad13 6 7 [0, 0, 0, 0, 0, 0, 1, 0] 63656 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([0, 2, 2, 2, 0, 2, 3, 3], []) by decide +kernel)
  have s0 := sum13_6 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 0 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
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
  have p7 := h.nonneg 7 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  omega

theorem bad13_8_15 : Bad13 6 7 [0, 0, 0, 0, 0, 0, 1, 0] 5066549614476267 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 2, 2, 3, 3, 2, 3, 3], [[1, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 1, 0, 0, 0]]) by decide +kernel)
  have s0 := sum13_6 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have p0 := h.nonneg 0 (by decide)
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p7 := h.nonneg 7 (by decide)
  have r0 := hr [1, 0, 0, 1, 0, 0, 0, 0] (by decide) rfl
  have r1 := hr [0, 0, 0, 1, 1, 0, 0, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0 r1
  obtain ⟨w, hw⟩ : ∃ w, x 7 = 2 * w + 0 * q := ⟨(x 7 - 0 * q) / 2, by omega⟩
  rw [show ((13 - 1 : ℕ) : ℤ) = 12 from rfl] at f0
  have e0 : x 0 = -3 * w + 38 * q := mul_left_cancel₀ (show (18 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-54) * f0 + (-54) * k1 + (-72) * k2 + (-72) * k5 + (-18) * r0 + (-90) * r1 + (-27) * hw)
  have e1 : x 1 = 0 * w + 2 * q := by linear_combination k1
  have e2 : x 2 = 0 * w + 2 * q := by linear_combination k2
  have e3 : x 3 = 3 * w + -36 * q := mul_left_cancel₀ (show (18 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 54 * f0 + 54 * k1 + 72 * k2 + 72 * k5 + 36 * r0 + 90 * r1 + 27 * hw)
  have e4 : x 4 = -3 * w + 38 * q := mul_left_cancel₀ (show (18 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-54) * f0 + (-54) * k1 + (-72) * k2 + (-72) * k5 + (-36) * r0 + (-72) * r1 + (-27) * hw)
  have e5 : x 5 = 0 * w + 2 * q := by linear_combination k5
  have e6 : x 6 = 0 * w + -24 * q := by linear_combination f0
  have e7 : x 7 = 2 * w + 0 * q := by linear_combination hw
  clear s0 f0 k1 k2 k5 r0 r1 hw
  have hw2 : w = 12 * q ∨ (12 * q < w ∧ w < 13 * q) := by omega
  rcases hw2 with hw2 | hw2
  · have hx := eq_affine (z := 0) (![2, 2, 2, 0, 2, 2, -24, 24] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 0 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = -24 * q + 0 * 0 by omega) (show x 7 = 24 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 6 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 3 (0) (-12) 1 (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - 12 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = 12 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![2, 2, 2, 0, 2, 2, -24, 24] : Fin 8 → ℤ) (![-3, 0, 0, 3, -3, 0, 0, 2] : Fin 8 → ℤ) (show x 0 = 2 * q + -3 * z by omega) (show x 1 = 2 * q + 0 * z by omega) (show x 2 = 2 * q + 0 * z by omega) (show x 3 = 0 * q + 3 * z by omega) (show x 4 = 2 * q + -3 * z by omega) (show x 5 = 2 * q + 0 * z by omega) (show x 6 = -24 * q + 0 * z by omega) (show x 7 = 24 * q + 2 * z by omega)
    have H : Hyp 13 i 8 6 7 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)

theorem bad13_8_16 : Bad13 6 7 [0, 0, 0, 0, 0, 0, 1, 0] 680020778045624631820207 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 3, 2, 2, 3, 3, 3, 3], [[1, 1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 1, 0, 0]]) by decide +kernel)
  have s0 := sum13_6 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have p0 := h.nonneg 0 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p7 := h.nonneg 7 (by decide)
  have r0 := hr [1, 1, 0, 0, 0, 0, 0, 0] (by decide) rfl
  have r1 := hr [0, 1, 0, 0, 1, 0, 0, 0] (by decide) rfl
  have r2 := hr [0, 0, 0, 0, 1, 1, 0, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0 r1 r2
  omega

theorem bad13_8_17 : Bad13 6 7 [0, 0, 0, 0, 0, 0, 1, 0] 10643771963849142565627 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 2, 3, 3, 2, 2, 3, 3], [[1, 0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0, 0, 0], [1, 0, 1, 1, 0, 0, 0, 0]]) by decide +kernel)
  have s0 := sum13_6 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have p0 := h.nonneg 0 (by decide)
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p7 := h.nonneg 7 (by decide)
  have r0 := hr [1, 0, 0, 1, 0, 0, 0, 0] (by decide) rfl
  have r1 := hr [0, 0, 1, 1, 0, 0, 0, 0] (by decide) rfl
  have r2 := hr [1, 0, 1, 1, 0, 0, 0, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0 r1 r2
  have hx := eq_affine (z := 0) (![0, 2, 0, 2, 2, 2, -24, 24] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 0 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 0 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = -24 * q + 0 * 0 by omega) (show x 7 = 24 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 6 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact h.not_jump H hl hg hg₂ (by decide +kernel)

theorem bad13_8_18 : Bad13 6 7 [0, 0, 0, 0, 0, 0, 1, 0] 64130 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 0, 0, 2, 2, 2, 3, 3], []) by decide +kernel)
  have s0 := sum13_6 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 2 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
  have k1 : x 1 = 0 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 0 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p7 := h.nonneg 7 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  omega

theorem bad13_8_19 : Bad13 6 7 [0, 0, 0, 0, 0, 0, 1, 0] 62090 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 2, 0, 2, 2, 0, 3, 3], []) by decide +kernel)
  have s0 := sum13_6 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 2 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 0 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 0 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p7 := h.nonneg 7 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  omega

theorem bad13_8_20 : Bad13 6 7 [0, 0, 0, 0, 0, 0, 1, 0] 680020778107197286645691 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 2, 3, 2, 3, 3, 3, 3], [[1, 0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 1, 0, 0]]) by decide +kernel)
  have s0 := sum13_6 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have p0 := h.nonneg 0 (by decide)
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p7 := h.nonneg 7 (by decide)
  have r0 := hr [1, 0, 1, 0, 0, 0, 0, 0] (by decide) rfl
  have r1 := hr [0, 0, 1, 0, 1, 0, 0, 0] (by decide) rfl
  have r2 := hr [0, 0, 0, 0, 1, 1, 0, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0 r1 r2
  obtain ⟨w, hw⟩ : ∃ w, x 7 = 2 * w + 0 * q := ⟨(x 7 - 0 * q) / 2, by omega⟩
  rw [show ((13 - 1 : ℕ) : ℤ) = 12 from rfl] at f0
  have e0 : x 0 = 3 * w + -38 * q := mul_left_cancel₀ (show (18 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 54 * f0 + 54 * k1 + 108 * k3 + 54 * r0 + 18 * r1 + 72 * r2 + 27 * hw)
  have e1 : x 1 = 0 * w + 2 * q := by linear_combination k1
  have e2 : x 2 = -3 * w + 40 * q := mul_left_cancel₀ (show (18 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-54) * f0 + (-54) * k1 + (-108) * k3 + (-36) * r0 + (-18) * r1 + (-72) * r2 + (-27) * hw)
  have e3 : x 3 = 0 * w + 2 * q := by linear_combination k3
  have e4 : x 4 = 3 * w + -38 * q := mul_left_cancel₀ (show (18 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 54 * f0 + 54 * k1 + 108 * k3 + 36 * r0 + 36 * r1 + 72 * r2 + 27 * hw)
  have e5 : x 5 = -3 * w + 40 * q := mul_left_cancel₀ (show (18 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-54) * f0 + (-54) * k1 + (-108) * k3 + (-36) * r0 + (-36) * r1 + (-54) * r2 + (-27) * hw)
  have e6 : x 6 = 0 * w + -24 * q := by linear_combination f0
  have e7 : x 7 = 2 * w + 0 * q := by linear_combination hw
  clear s0 f0 k1 k3 r0 r1 r2 hw
  have hw2 : (12 * q < w ∧ w < 13 * q) ∨ w = 13 * q ∨ (13 * q < w ∧ w < 14 * q) := by omega
  rcases hw2 with hw2 | hw2 | hw2
  · obtain ⟨z, hz⟩ : ∃ z, z = w - 12 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = 12 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![-2, 2, 4, 2, -2, 4, -24, 24] : Fin 8 → ℤ) (![3, 0, -3, 0, 3, -3, 0, 2] : Fin 8 → ℤ) (show x 0 = -2 * q + 3 * z by omega) (show x 1 = 2 * q + 0 * z by omega) (show x 2 = 4 * q + -3 * z by omega) (show x 3 = 2 * q + 0 * z by omega) (show x 4 = -2 * q + 3 * z by omega) (show x 5 = 4 * q + -3 * z by omega) (show x 6 = -24 * q + 0 * z by omega) (show x 7 = 24 * q + 2 * z by omega)
    have H : Hyp 13 i 8 6 7 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)
  · have hx := eq_affine (z := 0) (![1, 2, 1, 2, 1, 1, -24, 26] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 1 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 1 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 1 * q + 0 * 0 by omega) (show x 5 = 1 * q + 0 * 0 by omega) (show x 6 = -24 * q + 0 * 0 by omega) (show x 7 = 26 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 6 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 2 (0) (-10) 1 (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - 13 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = 13 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![1, 2, 1, 2, 1, 1, -24, 26] : Fin 8 → ℤ) (![3, 0, -3, 0, 3, -3, 0, 2] : Fin 8 → ℤ) (show x 0 = 1 * q + 3 * z by omega) (show x 1 = 2 * q + 0 * z by omega) (show x 2 = 1 * q + -3 * z by omega) (show x 3 = 2 * q + 0 * z by omega) (show x 4 = 1 * q + 3 * z by omega) (show x 5 = 1 * q + -3 * z by omega) (show x 6 = -24 * q + 0 * z by omega) (show x 7 = 26 * q + 2 * z by omega)
    have H : Hyp 13 i 8 6 7 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact h.not_jump H hl hg hg₂ (by decide +kernel)

theorem bad13_8_21 : Bad13 6 7 [0, 0, 0, 0, 0, 0, 1, 0] 10772899172365109885694 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 3, 3, 3, 2, 2, 3, 3], [[0, 1, 0, 1, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0, 0, 0], [0, 1, 1, 1, 0, 0, 0, 0]]) by decide +kernel)
  have s0 := sum13_6 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 2 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p7 := h.nonneg 7 (by decide)
  have r0 := hr [0, 1, 0, 1, 0, 0, 0, 0] (by decide) rfl
  have r1 := hr [0, 0, 1, 1, 0, 0, 0, 0] (by decide) rfl
  have r2 := hr [0, 1, 1, 1, 0, 0, 0, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0 r1 r2
  omega

end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
