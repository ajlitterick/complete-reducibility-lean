/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.E8Thirteen.InitialCases5

/-!
# Type `E₈` in characteristic `13`, group 5, cases 25–36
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

theorem bad13_10_14 : Bad13 7 6 [0, 0, 0, 0, 0, 0, 1, 1] 63656 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([0, 2, 2, 2, 0, 2, 3, 3], []) by decide +kernel)
  have s0 := sum13_7 S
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
  have p6 := h.nonneg 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![0, 2, 2, 2, 0, 2, 14, -38] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 0 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 0 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 14 * q + 0 * 0 by omega) (show x 7 = -38 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 1 (0) (-38) 1 (by decide +kernel)

theorem bad13_10_15 : Bad13 7 6 [0, 0, 0, 0, 0, 0, 1, 1] 5066549614476267 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 2, 2, 3, 3, 2, 3, 3], [[1, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 1, 0, 0, 0]]) by decide +kernel)
  have s0 := sum13_7 S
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
  have p6 := h.nonneg 6 (by decide)
  have r0 := hr [1, 0, 0, 1, 0, 0, 0, 0] (by decide) rfl
  have r1 := hr [0, 0, 0, 1, 1, 0, 0, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0 r1
  obtain ⟨w, hw⟩ : ∃ w, x 7 = 1 * w + 0 * q := ⟨(x 7 - 0 * q) / 1, by omega⟩
  rw [show ((13 - 1 : ℕ) : ℤ) = 12 from rfl] at f0
  have e0 : x 0 = 1 * w + 38 * q := mul_left_cancel₀ (show (28 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-84) * f0 + (-84) * k1 + (-112) * k2 + (-112) * k5 + (-28) * r0 + (-140) * r1 + 28 * hw)
  have e1 : x 1 = 0 * w + 2 * q := by linear_combination k1
  have e2 : x 2 = 0 * w + 2 * q := by linear_combination k2
  have e3 : x 3 = -1 * w + -36 * q := mul_left_cancel₀ (show (28 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 84 * f0 + 84 * k1 + 112 * k2 + 112 * k5 + 56 * r0 + 140 * r1 + (-28) * hw)
  have e4 : x 4 = 1 * w + 38 * q := mul_left_cancel₀ (show (28 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-84) * f0 + (-84) * k1 + (-112) * k2 + (-112) * k5 + (-56) * r0 + (-112) * r1 + 28 * hw)
  have e5 : x 5 = 0 * w + 2 * q := by linear_combination k5
  have e6 : x 6 = -1 * w + -24 * q := by linear_combination f0 + (-1) * hw
  have e7 : x 7 = 1 * w + 0 * q := by linear_combination hw
  clear s0 f0 k1 k2 k5 r0 r1 hw
  have hw2 : w = -38 * q ∨ (-38 * q < w ∧ w < -37 * q) ∨ w = -37 * q ∨ (-37 * q < w ∧ w < -36 * q) ∨ w = -36 * q := by omega
  rcases hw2 with hw2 | hw2 | hw2 | hw2 | hw2
  · have hx := eq_affine (z := 0) (![0, 2, 2, 2, 0, 2, 14, -38] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 0 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 0 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 14 * q + 0 * 0 by omega) (show x 7 = -38 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (0) (-38) 1 (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - -38 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = -38 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![0, 2, 2, 2, 0, 2, 14, -38] : Fin 8 → ℤ) (![1, 0, 0, -1, 1, 0, -1, 1] : Fin 8 → ℤ) (show x 0 = 0 * q + 1 * z by omega) (show x 1 = 2 * q + 0 * z by omega) (show x 2 = 2 * q + 0 * z by omega) (show x 3 = 2 * q + -1 * z by omega) (show x 4 = 0 * q + 1 * z by omega) (show x 5 = 2 * q + 0 * z by omega) (show x 6 = 14 * q + -1 * z by omega) (show x 7 = -38 * q + 1 * z by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact T.not_down H 1 (1) (18) 4 (by decide +kernel)
  · have hx := eq_affine (z := 0) (![1, 2, 2, 1, 1, 2, 13, -37] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 1 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 1 * q + 0 * 0 by omega) (show x 4 = 1 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 13 * q + 0 * 0 by omega) (show x 7 = -37 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (0) (-37) 1 (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - -37 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = -37 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![1, 2, 2, 1, 1, 2, 13, -37] : Fin 8 → ℤ) (![1, 0, 0, -1, 1, 0, -1, 1] : Fin 8 → ℤ) (show x 0 = 1 * q + 1 * z by omega) (show x 1 = 2 * q + 0 * z by omega) (show x 2 = 2 * q + 0 * z by omega) (show x 3 = 1 * q + -1 * z by omega) (show x 4 = 1 * q + 1 * z by omega) (show x 5 = 2 * q + 0 * z by omega) (show x 6 = 13 * q + -1 * z by omega) (show x 7 = -37 * q + 1 * z by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact T.not_down H 1 (1) (18) 4 (by decide +kernel)
  · have hx := eq_affine (z := 0) (![2, 2, 2, 0, 2, 2, 12, -36] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 0 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 12 * q + 0 * 0 by omega) (show x 7 = -36 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (0) (-36) 1 (by decide +kernel)

theorem bad13_10_16 : Bad13 7 6 [0, 0, 0, 0, 0, 0, 1, 1] 680020778045624631820207 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 3, 2, 2, 3, 3, 3, 3], [[1, 1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 1, 0, 0]]) by decide +kernel)
  have s0 := sum13_7 S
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
  have p6 := h.nonneg 6 (by decide)
  have r0 := hr [1, 1, 0, 0, 0, 0, 0, 0] (by decide) rfl
  have r1 := hr [0, 1, 0, 0, 1, 0, 0, 0] (by decide) rfl
  have r2 := hr [0, 0, 0, 0, 1, 1, 0, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0 r1 r2
  obtain ⟨w, hw⟩ : ∃ w, x 5 = 1 * w + 0 * q := ⟨(x 5 - 0 * q) / 1, by omega⟩
  rw [show ((13 - 1 : ℕ) : ℤ) = 12 from rfl] at f0
  have e0 : x 0 = -1 * w + 2 * q := by linear_combination r0 + (-1) * r1 + r2 + (-1) * hw
  have e1 : x 1 = 1 * w + 0 * q := by linear_combination r1 + (-1) * r2 + hw
  have e2 : x 2 = 0 * w + 2 * q := by linear_combination k2
  have e3 : x 3 = 0 * w + 2 * q := by linear_combination k3
  have e4 : x 4 = -1 * w + 2 * q := by linear_combination r2 + (-1) * hw
  have e5 : x 5 = 1 * w + 0 * q := by linear_combination hw
  have e6 : x 6 = 0 * w + 14 * q := mul_left_cancel₀ (show (28 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-56) * f0 + (-112) * k2 + (-168) * k3 + (-56) * r0 + (-28) * r1 + (-112) * r2)
  have e7 : x 7 = 0 * w + -38 * q := mul_left_cancel₀ (show (28 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 84 * f0 + 112 * k2 + 168 * k3 + 56 * r0 + 28 * r1 + 112 * r2)
  clear s0 f0 k2 k3 r0 r1 r2 hw
  have hw2 : w = 0 * q ∨ (0 * q < w ∧ w < 1 * q) ∨ w = 1 * q ∨ (1 * q < w ∧ w < 2 * q) ∨ w = 2 * q := by omega
  rcases hw2 with hw2 | hw2 | hw2 | hw2 | hw2
  · have hx := eq_affine (z := 0) (![2, 0, 2, 2, 2, 0, 14, -38] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 0 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 0 * q + 0 * 0 by omega) (show x 6 = 14 * q + 0 * 0 by omega) (show x 7 = -38 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (0) (-38) 1 (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - 0 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = 0 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![2, 0, 2, 2, 2, 0, 14, -38] : Fin 8 → ℤ) (![-1, 1, 0, 0, -1, 1, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + -1 * z by omega) (show x 1 = 0 * q + 1 * z by omega) (show x 2 = 2 * q + 0 * z by omega) (show x 3 = 2 * q + 0 * z by omega) (show x 4 = 2 * q + -1 * z by omega) (show x 5 = 0 * q + 1 * z by omega) (show x 6 = 14 * q + 0 * z by omega) (show x 7 = -38 * q + 0 * z by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (1) (-38) 1 (by decide +kernel)
  · have hx := eq_affine (z := 0) (![1, 1, 2, 2, 1, 1, 14, -38] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 1 * q + 0 * 0 by omega) (show x 1 = 1 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 1 * q + 0 * 0 by omega) (show x 5 = 1 * q + 0 * 0 by omega) (show x 6 = 14 * q + 0 * 0 by omega) (show x 7 = -38 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (0) (-38) 1 (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - 1 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = 1 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![1, 1, 2, 2, 1, 1, 14, -38] : Fin 8 → ℤ) (![-1, 1, 0, 0, -1, 1, 0, 0] : Fin 8 → ℤ) (show x 0 = 1 * q + -1 * z by omega) (show x 1 = 1 * q + 1 * z by omega) (show x 2 = 2 * q + 0 * z by omega) (show x 3 = 2 * q + 0 * z by omega) (show x 4 = 1 * q + -1 * z by omega) (show x 5 = 1 * q + 1 * z by omega) (show x 6 = 14 * q + 0 * z by omega) (show x 7 = -38 * q + 0 * z by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (1) (-38) 1 (by decide +kernel)
  · have hx := eq_affine (z := 0) (![0, 2, 2, 2, 0, 2, 14, -38] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 0 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 0 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 14 * q + 0 * 0 by omega) (show x 7 = -38 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (0) (-38) 1 (by decide +kernel)

theorem bad13_10_17 : Bad13 7 6 [0, 0, 0, 0, 0, 0, 1, 1] 10643771963849142565627 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 2, 3, 3, 2, 2, 3, 3], [[1, 0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0, 0, 0], [1, 0, 1, 1, 0, 0, 0, 0]]) by decide +kernel)
  have s0 := sum13_7 S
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
  have p6 := h.nonneg 6 (by decide)
  have r0 := hr [1, 0, 0, 1, 0, 0, 0, 0] (by decide) rfl
  have r1 := hr [0, 0, 1, 1, 0, 0, 0, 0] (by decide) rfl
  have r2 := hr [1, 0, 1, 1, 0, 0, 0, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0 r1 r2
  have hx := eq_affine (z := 0) (![0, 2, 0, 2, 2, 2, 12, -36] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 0 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 0 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 12 * q + 0 * 0 by omega) (show x 7 = -36 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 1 (0) (-36) 1 (by decide +kernel)

theorem bad13_10_18 : Bad13 7 6 [0, 0, 0, 0, 0, 0, 1, 1] 64130 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 0, 0, 2, 2, 2, 3, 3], []) by decide +kernel)
  have s0 := sum13_7 S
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
  have p6 := h.nonneg 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![2, 0, 0, 2, 2, 2, 14, -38] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 0 * q + 0 * 0 by omega) (show x 2 = 0 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 14 * q + 0 * 0 by omega) (show x 7 = -38 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 1 (0) (-38) 1 (by decide +kernel)

theorem bad13_10_19 : Bad13 7 6 [0, 0, 0, 0, 0, 0, 1, 1] 62090 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 2, 0, 2, 2, 0, 3, 3], []) by decide +kernel)
  have s0 := sum13_7 S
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
  have p6 := h.nonneg 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![2, 2, 0, 2, 2, 0, 16, -40] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 0 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 0 * q + 0 * 0 by omega) (show x 6 = 16 * q + 0 * 0 by omega) (show x 7 = -40 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 1 (0) (-40) 1 (by decide +kernel)

theorem bad13_10_20 : Bad13 7 6 [0, 0, 0, 0, 0, 0, 1, 1] 680020778107197286645691 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 2, 3, 2, 3, 3, 3, 3], [[1, 0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 1, 0, 0]]) by decide +kernel)
  have s0 := sum13_7 S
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
  have p6 := h.nonneg 6 (by decide)
  have r0 := hr [1, 0, 1, 0, 0, 0, 0, 0] (by decide) rfl
  have r1 := hr [0, 0, 1, 0, 1, 0, 0, 0] (by decide) rfl
  have r2 := hr [0, 0, 0, 0, 1, 1, 0, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0 r1 r2
  obtain ⟨w, hw⟩ : ∃ w, x 7 = 1 * w + 0 * q := ⟨(x 7 - 0 * q) / 1, by omega⟩
  rw [show ((13 - 1 : ℕ) : ℤ) = 12 from rfl] at f0
  have e0 : x 0 = -1 * w + -38 * q := mul_left_cancel₀ (show (28 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 84 * f0 + 84 * k1 + 168 * k3 + 84 * r0 + 28 * r1 + 112 * r2 + (-28) * hw)
  have e1 : x 1 = 0 * w + 2 * q := by linear_combination k1
  have e2 : x 2 = 1 * w + 40 * q := mul_left_cancel₀ (show (28 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-84) * f0 + (-84) * k1 + (-168) * k3 + (-56) * r0 + (-28) * r1 + (-112) * r2 + 28 * hw)
  have e3 : x 3 = 0 * w + 2 * q := by linear_combination k3
  have e4 : x 4 = -1 * w + -38 * q := mul_left_cancel₀ (show (28 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 84 * f0 + 84 * k1 + 168 * k3 + 56 * r0 + 56 * r1 + 112 * r2 + (-28) * hw)
  have e5 : x 5 = 1 * w + 40 * q := mul_left_cancel₀ (show (28 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-84) * f0 + (-84) * k1 + (-168) * k3 + (-56) * r0 + (-56) * r1 + (-84) * r2 + 28 * hw)
  have e6 : x 6 = -1 * w + -24 * q := by linear_combination f0 + (-1) * hw
  have e7 : x 7 = 1 * w + 0 * q := by linear_combination hw
  clear s0 f0 k1 k3 r0 r1 r2 hw
  have hw2 : w = -40 * q ∨ (-40 * q < w ∧ w < -39 * q) ∨ w = -39 * q ∨ (-39 * q < w ∧ w < -38 * q) ∨ w = -38 * q := by omega
  rcases hw2 with hw2 | hw2 | hw2 | hw2 | hw2
  · have hx := eq_affine (z := 0) (![2, 2, 0, 2, 2, 0, 16, -40] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 0 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 0 * q + 0 * 0 by omega) (show x 6 = 16 * q + 0 * 0 by omega) (show x 7 = -40 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (0) (-40) 1 (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - -40 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = -40 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![2, 2, 0, 2, 2, 0, 16, -40] : Fin 8 → ℤ) (![-1, 0, 1, 0, -1, 1, -1, 1] : Fin 8 → ℤ) (show x 0 = 2 * q + -1 * z by omega) (show x 1 = 2 * q + 0 * z by omega) (show x 2 = 0 * q + 1 * z by omega) (show x 3 = 2 * q + 0 * z by omega) (show x 4 = 2 * q + -1 * z by omega) (show x 5 = 0 * q + 1 * z by omega) (show x 6 = 16 * q + -1 * z by omega) (show x 7 = -40 * q + 1 * z by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact T.not_down H 1 (1) (18) 4 (by decide +kernel)
  · have hx := eq_affine (z := 0) (![1, 2, 1, 2, 1, 1, 15, -39] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 1 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 1 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 1 * q + 0 * 0 by omega) (show x 5 = 1 * q + 0 * 0 by omega) (show x 6 = 15 * q + 0 * 0 by omega) (show x 7 = -39 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (0) (-23) 1 (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - -39 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = -39 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![1, 2, 1, 2, 1, 1, 15, -39] : Fin 8 → ℤ) (![-1, 0, 1, 0, -1, 1, -1, 1] : Fin 8 → ℤ) (show x 0 = 1 * q + -1 * z by omega) (show x 1 = 2 * q + 0 * z by omega) (show x 2 = 1 * q + 1 * z by omega) (show x 3 = 2 * q + 0 * z by omega) (show x 4 = 1 * q + -1 * z by omega) (show x 5 = 1 * q + 1 * z by omega) (show x 6 = 15 * q + -1 * z by omega) (show x 7 = -39 * q + 1 * z by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact T.not_down H 1 (1) (18) 4 (by decide +kernel)
  · have hx := eq_affine (z := 0) (![0, 2, 2, 2, 0, 2, 14, -38] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 0 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 0 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 14 * q + 0 * 0 by omega) (show x 7 = -38 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (0) (-38) 1 (by decide +kernel)

theorem bad13_10_21 : Bad13 7 6 [0, 0, 0, 0, 0, 0, 1, 1] 10772899172365109885694 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 3, 3, 3, 2, 2, 3, 3], [[0, 1, 0, 1, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0, 0, 0], [0, 1, 1, 1, 0, 0, 0, 0]]) by decide +kernel)
  have s0 := sum13_7 S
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
  have p6 := h.nonneg 6 (by decide)
  have r0 := hr [0, 1, 0, 1, 0, 0, 0, 0] (by decide) rfl
  have r1 := hr [0, 0, 1, 1, 0, 0, 0, 0] (by decide) rfl
  have r2 := hr [0, 1, 1, 1, 0, 0, 0, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0 r1 r2
  have hx := eq_affine (z := 0) (![2, 0, 0, 2, 2, 2, 14, -38] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 0 * q + 0 * 0 by omega) (show x 2 = 0 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 14 * q + 0 * 0 by omega) (show x 7 = -38 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 1 (0) (-38) 1 (by decide +kernel)

theorem bad13_10_22 : Bad13 7 6 [0, 0, 0, 0, 0, 0, 1, 1] 85002601265622023207930 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 2, 3, 3, 3, 2, 3, 3], [[0, 0, 1, 1, 0, 0, 0, 0], [0, 0, 1, 0, 1, 0, 0, 0], [0, 0, 0, 1, 1, 0, 0, 0]]) by decide +kernel)
  have s0 := sum13_7 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 2 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have r0 := hr [0, 0, 1, 1, 0, 0, 0, 0] (by decide) rfl
  have r1 := hr [0, 0, 1, 0, 1, 0, 0, 0] (by decide) rfl
  have r2 := hr [0, 0, 0, 1, 1, 0, 0, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0 r1 r2
  have hx := eq_affine (z := 0) (![2, 2, 1, 1, 1, 2, 15, -39] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 1 * q + 0 * 0 by omega) (show x 3 = 1 * q + 0 * 0 by omega) (show x 4 = 1 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 15 * q + 0 * 0 by omega) (show x 7 = -39 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 7 6 x _ _ q 0 (some (0)) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inr ⟨by decide, hg⟩⟩
  exact T.not_down H 0 (0) (3) 7 (by decide +kernel)

theorem bad13_10_23 : Bad13 7 6 [0, 0, 0, 0, 0, 0, 1, 1] 63650 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 0, 2, 2, 0, 2, 3, 3], []) by decide +kernel)
  have s0 := sum13_7 S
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
  have k4 : x 4 = 0 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![2, 0, 2, 2, 0, 2, 16, -40] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 0 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 0 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 16 * q + 0 * 0 by omega) (show x 7 = -40 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 1 (0) (-40) 1 (by decide +kernel)

theorem bad13_10_24 : Bad13 7 6 [0, 0, 0, 0, 0, 0, 1, 1] 85150175710792905194478 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 3, 2, 3, 3, 2, 3, 3], [[0, 1, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 1, 0, 0, 0], [0, 1, 0, 1, 1, 0, 0, 0]]) by decide +kernel)
  have s0 := sum13_7 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 2 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have r0 := hr [0, 1, 0, 1, 0, 0, 0, 0] (by decide) rfl
  have r1 := hr [0, 0, 0, 1, 1, 0, 0, 0] (by decide) rfl
  have r2 := hr [0, 1, 0, 1, 1, 0, 0, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0 r1 r2
  have hx := eq_affine (z := 0) (![2, 0, 2, 2, 0, 2, 16, -40] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 0 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 0 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 16 * q + 0 * 0 by omega) (show x 7 = -40 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 1 (0) (-40) 1 (by decide +kernel)

theorem bad13_10_25 : Bad13 7 6 [0, 0, 0, 0, 0, 0, 1, 1] 61610 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 2, 2, 2, 0, 0, 3, 3], []) by decide +kernel)
  have s0 := sum13_7 S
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
  have k5 : x 5 = 0 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![2, 2, 2, 2, 0, 0, 18, -42] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 0 * q + 0 * 0 by omega) (show x 5 = 0 * q + 0 * 0 by omega) (show x 6 = 18 * q + 0 * 0 by omega) (show x 7 = -42 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 1 (0) (-42) 1 (by decide +kernel)

end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
