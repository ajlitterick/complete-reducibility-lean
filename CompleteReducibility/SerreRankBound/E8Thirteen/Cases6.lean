/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.E8Thirteen.Base

/-!
# Type `E₈` in characteristic `13`: the states at the end of the chains, part 6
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

theorem bad13_10_38 : Bad13 7 6 [0, 0, 0, 0, 0, 1, 1, 1] 64160 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([0, 0, 2, 2, 2, 2, 3, 3], []) by decide +kernel)
  have s0 := sum13_7 S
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
  have p6 := h.nonneg 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![0, 0, 2, 2, 2, 2, 14, -40] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 0 * q + 0 * 0 by omega) (show x 1 = 0 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 14 * q + 0 * 0 by omega) (show x 7 = -40 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 1 (0) (-40) 1 (by decide +kernel)

theorem bad13_10_39 : Bad13 7 6 [0, 0, 0, 0, 0, 1, 1, 1] 2147614371 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 0, 2, 2, 2, 3, 3, 3], [[1, 0, 0, 0, 0, 1, 0, 0]]) by decide +kernel)
  have s0 := sum13_7 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have p0 := h.nonneg 0 (by decide)
  have k1 : x 1 = 0 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have r0 := hr [1, 0, 0, 0, 0, 1, 0, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0
  obtain ⟨w, hw⟩ : ∃ w, x 7 = 1 * w + 0 * q := ⟨(x 7 - 0 * q) / 1, by omega⟩
  rw [show ((13 - 1 : ℕ) : ℤ) = 12 from rfl] at f0
  have e0 : x 0 = 1 * w + 40 * q := mul_left_cancel₀ (show (28 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-84) * f0 + (-84) * k1 + (-112) * k2 + (-168) * k3 + (-140) * k4 + (-28) * r0 + 28 * hw)
  have e1 : x 1 = 0 * w + 0 * q := by linear_combination k1
  have e2 : x 2 = 0 * w + 2 * q := by linear_combination k2
  have e3 : x 3 = 0 * w + 2 * q := by linear_combination k3
  have e4 : x 4 = 0 * w + 2 * q := by linear_combination k4
  have e5 : x 5 = -1 * w + -38 * q := mul_left_cancel₀ (show (28 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 84 * f0 + 84 * k1 + 112 * k2 + 168 * k3 + 140 * k4 + 56 * r0 + (-28) * hw)
  have e6 : x 6 = 0 * w + 14 * q := mul_left_cancel₀ (show (28 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-56) * f0 + (-84) * k1 + (-112) * k2 + (-168) * k3 + (-140) * k4 + (-56) * r0)
  have e7 : x 7 = 1 * w + 0 * q := by linear_combination hw
  clear s0 f0 k1 k2 k3 k4 r0 hw
  have hw2 : w = -40 * q ∨ (-40 * q < w ∧ w < -39 * q) ∨ w = -39 * q ∨ (-39 * q < w ∧ w < -38 * q) ∨ w = -38 * q := by omega
  rcases hw2 with hw2 | hw2 | hw2 | hw2 | hw2
  · have hx := eq_affine (z := 0) (![0, 0, 2, 2, 2, 2, 14, -40] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 0 * q + 0 * 0 by omega) (show x 1 = 0 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 14 * q + 0 * 0 by omega) (show x 7 = -40 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (0) (-40) 1 (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - -40 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = -40 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![0, 0, 2, 2, 2, 2, 14, -40] : Fin 8 → ℤ) (![1, 0, 0, 0, 0, -1, 0, 1] : Fin 8 → ℤ) (show x 0 = 0 * q + 1 * z by omega) (show x 1 = 0 * q + 0 * z by omega) (show x 2 = 2 * q + 0 * z by omega) (show x 3 = 2 * q + 0 * z by omega) (show x 4 = 2 * q + 0 * z by omega) (show x 5 = 2 * q + -1 * z by omega) (show x 6 = 14 * q + 0 * z by omega) (show x 7 = -40 * q + 1 * z by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact T.not_down H 1 (1) (18) 4 (by decide +kernel)
  · have hx := eq_affine (z := 0) (![1, 0, 2, 2, 2, 1, 14, -39] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 1 * q + 0 * 0 by omega) (show x 1 = 0 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 1 * q + 0 * 0 by omega) (show x 6 = 14 * q + 0 * 0 by omega) (show x 7 = -39 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (0) (-25) 1 (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - -39 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = -39 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![1, 0, 2, 2, 2, 1, 14, -39] : Fin 8 → ℤ) (![1, 0, 0, 0, 0, -1, 0, 1] : Fin 8 → ℤ) (show x 0 = 1 * q + 1 * z by omega) (show x 1 = 0 * q + 0 * z by omega) (show x 2 = 2 * q + 0 * z by omega) (show x 3 = 2 * q + 0 * z by omega) (show x 4 = 2 * q + 0 * z by omega) (show x 5 = 1 * q + -1 * z by omega) (show x 6 = 14 * q + 0 * z by omega) (show x 7 = -39 * q + 1 * z by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact T.not_down H 1 (1) (18) 4 (by decide +kernel)
  · have hx := eq_affine (z := 0) (![2, 0, 2, 2, 2, 0, 14, -38] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 0 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 0 * q + 0 * 0 by omega) (show x 6 = 14 * q + 0 * 0 by omega) (show x 7 = -38 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (0) (-38) 1 (by decide +kernel)

theorem bad13_10_40 : Bad13 7 6 [0, 0, 0, 0, 0, 1, 1, 1] 62090 := by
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

theorem bad13_10_41 : Bad13 7 6 [0, 0, 0, 0, 0, 1, 1, 1] 604610483839069105290943 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 3, 3, 2, 2, 3, 3, 3], [[1, 0, 1, 0, 0, 0, 0, 0], [0, 1, 1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 1, 0, 0]]) by decide +kernel)
  have s0 := sum13_7 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have p0 := h.nonneg 0 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have r0 := hr [1, 0, 1, 0, 0, 0, 0, 0] (by decide) rfl
  have r1 := hr [0, 1, 1, 0, 0, 0, 0, 0] (by decide) rfl
  have r2 := hr [0, 1, 0, 0, 0, 1, 0, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0 r1 r2
  obtain ⟨w, hw⟩ : ∃ w, x 6 = 1 * w + 0 * q := ⟨(x 6 - 0 * q) / 1, by omega⟩
  rw [show ((13 - 1 : ℕ) : ℤ) = 12 from rfl] at f0
  have e0 : x 0 = 1 * w + -14 * q := mul_left_cancel₀ (show (28 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 56 * f0 + 168 * k3 + 140 * k4 + 84 * r0 + 28 * r1 + 56 * r2 + 28 * hw)
  have e1 : x 1 = 1 * w + -14 * q := mul_left_cancel₀ (show (28 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 56 * f0 + 168 * k3 + 140 * k4 + 56 * r0 + 56 * r1 + 56 * r2 + 28 * hw)
  have e2 : x 2 = -1 * w + 16 * q := mul_left_cancel₀ (show (28 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-56) * f0 + (-168) * k3 + (-140) * k4 + (-56) * r0 + (-28) * r1 + (-56) * r2 + (-28) * hw)
  have e3 : x 3 = 0 * w + 2 * q := by linear_combination k3
  have e4 : x 4 = 0 * w + 2 * q := by linear_combination k4
  have e5 : x 5 = -1 * w + 16 * q := mul_left_cancel₀ (show (28 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-56) * f0 + (-168) * k3 + (-140) * k4 + (-56) * r0 + (-56) * r1 + (-28) * r2 + (-28) * hw)
  have e6 : x 6 = 1 * w + 0 * q := by linear_combination hw
  have e7 : x 7 = 0 * w + -40 * q := mul_left_cancel₀ (show (28 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 84 * f0 + 168 * k3 + 140 * k4 + 56 * r0 + 56 * r1 + 28 * r2)
  clear s0 f0 k3 k4 r0 r1 r2 hw
  have hw2 : w = 14 * q ∨ (14 * q < w ∧ w < 15 * q) ∨ w = 15 * q ∨ (15 * q < w ∧ w < 16 * q) ∨ w = 16 * q := by omega
  rcases hw2 with hw2 | hw2 | hw2 | hw2 | hw2
  · have hx := eq_affine (z := 0) (![0, 0, 2, 2, 2, 2, 14, -40] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 0 * q + 0 * 0 by omega) (show x 1 = 0 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 14 * q + 0 * 0 by omega) (show x 7 = -40 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (0) (-40) 1 (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - 14 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = 14 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![0, 0, 2, 2, 2, 2, 14, -40] : Fin 8 → ℤ) (![1, 1, -1, 0, 0, -1, 1, 0] : Fin 8 → ℤ) (show x 0 = 0 * q + 1 * z by omega) (show x 1 = 0 * q + 1 * z by omega) (show x 2 = 2 * q + -1 * z by omega) (show x 3 = 2 * q + 0 * z by omega) (show x 4 = 2 * q + 0 * z by omega) (show x 5 = 2 * q + -1 * z by omega) (show x 6 = 14 * q + 1 * z by omega) (show x 7 = -40 * q + 0 * z by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (1) (-40) 1 (by decide +kernel)
  · have hx := eq_affine (z := 0) (![1, 1, 1, 2, 2, 1, 15, -40] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 1 * q + 0 * 0 by omega) (show x 1 = 1 * q + 0 * 0 by omega) (show x 2 = 1 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 1 * q + 0 * 0 by omega) (show x 6 = 15 * q + 0 * 0 by omega) (show x 7 = -40 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (0) (-40) 1 (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - 15 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = 15 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![1, 1, 1, 2, 2, 1, 15, -40] : Fin 8 → ℤ) (![1, 1, -1, 0, 0, -1, 1, 0] : Fin 8 → ℤ) (show x 0 = 1 * q + 1 * z by omega) (show x 1 = 1 * q + 1 * z by omega) (show x 2 = 1 * q + -1 * z by omega) (show x 3 = 2 * q + 0 * z by omega) (show x 4 = 2 * q + 0 * z by omega) (show x 5 = 1 * q + -1 * z by omega) (show x 6 = 15 * q + 1 * z by omega) (show x 7 = -40 * q + 0 * z by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (1) (-40) 1 (by decide +kernel)
  · have hx := eq_affine (z := 0) (![2, 2, 0, 2, 2, 0, 16, -40] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 0 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 0 * q + 0 * 0 by omega) (show x 6 = 16 * q + 0 * 0 by omega) (show x 7 = -40 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (0) (-40) 1 (by decide +kernel)

theorem bad13_10_42 : Bad13 7 6 [0, 0, 0, 0, 0, 1, 1, 1] 64042 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 2, 2, 0, 2, 2, 3, 3], []) by decide +kernel)
  have s0 := sum13_7 S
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
  have p6 := h.nonneg 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![2, 2, 2, 0, 2, 2, 16, -42] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 0 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 16 * q + 0 * 0 by omega) (show x 7 = -42 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 1 (0) (-42) 1 (by decide +kernel)

theorem bad13_10_43 : Bad13 7 6 [0, 0, 0, 0, 0, 1, 1, 1] 36591747010199290 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 2, 3, 3, 2, 3, 3, 3], [[0, 0, 1, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 1, 0, 0]]) by decide +kernel)
  have s0 := sum13_7 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 2 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have r0 := hr [0, 0, 1, 1, 0, 0, 0, 0] (by decide) rfl
  have r1 := hr [0, 0, 0, 1, 0, 1, 0, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0 r1
  obtain ⟨w, hw⟩ : ∃ w, x 7 = 1 * w + 0 * q := ⟨(x 7 - 0 * q) / 1, by omega⟩
  rw [show ((13 - 1 : ℕ) : ℤ) = 12 from rfl] at f0
  have e0 : x 0 = 0 * w + 2 * q := by linear_combination k0
  have e1 : x 1 = 0 * w + 2 * q := by linear_combination k1
  have e2 : x 2 = -1 * w + -40 * q := mul_left_cancel₀ (show (28 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 84 * f0 + 56 * k0 + 84 * k1 + 140 * k4 + 140 * r0 + 28 * r1 + (-28) * hw)
  have e3 : x 3 = 1 * w + 42 * q := mul_left_cancel₀ (show (28 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-84) * f0 + (-56) * k0 + (-84) * k1 + (-140) * k4 + (-112) * r0 + (-28) * r1 + 28 * hw)
  have e4 : x 4 = 0 * w + 2 * q := by linear_combination k4
  have e5 : x 5 = -1 * w + -40 * q := mul_left_cancel₀ (show (28 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 84 * f0 + 56 * k0 + 84 * k1 + 140 * k4 + 112 * r0 + 56 * r1 + (-28) * hw)
  have e6 : x 6 = 0 * w + 16 * q := mul_left_cancel₀ (show (28 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-56) * f0 + (-56) * k0 + (-84) * k1 + (-140) * k4 + (-112) * r0 + (-56) * r1)
  have e7 : x 7 = 1 * w + 0 * q := by linear_combination hw
  clear s0 f0 k0 k1 k4 r0 r1 hw
  have hw2 : w = -42 * q ∨ (-42 * q < w ∧ w < -41 * q) ∨ w = -41 * q ∨ (-41 * q < w ∧ w < -40 * q) ∨ w = -40 * q := by omega
  rcases hw2 with hw2 | hw2 | hw2 | hw2 | hw2
  · have hx := eq_affine (z := 0) (![2, 2, 2, 0, 2, 2, 16, -42] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 0 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 16 * q + 0 * 0 by omega) (show x 7 = -42 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (0) (-42) 1 (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - -42 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = -42 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![2, 2, 2, 0, 2, 2, 16, -42] : Fin 8 → ℤ) (![0, 0, -1, 1, 0, -1, 0, 1] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * z by omega) (show x 1 = 2 * q + 0 * z by omega) (show x 2 = 2 * q + -1 * z by omega) (show x 3 = 0 * q + 1 * z by omega) (show x 4 = 2 * q + 0 * z by omega) (show x 5 = 2 * q + -1 * z by omega) (show x 6 = 16 * q + 0 * z by omega) (show x 7 = -42 * q + 1 * z by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact T.not_down H 1 (1) (18) 4 (by decide +kernel)
  · have hx := eq_affine (z := 0) (![2, 2, 1, 1, 2, 1, 16, -41] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 1 * q + 0 * 0 by omega) (show x 3 = 1 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 1 * q + 0 * 0 by omega) (show x 6 = 16 * q + 0 * 0 by omega) (show x 7 = -41 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (0) (-41) 1 (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - -41 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = -41 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![2, 2, 1, 1, 2, 1, 16, -41] : Fin 8 → ℤ) (![0, 0, -1, 1, 0, -1, 0, 1] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * z by omega) (show x 1 = 2 * q + 0 * z by omega) (show x 2 = 1 * q + -1 * z by omega) (show x 3 = 1 * q + 1 * z by omega) (show x 4 = 2 * q + 0 * z by omega) (show x 5 = 1 * q + -1 * z by omega) (show x 6 = 16 * q + 0 * z by omega) (show x 7 = -41 * q + 1 * z by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact T.not_down H 1 (1) (18) 4 (by decide +kernel)
  · have hx := eq_affine (z := 0) (![2, 2, 0, 2, 2, 0, 16, -40] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 0 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 0 * q + 0 * 0 by omega) (show x 6 = 16 * q + 0 * 0 by omega) (show x 7 = -40 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (0) (-40) 1 (by decide +kernel)

theorem bad13_10_44 : Bad13 7 6 [0, 0, 0, 0, 0, 1, 1, 1] 61610 := by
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

theorem bad13_10_45 : Bad13 7 6 [0, 0, 0, 0, 0, 1, 1, 1] 36591747274440682 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 2, 2, 3, 3, 3, 3, 3], [[0, 0, 0, 1, 1, 0, 0, 0], [0, 0, 0, 1, 0, 1, 0, 0]]) by decide +kernel)
  have s0 := sum13_7 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 2 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have r0 := hr [0, 0, 0, 1, 1, 0, 0, 0] (by decide) rfl
  have r1 := hr [0, 0, 0, 1, 0, 1, 0, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0 r1
  obtain ⟨w, hw⟩ : ∃ w, x 6 = 1 * w + 0 * q := ⟨(x 6 - 0 * q) / 1, by omega⟩
  rw [show ((13 - 1 : ℕ) : ℤ) = 12 from rfl] at f0
  have e0 : x 0 = 0 * w + 2 * q := by linear_combination k0
  have e1 : x 1 = 0 * w + 2 * q := by linear_combination k1
  have e2 : x 2 = 0 * w + 2 * q := by linear_combination k2
  have e3 : x 3 = 1 * w + -16 * q := mul_left_cancel₀ (show (28 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 56 * f0 + 56 * k0 + 84 * k1 + 112 * k2 + 140 * r0 + 56 * r1 + 28 * hw)
  have e4 : x 4 = -1 * w + 18 * q := mul_left_cancel₀ (show (28 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-56) * f0 + (-56) * k0 + (-84) * k1 + (-112) * k2 + (-112) * r0 + (-56) * r1 + (-28) * hw)
  have e5 : x 5 = -1 * w + 18 * q := mul_left_cancel₀ (show (28 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-56) * f0 + (-56) * k0 + (-84) * k1 + (-112) * k2 + (-140) * r0 + (-28) * r1 + (-28) * hw)
  have e6 : x 6 = 1 * w + 0 * q := by linear_combination hw
  have e7 : x 7 = 0 * w + -42 * q := mul_left_cancel₀ (show (28 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 84 * f0 + 56 * k0 + 84 * k1 + 112 * k2 + 140 * r0 + 28 * r1)
  clear s0 f0 k0 k1 k2 r0 r1 hw
  have hw2 : w = 16 * q ∨ (16 * q < w ∧ w < 17 * q) ∨ w = 17 * q ∨ (17 * q < w ∧ w < 18 * q) ∨ w = 18 * q := by omega
  rcases hw2 with hw2 | hw2 | hw2 | hw2 | hw2
  · have hx := eq_affine (z := 0) (![2, 2, 2, 0, 2, 2, 16, -42] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 0 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 16 * q + 0 * 0 by omega) (show x 7 = -42 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (0) (-42) 1 (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - 16 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = 16 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![2, 2, 2, 0, 2, 2, 16, -42] : Fin 8 → ℤ) (![0, 0, 0, 1, -1, -1, 1, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * z by omega) (show x 1 = 2 * q + 0 * z by omega) (show x 2 = 2 * q + 0 * z by omega) (show x 3 = 0 * q + 1 * z by omega) (show x 4 = 2 * q + -1 * z by omega) (show x 5 = 2 * q + -1 * z by omega) (show x 6 = 16 * q + 1 * z by omega) (show x 7 = -42 * q + 0 * z by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (1) (-42) 1 (by decide +kernel)
  · have hx := eq_affine (z := 0) (![2, 2, 2, 1, 1, 1, 17, -42] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 1 * q + 0 * 0 by omega) (show x 4 = 1 * q + 0 * 0 by omega) (show x 5 = 1 * q + 0 * 0 by omega) (show x 6 = 17 * q + 0 * 0 by omega) (show x 7 = -42 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (0) (-42) 1 (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - 17 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = 17 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![2, 2, 2, 1, 1, 1, 17, -42] : Fin 8 → ℤ) (![0, 0, 0, 1, -1, -1, 1, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * z by omega) (show x 1 = 2 * q + 0 * z by omega) (show x 2 = 2 * q + 0 * z by omega) (show x 3 = 1 * q + 1 * z by omega) (show x 4 = 1 * q + -1 * z by omega) (show x 5 = 1 * q + -1 * z by omega) (show x 6 = 17 * q + 1 * z by omega) (show x 7 = -42 * q + 0 * z by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (1) (-42) 1 (by decide +kernel)
  · have hx := eq_affine (z := 0) (![2, 2, 2, 2, 0, 0, 18, -42] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 0 * q + 0 * 0 by omega) (show x 5 = 0 * q + 0 * 0 by omega) (show x 6 = 18 * q + 0 * 0 by omega) (show x 7 = -42 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (0) (-42) 1 (by decide +kernel)

theorem bad13_10_46 : Bad13 7 6 [0, 0, 0, 0, 1, 1, 1, 1] 64170 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 2, 2, 2, 2, 2, 3, 3], []) by decide +kernel)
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
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![2, 2, 2, 2, 2, 2, 8, -36] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 8 * q + 0 * 0 by omega) (show x 7 = -36 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 1 (0) (-36) 1 (by decide +kernel)

theorem bad13_10_47 : Bad13 7 6 [0, 0, 0, 0, 1, 1, 1, 1] 64168 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([0, 2, 2, 2, 2, 2, 3, 3], []) by decide +kernel)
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
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![0, 2, 2, 2, 2, 2, 12, -40] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 0 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 12 * q + 0 * 0 by omega) (show x 7 = -40 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 1 (0) (-40) 1 (by decide +kernel)

theorem bad13_10_48 : Bad13 7 6 [0, 0, 0, 0, 1, 1, 1, 1] 62122 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 2, 2, 2, 2, 0, 3, 3], []) by decide +kernel)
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
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 0 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![2, 2, 2, 2, 2, 0, 12, -38] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 0 * q + 0 * 0 by omega) (show x 6 = 12 * q + 0 * 0 by omega) (show x 7 = -38 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 1 (0) (-38) 1 (by decide +kernel)

theorem bad13_10_49 : Bad13 7 6 [0, 0, 0, 0, 1, 1, 1, 1] 2147614379 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 2, 2, 2, 2, 3, 3, 3], [[1, 0, 0, 0, 0, 1, 0, 0]]) by decide +kernel)
  have s0 := sum13_7 S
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
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have r0 := hr [1, 0, 0, 0, 0, 1, 0, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0
  obtain ⟨w, hw⟩ : ∃ w, x 7 = 1 * w + 0 * q := ⟨(x 7 - 0 * q) / 1, by omega⟩
  rw [show ((13 - 1 : ℕ) : ℤ) = 12 from rfl] at f0
  have e0 : x 0 = 1 * w + 40 * q := mul_left_cancel₀ (show (28 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-84) * f0 + (-84) * k1 + (-112) * k2 + (-168) * k3 + (-56) * k4 + (-28) * r0 + 28 * hw)
  have e1 : x 1 = 0 * w + 2 * q := by linear_combination k1
  have e2 : x 2 = 0 * w + 2 * q := by linear_combination k2
  have e3 : x 3 = 0 * w + 2 * q := by linear_combination k3
  have e4 : x 4 = 0 * w + 2 * q := by linear_combination k4
  have e5 : x 5 = -1 * w + -38 * q := mul_left_cancel₀ (show (28 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 84 * f0 + 84 * k1 + 112 * k2 + 168 * k3 + 56 * k4 + 56 * r0 + (-28) * hw)
  have e6 : x 6 = 0 * w + 12 * q := mul_left_cancel₀ (show (28 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-56) * f0 + (-84) * k1 + (-112) * k2 + (-168) * k3 + (-84) * k4 + (-56) * r0)
  have e7 : x 7 = 1 * w + 0 * q := by linear_combination hw
  clear s0 f0 k1 k2 k3 k4 r0 hw
  have hw2 : w = -40 * q ∨ (-40 * q < w ∧ w < -39 * q) ∨ w = -39 * q ∨ (-39 * q < w ∧ w < -38 * q) ∨ w = -38 * q := by omega
  rcases hw2 with hw2 | hw2 | hw2 | hw2 | hw2
  · have hx := eq_affine (z := 0) (![0, 2, 2, 2, 2, 2, 12, -40] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 0 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 12 * q + 0 * 0 by omega) (show x 7 = -40 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (0) (-40) 1 (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - -40 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = -40 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![0, 2, 2, 2, 2, 2, 12, -40] : Fin 8 → ℤ) (![1, 0, 0, 0, 0, -1, 0, 1] : Fin 8 → ℤ) (show x 0 = 0 * q + 1 * z by omega) (show x 1 = 2 * q + 0 * z by omega) (show x 2 = 2 * q + 0 * z by omega) (show x 3 = 2 * q + 0 * z by omega) (show x 4 = 2 * q + 0 * z by omega) (show x 5 = 2 * q + -1 * z by omega) (show x 6 = 12 * q + 0 * z by omega) (show x 7 = -40 * q + 1 * z by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact T.not_down H 1 (1) (20) 4 (by decide +kernel)
  · have hx := eq_affine (z := 0) (![1, 2, 2, 2, 2, 1, 12, -39] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 1 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 1 * q + 0 * 0 by omega) (show x 6 = 12 * q + 0 * 0 by omega) (show x 7 = -39 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (0) (-27) 1 (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - -39 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = -39 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![1, 2, 2, 2, 2, 1, 12, -39] : Fin 8 → ℤ) (![1, 0, 0, 0, 0, -1, 0, 1] : Fin 8 → ℤ) (show x 0 = 1 * q + 1 * z by omega) (show x 1 = 2 * q + 0 * z by omega) (show x 2 = 2 * q + 0 * z by omega) (show x 3 = 2 * q + 0 * z by omega) (show x 4 = 2 * q + 0 * z by omega) (show x 5 = 1 * q + -1 * z by omega) (show x 6 = 12 * q + 0 * z by omega) (show x 7 = -39 * q + 1 * z by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact T.not_down H 1 (1) (20) 4 (by decide +kernel)
  · have hx := eq_affine (z := 0) (![2, 2, 2, 2, 2, 0, 12, -38] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 0 * q + 0 * 0 by omega) (show x 6 = 12 * q + 0 * 0 by omega) (show x 7 = -38 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (0) (-38) 1 (by decide +kernel)

theorem bad13_10_50 : Bad13 7 6 [0, 0, 0, 0, 1, 1, 1, 1] 64162 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 0, 2, 2, 2, 2, 3, 3], []) by decide +kernel)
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
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![2, 0, 2, 2, 2, 2, 14, -42] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 0 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 14 * q + 0 * 0 by omega) (show x 7 = -42 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 1 (0) (-42) 1 (by decide +kernel)

theorem bad13_10_51 : Bad13 7 6 [0, 0, 0, 0, 1, 1, 1, 1] 63658 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 2, 2, 2, 0, 2, 3, 3], []) by decide +kernel)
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
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![2, 2, 2, 2, 0, 2, 14, -40] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 0 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 14 * q + 0 * 0 by omega) (show x 7 = -40 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 1 (0) (-40) 1 (by decide +kernel)

theorem bad13_10_52 : Bad13 7 6 [0, 0, 0, 0, 1, 1, 1, 1] 62120 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([0, 2, 2, 2, 2, 0, 3, 3], []) by decide +kernel)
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
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 0 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![0, 2, 2, 2, 2, 0, 16, -42] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 0 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 0 * q + 0 * 0 by omega) (show x 6 = 16 * q + 0 * 0 by omega) (show x 7 = -42 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 1 (0) (-42) 1 (by decide +kernel)

theorem bad13_10_53 : Bad13 7 6 [0, 0, 0, 0, 1, 1, 1, 1] 40532396914900907 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 2, 2, 2, 3, 3, 3, 3], [[1, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 1, 0, 0]]) by decide +kernel)
  have s0 := sum13_7 S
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
  have p6 := h.nonneg 6 (by decide)
  have r0 := hr [1, 0, 0, 0, 1, 0, 0, 0] (by decide) rfl
  have r1 := hr [0, 0, 0, 0, 1, 1, 0, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0 r1
  obtain ⟨w, hw⟩ : ∃ w, x 7 = 1 * w + 0 * q := ⟨(x 7 - 0 * q) / 1, by omega⟩
  rw [show ((13 - 1 : ℕ) : ℤ) = 12 from rfl] at f0
  have e0 : x 0 = 1 * w + 42 * q := mul_left_cancel₀ (show (28 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-84) * f0 + (-84) * k1 + (-112) * k2 + (-168) * k3 + (-28) * r0 + (-28) * r1 + 28 * hw)
  have e1 : x 1 = 0 * w + 2 * q := by linear_combination k1
  have e2 : x 2 = 0 * w + 2 * q := by linear_combination k2
  have e3 : x 3 = 0 * w + 2 * q := by linear_combination k3
  have e4 : x 4 = -1 * w + -40 * q := mul_left_cancel₀ (show (28 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 84 * f0 + 84 * k1 + 112 * k2 + 168 * k3 + 56 * r0 + 28 * r1 + (-28) * hw)
  have e5 : x 5 = 1 * w + 42 * q := mul_left_cancel₀ (show (28 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-84) * f0 + (-84) * k1 + (-112) * k2 + (-168) * k3 + (-56) * r0 + 28 * hw)
  have e6 : x 6 = -1 * w + -26 * q := by linear_combination f0 + (-1) * r1 + (-1) * hw
  have e7 : x 7 = 1 * w + 0 * q := by linear_combination hw
  clear s0 f0 k1 k2 k3 r0 r1 hw
  have hw2 : w = -42 * q ∨ (-42 * q < w ∧ w < -41 * q) ∨ w = -41 * q ∨ (-41 * q < w ∧ w < -40 * q) ∨ w = -40 * q := by omega
  rcases hw2 with hw2 | hw2 | hw2 | hw2 | hw2
  · have hx := eq_affine (z := 0) (![0, 2, 2, 2, 2, 0, 16, -42] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 0 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 0 * q + 0 * 0 by omega) (show x 6 = 16 * q + 0 * 0 by omega) (show x 7 = -42 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (0) (-42) 1 (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - -42 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = -42 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![0, 2, 2, 2, 2, 0, 16, -42] : Fin 8 → ℤ) (![1, 0, 0, 0, -1, 1, -1, 1] : Fin 8 → ℤ) (show x 0 = 0 * q + 1 * z by omega) (show x 1 = 2 * q + 0 * z by omega) (show x 2 = 2 * q + 0 * z by omega) (show x 3 = 2 * q + 0 * z by omega) (show x 4 = 2 * q + -1 * z by omega) (show x 5 = 0 * q + 1 * z by omega) (show x 6 = 16 * q + -1 * z by omega) (show x 7 = -42 * q + 1 * z by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact T.not_down H 1 (1) (20) 4 (by decide +kernel)
  · have hx := eq_affine (z := 0) (![1, 2, 2, 2, 1, 1, 15, -41] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 1 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 1 * q + 0 * 0 by omega) (show x 5 = 1 * q + 0 * 0 by omega) (show x 6 = 15 * q + 0 * 0 by omega) (show x 7 = -41 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (0) (-41) 1 (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - -41 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = -41 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![1, 2, 2, 2, 1, 1, 15, -41] : Fin 8 → ℤ) (![1, 0, 0, 0, -1, 1, -1, 1] : Fin 8 → ℤ) (show x 0 = 1 * q + 1 * z by omega) (show x 1 = 2 * q + 0 * z by omega) (show x 2 = 2 * q + 0 * z by omega) (show x 3 = 2 * q + 0 * z by omega) (show x 4 = 1 * q + -1 * z by omega) (show x 5 = 1 * q + 1 * z by omega) (show x 6 = 15 * q + -1 * z by omega) (show x 7 = -41 * q + 1 * z by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact T.not_down H 1 (1) (20) 4 (by decide +kernel)
  · have hx := eq_affine (z := 0) (![2, 2, 2, 2, 0, 2, 14, -40] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 0 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 14 * q + 0 * 0 by omega) (show x 7 = -40 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (0) (-40) 1 (by decide +kernel)

theorem bad13_10_54 : Bad13 7 6 [0, 0, 0, 0, 1, 1, 1, 1] 36037593112641199 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 3, 2, 2, 2, 3, 3, 3], [[1, 1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 1, 0, 0]]) by decide +kernel)
  have s0 := sum13_7 S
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
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have r0 := hr [1, 1, 0, 0, 0, 0, 0, 0] (by decide) rfl
  have r1 := hr [0, 1, 0, 0, 0, 1, 0, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0 r1
  obtain ⟨w, hw⟩ : ∃ w, x 6 = 1 * w + 0 * q := ⟨(x 6 - 0 * q) / 1, by omega⟩
  rw [show ((13 - 1 : ℕ) : ℤ) = 12 from rfl] at f0
  have e0 : x 0 = -1 * w + 16 * q := mul_left_cancel₀ (show (28 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-56) * f0 + (-112) * k2 + (-168) * k3 + (-84) * k4 + (-28) * r0 + (-56) * r1 + (-28) * hw)
  have e1 : x 1 = 1 * w + -14 * q := mul_left_cancel₀ (show (28 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 56 * f0 + 112 * k2 + 168 * k3 + 84 * k4 + 56 * r0 + 56 * r1 + 28 * hw)
  have e2 : x 2 = 0 * w + 2 * q := by linear_combination k2
  have e3 : x 3 = 0 * w + 2 * q := by linear_combination k3
  have e4 : x 4 = 0 * w + 2 * q := by linear_combination k4
  have e5 : x 5 = -1 * w + 16 * q := mul_left_cancel₀ (show (28 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-56) * f0 + (-112) * k2 + (-168) * k3 + (-84) * k4 + (-56) * r0 + (-28) * r1 + (-28) * hw)
  have e6 : x 6 = 1 * w + 0 * q := by linear_combination hw
  have e7 : x 7 = 0 * w + -42 * q := mul_left_cancel₀ (show (28 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 84 * f0 + 112 * k2 + 168 * k3 + 56 * k4 + 56 * r0 + 28 * r1)
  clear s0 f0 k2 k3 k4 r0 r1 hw
  have hw2 : w = 14 * q ∨ (14 * q < w ∧ w < 15 * q) ∨ w = 15 * q ∨ (15 * q < w ∧ w < 16 * q) ∨ w = 16 * q := by omega
  rcases hw2 with hw2 | hw2 | hw2 | hw2 | hw2
  · have hx := eq_affine (z := 0) (![2, 0, 2, 2, 2, 2, 14, -42] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 0 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 14 * q + 0 * 0 by omega) (show x 7 = -42 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (0) (-42) 1 (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - 14 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = 14 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![2, 0, 2, 2, 2, 2, 14, -42] : Fin 8 → ℤ) (![-1, 1, 0, 0, 0, -1, 1, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + -1 * z by omega) (show x 1 = 0 * q + 1 * z by omega) (show x 2 = 2 * q + 0 * z by omega) (show x 3 = 2 * q + 0 * z by omega) (show x 4 = 2 * q + 0 * z by omega) (show x 5 = 2 * q + -1 * z by omega) (show x 6 = 14 * q + 1 * z by omega) (show x 7 = -42 * q + 0 * z by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (1) (-42) 1 (by decide +kernel)
  · have hx := eq_affine (z := 0) (![1, 1, 2, 2, 2, 1, 15, -42] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 1 * q + 0 * 0 by omega) (show x 1 = 1 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 1 * q + 0 * 0 by omega) (show x 6 = 15 * q + 0 * 0 by omega) (show x 7 = -42 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (0) (-42) 1 (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - 15 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = 15 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![1, 1, 2, 2, 2, 1, 15, -42] : Fin 8 → ℤ) (![-1, 1, 0, 0, 0, -1, 1, 0] : Fin 8 → ℤ) (show x 0 = 1 * q + -1 * z by omega) (show x 1 = 1 * q + 1 * z by omega) (show x 2 = 2 * q + 0 * z by omega) (show x 3 = 2 * q + 0 * z by omega) (show x 4 = 2 * q + 0 * z by omega) (show x 5 = 1 * q + -1 * z by omega) (show x 6 = 15 * q + 1 * z by omega) (show x 7 = -42 * q + 0 * z by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (1) (-42) 1 (by decide +kernel)
  · have hx := eq_affine (z := 0) (![0, 2, 2, 2, 2, 0, 16, -42] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 0 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 0 * q + 0 * 0 by omega) (show x 6 = 16 * q + 0 * 0 by omega) (show x 7 = -42 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (0) (-42) 1 (by decide +kernel)

theorem bad13_10_55 : Bad13 7 6 [0, 0, 0, 0, 1, 1, 1, 1] 64138 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 2, 0, 2, 2, 2, 3, 3], []) by decide +kernel)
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
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![2, 2, 0, 2, 2, 2, 16, -44] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 0 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 16 * q + 0 * 0 by omega) (show x 7 = -44 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 1 (0) (-44) 1 (by decide +kernel)

theorem bad13_10_56 : Bad13 7 6 [0, 0, 0, 0, 1, 1, 1, 1] 36099165767466683 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 2, 3, 2, 2, 3, 3, 3], [[1, 0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 1, 0, 0]]) by decide +kernel)
  have s0 := sum13_7 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have p0 := h.nonneg 0 (by decide)
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have r0 := hr [1, 0, 1, 0, 0, 0, 0, 0] (by decide) rfl
  have r1 := hr [0, 0, 1, 0, 0, 1, 0, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0 r1
  obtain ⟨w, hw⟩ : ∃ w, x 7 = 1 * w + 0 * q := ⟨(x 7 - 0 * q) / 1, by omega⟩
  rw [show ((13 - 1 : ℕ) : ℤ) = 12 from rfl] at f0
  have e0 : x 0 = -1 * w + -42 * q := mul_left_cancel₀ (show (28 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 84 * f0 + 84 * k1 + 168 * k3 + 56 * k4 + 84 * r0 + 28 * r1 + (-28) * hw)
  have e1 : x 1 = 0 * w + 2 * q := by linear_combination k1
  have e2 : x 2 = 1 * w + 44 * q := mul_left_cancel₀ (show (28 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-84) * f0 + (-84) * k1 + (-168) * k3 + (-56) * k4 + (-56) * r0 + (-28) * r1 + 28 * hw)
  have e3 : x 3 = 0 * w + 2 * q := by linear_combination k3
  have e4 : x 4 = 0 * w + 2 * q := by linear_combination k4
  have e5 : x 5 = -1 * w + -42 * q := mul_left_cancel₀ (show (28 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 84 * f0 + 84 * k1 + 168 * k3 + 56 * k4 + 56 * r0 + 56 * r1 + (-28) * hw)
  have e6 : x 6 = 0 * w + 16 * q := mul_left_cancel₀ (show (28 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-56) * f0 + (-84) * k1 + (-168) * k3 + (-84) * k4 + (-56) * r0 + (-56) * r1)
  have e7 : x 7 = 1 * w + 0 * q := by linear_combination hw
  clear s0 f0 k1 k3 k4 r0 r1 hw
  have hw2 : w = -44 * q ∨ (-44 * q < w ∧ w < -43 * q) ∨ w = -43 * q ∨ (-43 * q < w ∧ w < -42 * q) ∨ w = -42 * q := by omega
  rcases hw2 with hw2 | hw2 | hw2 | hw2 | hw2
  · have hx := eq_affine (z := 0) (![2, 2, 0, 2, 2, 2, 16, -44] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 0 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 16 * q + 0 * 0 by omega) (show x 7 = -44 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (0) (-44) 1 (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - -44 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = -44 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![2, 2, 0, 2, 2, 2, 16, -44] : Fin 8 → ℤ) (![-1, 0, 1, 0, 0, -1, 0, 1] : Fin 8 → ℤ) (show x 0 = 2 * q + -1 * z by omega) (show x 1 = 2 * q + 0 * z by omega) (show x 2 = 0 * q + 1 * z by omega) (show x 3 = 2 * q + 0 * z by omega) (show x 4 = 2 * q + 0 * z by omega) (show x 5 = 2 * q + -1 * z by omega) (show x 6 = 16 * q + 0 * z by omega) (show x 7 = -44 * q + 1 * z by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact T.not_down H 1 (1) (20) 4 (by decide +kernel)
  · have hx := eq_affine (z := 0) (![1, 2, 1, 2, 2, 1, 16, -43] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 1 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 1 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 1 * q + 0 * 0 by omega) (show x 6 = 16 * q + 0 * 0 by omega) (show x 7 = -43 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (0) (-43) 1 (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - -43 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = -43 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![1, 2, 1, 2, 2, 1, 16, -43] : Fin 8 → ℤ) (![-1, 0, 1, 0, 0, -1, 0, 1] : Fin 8 → ℤ) (show x 0 = 1 * q + -1 * z by omega) (show x 1 = 2 * q + 0 * z by omega) (show x 2 = 1 * q + 1 * z by omega) (show x 3 = 2 * q + 0 * z by omega) (show x 4 = 2 * q + 0 * z by omega) (show x 5 = 1 * q + -1 * z by omega) (show x 6 = 16 * q + 0 * z by omega) (show x 7 = -43 * q + 1 * z by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact T.not_down H 1 (1) (20) 4 (by decide +kernel)
  · have hx := eq_affine (z := 0) (![0, 2, 2, 2, 2, 0, 16, -42] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 0 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 0 * q + 0 * 0 by omega) (show x 6 = 16 * q + 0 * 0 by omega) (show x 7 = -42 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (0) (-42) 1 (by decide +kernel)

theorem bad13_10_57 : Bad13 7 6 [0, 0, 0, 0, 1, 1, 1, 1] 62114 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 0, 2, 2, 2, 0, 3, 3], []) by decide +kernel)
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
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 0 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![2, 0, 2, 2, 2, 0, 18, -44] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 0 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 0 * q + 0 * 0 by omega) (show x 6 = 18 * q + 0 * 0 by omega) (show x 7 = -44 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 1 (0) (-44) 1 (by decide +kernel)

theorem bad13_10_58 : Bad13 7 6 [0, 0, 0, 0, 1, 1, 1, 1] 61610 := by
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

theorem bad13_10_59 : Bad13 7 6 [0, 0, 0, 1, 1, 1, 1, 1] 64170 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 2, 2, 2, 2, 2, 3, 3], []) by decide +kernel)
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
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![2, 2, 2, 2, 2, 2, 12, -42] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 12 * q + 0 * 0 by omega) (show x 7 = -42 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 1 (0) (-42) 1 (by decide +kernel)

theorem bad13_10_60 : Bad13 7 6 [0, 0, 0, 1, 1, 1, 1, 1] 64168 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([0, 2, 2, 2, 2, 2, 3, 3], []) by decide +kernel)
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
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![0, 2, 2, 2, 2, 2, 16, -46] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 0 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 16 * q + 0 * 0 by omega) (show x 7 = -46 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 1 (0) (-46) 1 (by decide +kernel)

theorem bad13_10_61 : Bad13 7 6 [0, 0, 0, 1, 1, 1, 1, 1] 62122 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 2, 2, 2, 2, 0, 3, 3], []) by decide +kernel)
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
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 0 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![2, 2, 2, 2, 2, 0, 16, -44] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 0 * q + 0 * 0 by omega) (show x 6 = 16 * q + 0 * 0 by omega) (show x 7 = -44 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 1 (0) (-44) 1 (by decide +kernel)

theorem bad13_10_62 : Bad13 7 6 [0, 0, 0, 1, 1, 1, 1, 1] 2147614379 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 2, 2, 2, 2, 3, 3, 3], [[1, 0, 0, 0, 0, 1, 0, 0]]) by decide +kernel)
  have s0 := sum13_7 S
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
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have r0 := hr [1, 0, 0, 0, 0, 1, 0, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0
  obtain ⟨w, hw⟩ : ∃ w, x 7 = 1 * w + 0 * q := ⟨(x 7 - 0 * q) / 1, by omega⟩
  rw [show ((13 - 1 : ℕ) : ℤ) = 12 from rfl] at f0
  have e0 : x 0 = 1 * w + 46 * q := mul_left_cancel₀ (show (28 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-84) * f0 + (-84) * k1 + (-112) * k2 + (-84) * k3 + (-56) * k4 + (-28) * r0 + 28 * hw)
  have e1 : x 1 = 0 * w + 2 * q := by linear_combination k1
  have e2 : x 2 = 0 * w + 2 * q := by linear_combination k2
  have e3 : x 3 = 0 * w + 2 * q := by linear_combination k3
  have e4 : x 4 = 0 * w + 2 * q := by linear_combination k4
  have e5 : x 5 = -1 * w + -44 * q := mul_left_cancel₀ (show (28 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 84 * f0 + 84 * k1 + 112 * k2 + 84 * k3 + 56 * k4 + 56 * r0 + (-28) * hw)
  have e6 : x 6 = 0 * w + 16 * q := mul_left_cancel₀ (show (28 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-56) * f0 + (-84) * k1 + (-112) * k2 + (-112) * k3 + (-84) * k4 + (-56) * r0)
  have e7 : x 7 = 1 * w + 0 * q := by linear_combination hw
  clear s0 f0 k1 k2 k3 k4 r0 hw
  have hw2 : w = -46 * q ∨ (-46 * q < w ∧ w < -45 * q) ∨ w = -45 * q ∨ (-45 * q < w ∧ w < -44 * q) ∨ w = -44 * q := by omega
  rcases hw2 with hw2 | hw2 | hw2 | hw2 | hw2
  · have hx := eq_affine (z := 0) (![0, 2, 2, 2, 2, 2, 16, -46] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 0 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 16 * q + 0 * 0 by omega) (show x 7 = -46 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (0) (-46) 1 (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - -46 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = -46 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![0, 2, 2, 2, 2, 2, 16, -46] : Fin 8 → ℤ) (![1, 0, 0, 0, 0, -1, 0, 1] : Fin 8 → ℤ) (show x 0 = 0 * q + 1 * z by omega) (show x 1 = 2 * q + 0 * z by omega) (show x 2 = 2 * q + 0 * z by omega) (show x 3 = 2 * q + 0 * z by omega) (show x 4 = 2 * q + 0 * z by omega) (show x 5 = 2 * q + -1 * z by omega) (show x 6 = 16 * q + 0 * z by omega) (show x 7 = -46 * q + 1 * z by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact T.not_down H 1 (1) (22) 4 (by decide +kernel)
  · have hx := eq_affine (z := 0) (![1, 2, 2, 2, 2, 1, 16, -45] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 1 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 1 * q + 0 * 0 by omega) (show x 6 = 16 * q + 0 * 0 by omega) (show x 7 = -45 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (0) (-45) 1 (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - -45 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = -45 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![1, 2, 2, 2, 2, 1, 16, -45] : Fin 8 → ℤ) (![1, 0, 0, 0, 0, -1, 0, 1] : Fin 8 → ℤ) (show x 0 = 1 * q + 1 * z by omega) (show x 1 = 2 * q + 0 * z by omega) (show x 2 = 2 * q + 0 * z by omega) (show x 3 = 2 * q + 0 * z by omega) (show x 4 = 2 * q + 0 * z by omega) (show x 5 = 1 * q + -1 * z by omega) (show x 6 = 16 * q + 0 * z by omega) (show x 7 = -45 * q + 1 * z by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact T.not_down H 1 (1) (22) 4 (by decide +kernel)
  · have hx := eq_affine (z := 0) (![2, 2, 2, 2, 2, 0, 16, -44] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 0 * q + 0 * 0 by omega) (show x 6 = 16 * q + 0 * 0 by omega) (show x 7 = -44 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (0) (-44) 1 (by decide +kernel)

theorem bad13_10_63 : Bad13 7 6 [0, 0, 0, 1, 1, 1, 1, 1] 64162 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 0, 2, 2, 2, 2, 3, 3], []) by decide +kernel)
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
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![2, 0, 2, 2, 2, 2, 18, -48] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 0 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 18 * q + 0 * 0 by omega) (show x 7 = -48 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 1 (0) (-48) 1 (by decide +kernel)

theorem bad13_10_64 : Bad13 7 6 [0, 0, 0, 1, 1, 1, 1, 1] 63658 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 2, 2, 2, 0, 2, 3, 3], []) by decide +kernel)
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
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![2, 2, 2, 2, 0, 2, 18, -46] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 0 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 18 * q + 0 * 0 by omega) (show x 7 = -46 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 1 (0) (-46) 1 (by decide +kernel)

theorem bad13_10_65 : Bad13 7 6 [0, 0, 1, 1, 1, 1, 1, 1] 64170 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 2, 2, 2, 2, 2, 3, 3], []) by decide +kernel)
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
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![2, 2, 2, 2, 2, 2, 16, -48] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 16 * q + 0 * 0 by omega) (show x 7 = -48 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 1 (0) (-48) 1 (by decide +kernel)

theorem bad13_10_66 : Bad13 7 6 [0, 0, 1, 1, 1, 1, 1, 1] 62122 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 2, 2, 2, 2, 0, 3, 3], []) by decide +kernel)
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
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 0 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![2, 2, 2, 2, 2, 0, 20, -50] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 0 * q + 0 * 0 by omega) (show x 6 = 20 * q + 0 * 0 by omega) (show x 7 = -50 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 1 (0) (-50) 1 (by decide +kernel)

theorem bad13_10_67 : Bad13 7 6 [0, 1, 0, 1, 1, 1, 1, 1] 64170 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 2, 2, 2, 2, 2, 3, 3], []) by decide +kernel)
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
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![2, 2, 2, 2, 2, 2, 16, -48] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 16 * q + 0 * 0 by omega) (show x 7 = -48 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 1 (0) (-48) 1 (by decide +kernel)

theorem bad13_10_68 : Bad13 7 6 [0, 1, 0, 1, 1, 1, 1, 1] 64162 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 0, 2, 2, 2, 2, 3, 3], []) by decide +kernel)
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
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![2, 0, 2, 2, 2, 2, 18, -48] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 0 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 18 * q + 0 * 0 by omega) (show x 7 = -48 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 1 (0) (-48) 1 (by decide +kernel)

theorem bad13_10_69 : Bad13 7 6 [0, 1, 0, 1, 1, 1, 1, 1] 62122 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 2, 2, 2, 2, 0, 3, 3], []) by decide +kernel)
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
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 0 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![2, 2, 2, 2, 2, 0, 20, -50] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 0 * q + 0 * 0 by omega) (show x 6 = 20 * q + 0 * 0 by omega) (show x 7 = -50 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 1 (0) (-50) 1 (by decide +kernel)

theorem bad13_10_70 : Bad13 7 6 [0, 1, 0, 1, 1, 1, 1, 1] 2148073134 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 3, 2, 2, 2, 3, 3, 3], [[0, 1, 0, 0, 0, 1, 0, 0]]) by decide +kernel)
  have s0 := sum13_7 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 2 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have r0 := hr [0, 1, 0, 0, 0, 1, 0, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0
  obtain ⟨w, hw⟩ : ∃ w, x 7 = 1 * w + 0 * q := ⟨(x 7 - 0 * q) / 1, by omega⟩
  rw [show ((13 - 1 : ℕ) : ℤ) = 12 from rfl] at f0
  have e0 : x 0 = 0 * w + 2 * q := by linear_combination k0
  have e1 : x 1 = -1 * w + -48 * q := mul_left_cancel₀ (show (28 : ℤ) ≠ 0 by decide) (by linear_combination (-1) * s0 + 84 * f0 + 56 * k0 + 112 * k2 + 84 * k3 + 56 * k4 + 28 * r0 + (-28) * hw)
  have e2 : x 2 = 0 * w + 2 * q := by linear_combination k2
  have e3 : x 3 = 0 * w + 2 * q := by linear_combination k3
  have e4 : x 4 = 0 * w + 2 * q := by linear_combination k4
  have e5 : x 5 = 1 * w + 50 * q := mul_left_cancel₀ (show (28 : ℤ) ≠ 0 by decide) (by linear_combination s0 + (-84) * f0 + (-56) * k0 + (-112) * k2 + (-84) * k3 + (-56) * k4 + 28 * hw)
  have e6 : x 6 = -1 * w + -30 * q := by linear_combination f0 + (-1) * k3 + (-1) * k4 + (-1) * r0 + (-1) * hw
  have e7 : x 7 = 1 * w + 0 * q := by linear_combination hw
  clear s0 f0 k0 k2 k3 k4 r0 hw
  have hw2 : w = -50 * q ∨ (-50 * q < w ∧ w < -49 * q) ∨ w = -49 * q ∨ (-49 * q < w ∧ w < -48 * q) ∨ w = -48 * q := by omega
  rcases hw2 with hw2 | hw2 | hw2 | hw2 | hw2
  · have hx := eq_affine (z := 0) (![2, 2, 2, 2, 2, 0, 20, -50] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 0 * q + 0 * 0 by omega) (show x 6 = 20 * q + 0 * 0 by omega) (show x 7 = -50 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (0) (-50) 1 (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - -50 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = -50 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![2, 2, 2, 2, 2, 0, 20, -50] : Fin 8 → ℤ) (![0, -1, 0, 0, 0, 1, -1, 1] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * z by omega) (show x 1 = 2 * q + -1 * z by omega) (show x 2 = 2 * q + 0 * z by omega) (show x 3 = 2 * q + 0 * z by omega) (show x 4 = 2 * q + 0 * z by omega) (show x 5 = 0 * q + 1 * z by omega) (show x 6 = 20 * q + -1 * z by omega) (show x 7 = -50 * q + 1 * z by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (1) (-30) 1 (by decide +kernel)
  · have hx := eq_affine (z := 0) (![2, 1, 2, 2, 2, 1, 19, -49] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 1 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 1 * q + 0 * 0 by omega) (show x 6 = 19 * q + 0 * 0 by omega) (show x 7 = -49 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (0) (-49) 1 (by decide +kernel)
  · obtain ⟨z, hz⟩ : ∃ z, z = w - -49 * q := ⟨_, rfl⟩
    replace hz : 0 < z ∧ z < q ∧ w = -49 * q + z := by omega
    obtain ⟨z0, z1, z2⟩ := hz
    have hz : 0 < z ∧ z < q := ⟨z0, z1⟩
    have hx := eq_affine (z := z) (![2, 1, 2, 2, 2, 1, 19, -49] : Fin 8 → ℤ) (![0, -1, 0, 0, 0, 1, -1, 1] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * z by omega) (show x 1 = 1 * q + -1 * z by omega) (show x 2 = 2 * q + 0 * z by omega) (show x 3 = 2 * q + 0 * z by omega) (show x 4 = 2 * q + 0 * z by omega) (show x 5 = 1 * q + 1 * z by omega) (show x 6 = 19 * q + -1 * z by omega) (show x 7 = -49 * q + 1 * z by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q z (none) := ⟨by decide, hq, hx, .inr hz, h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (1) (-30) 1 (by decide +kernel)
  · have hx := eq_affine (z := 0) (![2, 0, 2, 2, 2, 2, 18, -48] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 0 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 18 * q + 0 * 0 by omega) (show x 7 = -48 * q + 0 * 0 by omega)
    have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
    exact T.not_up H 1 (0) (-48) 1 (by decide +kernel)

theorem bad13_10_71 : Bad13 7 6 [0, 1, 1, 1, 1, 1, 1, 1] 64170 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 2, 2, 2, 2, 2, 3, 3], []) by decide +kernel)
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
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![2, 2, 2, 2, 2, 2, 20, -54] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 20 * q + 0 * 0 by omega) (show x 7 = -54 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 1 (0) (-54) 1 (by decide +kernel)

theorem bad13_10_72 : Bad13 7 6 [1, 0, 1, 1, 1, 1, 1, 1] 64170 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 2, 2, 2, 2, 2, 3, 3], []) by decide +kernel)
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
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![2, 2, 2, 2, 2, 2, 20, -54] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 20 * q + 0 * 0 by omega) (show x 7 = -54 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 7 6 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_up H 1 (0) (-54) 1 (by decide +kernel)

theorem bad13_11_0 : Bad13 7 6 [0, 1, 1, 2, 2, 2, 2, 1] 64170 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 2, 2, 2, 2, 2, 3, 3], []) by decide +kernel)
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
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  omega

theorem bad13_11_1 : Bad13 7 6 [0, 1, 1, 2, 2, 2, 2, 1] 62122 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 2, 2, 2, 2, 0, 3, 3], []) by decide +kernel)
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
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 0 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  omega

theorem bad13_11_2 : Bad13 7 6 [0, 1, 1, 2, 2, 2, 2, 1] 64168 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([0, 2, 2, 2, 2, 2, 3, 3], []) by decide +kernel)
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
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  omega

theorem bad13_11_3 : Bad13 7 6 [0, 1, 1, 2, 2, 2, 2, 1] 64162 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 0, 2, 2, 2, 2, 3, 3], []) by decide +kernel)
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
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  omega

theorem bad13_11_4 : Bad13 7 6 [0, 1, 1, 2, 2, 2, 2, 1] 63658 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 2, 2, 2, 0, 2, 3, 3], []) by decide +kernel)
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
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  omega

theorem bad13_11_5 : Bad13 7 6 [0, 1, 1, 2, 2, 2, 2, 1] 2148073134 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 3, 2, 2, 2, 3, 3, 3], [[0, 1, 0, 0, 0, 1, 0, 0]]) by decide +kernel)
  have s0 := sum13_7 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 2 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have r0 := hr [0, 1, 0, 0, 0, 1, 0, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0
  omega

theorem bad13_11_6 : Bad13 7 6 [0, 1, 1, 2, 2, 2, 2, 1] 62114 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 0, 2, 2, 2, 0, 3, 3], []) by decide +kernel)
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
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 0 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  omega

theorem bad13_11_7 : Bad13 7 6 [0, 1, 1, 2, 2, 2, 2, 1] 64138 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 2, 0, 2, 2, 2, 3, 3], []) by decide +kernel)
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
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  omega

theorem bad13_11_8 : Bad13 7 6 [0, 1, 1, 2, 2, 2, 2, 1] 62120 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([0, 2, 2, 2, 2, 0, 3, 3], []) by decide +kernel)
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
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have k5 : x 5 = 0 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  omega

theorem bad13_11_9 : Bad13 7 6 [0, 1, 1, 2, 2, 2, 2, 1] 36099165767466683 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 2, 3, 2, 2, 3, 3, 3], [[1, 0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 1, 0, 0]]) by decide +kernel)
  have s0 := sum13_7 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have p0 := h.nonneg 0 (by decide)
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have r0 := hr [1, 0, 1, 0, 0, 0, 0, 0] (by decide) rfl
  have r1 := hr [0, 0, 1, 0, 0, 1, 0, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0 r1
  omega

theorem bad13_11_10 : Bad13 7 6 [0, 1, 1, 2, 2, 2, 2, 1] 61610 := by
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
  omega

theorem bad13_11_11 : Bad13 7 6 [0, 1, 1, 2, 2, 2, 2, 1] 64042 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 2, 2, 0, 2, 2, 3, 3], []) by decide +kernel)
  have s0 := sum13_7 S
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
  have p6 := h.nonneg 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  omega

theorem bad13_11_12 : Bad13 7 6 [0, 1, 1, 2, 2, 2, 2, 1] 36591747274440682 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 2, 2, 3, 3, 3, 3, 3], [[0, 0, 0, 1, 1, 0, 0, 0], [0, 0, 0, 1, 0, 1, 0, 0]]) by decide +kernel)
  have s0 := sum13_7 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 2 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have r0 := hr [0, 0, 0, 1, 1, 0, 0, 0] (by decide) rfl
  have r1 := hr [0, 0, 0, 1, 0, 1, 0, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0 r1
  omega

end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
