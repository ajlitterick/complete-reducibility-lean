/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.E8Thirteen.Base

/-!
# Type `E₈` in characteristic `13`: the states at the end of the chains, part 8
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

theorem bad13_11_61 : Bad13 7 6 [1, 1, 2, 3, 2, 2, 2, 1] 62122 := by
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

theorem bad13_11_62 : Bad13 7 6 [1, 1, 2, 3, 2, 2, 2, 1] 2147614379 := by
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
  omega

theorem bad13_11_63 : Bad13 7 6 [1, 1, 2, 3, 2, 2, 2, 1] 64162 := by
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

theorem bad13_11_64 : Bad13 7 6 [1, 1, 2, 3, 2, 2, 2, 1] 64138 := by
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

theorem bad13_11_65 : Bad13 7 6 [1, 1, 2, 3, 3, 2, 2, 1] 64170 := by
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

theorem bad13_11_66 : Bad13 7 6 [1, 1, 2, 3, 3, 2, 2, 1] 64168 := by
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

theorem bad13_11_67 : Bad13 7 6 [1, 2, 2, 3, 2, 2, 2, 1] 64170 := by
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

theorem bad13_11_68 : Bad13 7 6 [1, 2, 2, 3, 2, 2, 2, 1] 64168 := by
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

theorem bad13_11_69 : Bad13 7 6 [1, 2, 2, 3, 2, 2, 2, 1] 64162 := by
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

theorem bad13_11_70 : Bad13 7 6 [1, 2, 2, 3, 2, 2, 2, 1] 653999 := by
  intro i x c l₂ q hq hq0 hq1 S T h hg hg₂ hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 3, 2, 2, 2, 2, 3, 3], [[1, 1, 0, 0, 0, 0, 0, 0]]) by decide +kernel)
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
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have r0 := hr [1, 1, 0, 0, 0, 0, 0, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0
  omega

theorem bad13_11_71 : Bad13 7 6 [1, 1, 2, 3, 3, 3, 2, 1] 64170 := by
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

theorem bad13_11_72 : Bad13 7 6 [1, 2, 2, 3, 3, 2, 2, 1] 64170 := by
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

theorem bad13_12_0 : Bad13' 7 [0, 0, 0, 0, 0, 0, 0, 1] 60074 := by
  intro i x c l₂ q hq hq0 hq1 S T h hb hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 2, 2, 2, 2, 2, 2, 3], []) by decide +kernel)
  have s0 := sum13_7 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 2 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
  have b0 := hb 0 (by decide)
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have b1 := hb 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have b2 := hb 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have b3 := hb 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have b4 := hb 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have b5 := hb 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have b6 := hb 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  omega

theorem bad13_12_1 : Bad13' 7 [0, 0, 0, 0, 0, 0, 0, 1] 60072 := by
  intro i x c l₂ q hq hq0 hq1 S T h hb hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([0, 2, 2, 2, 2, 2, 2, 3], []) by decide +kernel)
  have s0 := sum13_7 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 0 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
  have b0 := hb 0 (by decide)
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have b1 := hb 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have b2 := hb 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have b3 := hb 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have b4 := hb 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have b5 := hb 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have b6 := hb 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  omega

theorem bad13_12_2 : Bad13' 7 [0, 0, 0, 0, 0, 0, 0, 1] 60066 := by
  intro i x c l₂ q hq hq0 hq1 S T h hb hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 0, 2, 2, 2, 2, 2, 3], []) by decide +kernel)
  have s0 := sum13_7 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 2 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
  have b0 := hb 0 (by decide)
  have k1 : x 1 = 0 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have b1 := hb 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have b2 := hb 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have b3 := hb 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have b4 := hb 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have b5 := hb 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have b6 := hb 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_scaled hq (![2, 0, 2, 2, 2, 2, 2, -24] : Fin 8 → ℤ) (show x 0 = 2 * q by omega) (show x 1 = 0 * q by omega) (show x 2 = 2 * q by omega) (show x 3 = 2 * q by omega) (show x 4 = 2 * q by omega) (show x 5 = 2 * q by omega) (show x 6 = 2 * q by omega) (show x 7 = -24 * q by omega)
  exact T.not_eig hx 1 (2) [1, 3, 5, 11] (by decide +kernel)

theorem bad13_12_3 : Bad13' 7 [0, 0, 0, 0, 0, 0, 0, 1] 649903 := by
  intro i x c l₂ q hq hq0 hq1 S T h hb hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 3, 2, 2, 2, 2, 2, 3], [[1, 1, 0, 0, 0, 0, 0, 0]]) by decide +kernel)
  have s0 := sum13_7 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have p0 := h.nonneg 0 (by decide)
  have b0 := hb 0 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have b1 := hb 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have b2 := hb 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have b3 := hb 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have b4 := hb 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have b5 := hb 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have b6 := hb 6 (by decide)
  have r0 := hr [1, 1, 0, 0, 0, 0, 0, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0
  have hx := eq_scaled hq (![2, 0, 2, 2, 2, 2, 2, -24] : Fin 8 → ℤ) (show x 0 = 2 * q by omega) (show x 1 = 0 * q by omega) (show x 2 = 2 * q by omega) (show x 3 = 2 * q by omega) (show x 4 = 2 * q by omega) (show x 5 = 2 * q by omega) (show x 6 = 2 * q by omega) (show x 7 = -24 * q by omega)
  exact T.not_eig hx 1 (2) [1, 3, 5, 11] (by decide +kernel)

theorem bad13_12_4 : Bad13' 7 [0, 0, 0, 0, 0, 0, 0, 1] 60042 := by
  intro i x c l₂ q hq hq0 hq1 S T h hb hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 2, 0, 2, 2, 2, 2, 3], []) by decide +kernel)
  have s0 := sum13_7 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 2 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
  have b0 := hb 0 (by decide)
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have b1 := hb 1 (by decide)
  have k2 : x 2 = 0 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have b2 := hb 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have b3 := hb 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have b4 := hb 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have b5 := hb 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have b6 := hb 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  omega

theorem bad13_12_5 : Bad13' 7 [0, 0, 0, 0, 0, 0, 0, 1] 51882 := by
  intro i x c l₂ q hq hq0 hq1 S T h hb hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 2, 2, 2, 2, 2, 0, 3], []) by decide +kernel)
  have s0 := sum13_7 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 2 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
  have b0 := hb 0 (by decide)
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have b1 := hb 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have b2 := hb 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have b3 := hb 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have b4 := hb 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have b5 := hb 5 (by decide)
  have k6 : x 6 = 0 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have b6 := hb 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  have hx := eq_affine (z := 0) (![2, 2, 2, 2, 2, 2, 0, -24] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 0 * q + 0 * 0 by omega) (show x 7 = -24 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 7 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_down H 1 (0) (24) 1 (by decide +kernel)

theorem bad13_12_6 : Bad13' 7 [0, 0, 0, 0, 0, 0, 0, 1] 58026 := by
  intro i x c l₂ q hq hq0 hq1 S T h hb hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 2, 2, 2, 2, 0, 2, 3], []) by decide +kernel)
  have s0 := sum13_7 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 2 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
  have b0 := hb 0 (by decide)
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have b1 := hb 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have b2 := hb 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have b3 := hb 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have b4 := hb 4 (by decide)
  have k5 : x 5 = 0 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have b5 := hb 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have b6 := hb 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  omega

theorem bad13_12_7 : Bad13' 7 [0, 0, 0, 0, 0, 0, 0, 1] 19327418026 := by
  intro i x c l₂ q hq hq0 hq1 S T h hb hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 2, 2, 2, 2, 3, 3, 3], [[0, 0, 0, 0, 0, 1, 1, 0]]) by decide +kernel)
  have s0 := sum13_7 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 2 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
  have b0 := hb 0 (by decide)
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have b1 := hb 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have b2 := hb 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have b3 := hb 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have b4 := hb 4 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have b5 := hb 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have b6 := hb 6 (by decide)
  have r0 := hr [0, 0, 0, 0, 0, 1, 1, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0
  have hx := eq_affine (z := 0) (![2, 2, 2, 2, 2, 2, 0, -24] : Fin 8 → ℤ) (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) (show x 0 = 2 * q + 0 * 0 by omega) (show x 1 = 2 * q + 0 * 0 by omega) (show x 2 = 2 * q + 0 * 0 by omega) (show x 3 = 2 * q + 0 * 0 by omega) (show x 4 = 2 * q + 0 * 0 by omega) (show x 5 = 2 * q + 0 * 0 by omega) (show x 6 = 0 * q + 0 * 0 by omega) (show x 7 = -24 * q + 0 * 0 by omega)
  have H : Hyp 13 i 8 7 7 x _ _ q 0 (none) := ⟨by decide, hq, hx, .inl (by decide), h.nonneg, .inl rfl⟩
  exact T.not_down H 1 (0) (24) 1 (by decide +kernel)

theorem bad13_12_8 : Bad13' 7 [0, 0, 0, 0, 0, 0, 0, 1] 59562 := by
  intro i x c l₂ q hq hq0 hq1 S T h hb hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 2, 2, 2, 0, 2, 2, 3], []) by decide +kernel)
  have s0 := sum13_7 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 2 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
  have b0 := hb 0 (by decide)
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have b1 := hb 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have b2 := hb 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have b3 := hb 3 (by decide)
  have k4 : x 4 = 0 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have b4 := hb 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have b5 := hb 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have b6 := hb 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  omega

theorem bad13_12_9 : Bad13' 7 [0, 0, 0, 0, 0, 0, 0, 1] 2415980458 := by
  intro i x c l₂ q hq hq0 hq1 S T h hb hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 2, 2, 2, 3, 3, 2, 3], [[0, 0, 0, 0, 1, 1, 0, 0]]) by decide +kernel)
  have s0 := sum13_7 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 2 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
  have b0 := hb 0 (by decide)
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have b1 := hb 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have b2 := hb 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have b3 := hb 3 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have b4 := hb 4 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have b5 := hb 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have b6 := hb 6 (by decide)
  have r0 := hr [0, 0, 0, 0, 1, 1, 0, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0
  omega

theorem bad13_12_10 : Bad13' 7 [0, 0, 0, 0, 0, 0, 0, 1] 60064 := by
  intro i x c l₂ q hq hq0 hq1 S T h hb hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([0, 0, 2, 2, 2, 2, 2, 3], []) by decide +kernel)
  have s0 := sum13_7 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 0 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
  have b0 := hb 0 (by decide)
  have k1 : x 1 = 0 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have b1 := hb 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have b2 := hb 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have b3 := hb 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have b4 := hb 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have b5 := hb 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have b6 := hb 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  omega

theorem bad13_12_11 : Bad13' 7 [0, 0, 0, 0, 0, 0, 0, 1] 79164841519807 := by
  intro i x c l₂ q hq hq0 hq1 S T h hb hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 3, 3, 2, 2, 2, 2, 3], [[1, 0, 1, 0, 0, 0, 0, 0], [0, 1, 1, 0, 0, 0, 0, 0]]) by decide +kernel)
  have s0 := sum13_7 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have p0 := h.nonneg 0 (by decide)
  have b0 := hb 0 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have b1 := hb 1 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have b2 := hb 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have b3 := hb 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have b4 := hb 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have b5 := hb 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have b6 := hb 6 (by decide)
  have r0 := hr [1, 0, 1, 0, 0, 0, 0, 0] (by decide) rfl
  have r1 := hr [0, 1, 1, 0, 0, 0, 0, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0 r1
  omega

theorem bad13_12_12 : Bad13' 7 [0, 0, 0, 0, 0, 0, 0, 1] 324259175318290091 := by
  intro i x c l₂ q hq hq0 hq1 S T h hb hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 2, 2, 2, 2, 3, 3, 3], [[1, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1, 1, 0]]) by decide +kernel)
  have s0 := sum13_7 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have p0 := h.nonneg 0 (by decide)
  have b0 := hb 0 (by decide)
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have b1 := hb 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have b2 := hb 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have b3 := hb 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have b4 := hb 4 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have b5 := hb 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have b6 := hb 6 (by decide)
  have r0 := hr [1, 0, 0, 0, 0, 1, 0, 0] (by decide) rfl
  have r1 := hr [0, 0, 0, 0, 0, 1, 1, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0 r1
  omega

theorem bad13_12_13 : Bad13' 7 [0, 0, 0, 0, 0, 0, 0, 1] 51880 := by
  intro i x c l₂ q hq hq0 hq1 S T h hb hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([0, 2, 2, 2, 2, 2, 0, 3], []) by decide +kernel)
  have s0 := sum13_7 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 0 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
  have b0 := hb 0 (by decide)
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have b1 := hb 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have b2 := hb 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have b3 := hb 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have b4 := hb 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have b5 := hb 5 (by decide)
  have k6 : x 6 = 0 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have b6 := hb 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  omega

theorem bad13_12_14 : Bad13' 7 [0, 0, 0, 0, 0, 0, 0, 1] 59946 := by
  intro i x c l₂ q hq hq0 hq1 S T h hb hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 2, 2, 0, 2, 2, 2, 3], []) by decide +kernel)
  have s0 := sum13_7 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 2 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
  have b0 := hb 0 (by decide)
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have b1 := hb 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have b2 := hb 2 (by decide)
  have k3 : x 3 = 0 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have b3 := hb 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have b4 := hb 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have b5 := hb 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have b6 := hb 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  omega

theorem bad13_12_15 : Bad13' 7 [0, 0, 0, 0, 0, 0, 0, 1] 302050282 := by
  intro i x c l₂ q hq hq0 hq1 S T h hb hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 2, 2, 3, 3, 2, 2, 3], [[0, 0, 0, 1, 1, 0, 0, 0]]) by decide +kernel)
  have s0 := sum13_7 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 2 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
  have b0 := hb 0 (by decide)
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have b1 := hb 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have b2 := hb 2 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have b3 := hb 3 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have b4 := hb 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have b5 := hb 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have b6 := hb 6 (by decide)
  have r0 := hr [0, 0, 0, 1, 1, 0, 0, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0
  omega

theorem bad13_12_16 : Bad13' 7 [0, 0, 0, 0, 0, 0, 0, 1] 51874 := by
  intro i x c l₂ q hq hq0 hq1 S T h hb hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 0, 2, 2, 2, 2, 0, 3], []) by decide +kernel)
  have s0 := sum13_7 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 2 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
  have b0 := hb 0 (by decide)
  have k1 : x 1 = 0 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have b1 := hb 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have b2 := hb 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have b3 := hb 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have b4 := hb 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have b5 := hb 5 (by decide)
  have k6 : x 6 = 0 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have b6 := hb 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  omega

theorem bad13_12_17 : Bad13' 7 [0, 0, 0, 0, 0, 0, 0, 1] 641711 := by
  intro i x c l₂ q hq hq0 hq1 S T h hb hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 3, 2, 2, 2, 2, 0, 3], [[1, 1, 0, 0, 0, 0, 0, 0]]) by decide +kernel)
  have s0 := sum13_7 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have p0 := h.nonneg 0 (by decide)
  have b0 := hb 0 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have b1 := hb 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have b2 := hb 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have b3 := hb 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have b4 := hb 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have b5 := hb 5 (by decide)
  have k6 : x 6 = 0 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have b6 := hb 6 (by decide)
  have r0 := hr [1, 1, 0, 0, 0, 0, 0, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0
  omega

theorem bad13_12_18 : Bad13' 7 [0, 0, 0, 0, 0, 0, 0, 1] 60040 := by
  intro i x c l₂ q hq hq0 hq1 S T h hb hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([0, 2, 0, 2, 2, 2, 2, 3], []) by decide +kernel)
  have s0 := sum13_7 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 0 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
  have b0 := hb 0 (by decide)
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have b1 := hb 1 (by decide)
  have k2 : x 2 = 0 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have b2 := hb 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have b3 := hb 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have b4 := hb 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have b5 := hb 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have b6 := hb 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  omega

theorem bad13_12_19 : Bad13' 7 [0, 0, 0, 0, 0, 0, 0, 1] 60034 := by
  intro i x c l₂ q hq hq0 hq1 S T h hb hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 0, 0, 2, 2, 2, 2, 3], []) by decide +kernel)
  have s0 := sum13_7 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 2 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
  have b0 := hb 0 (by decide)
  have k1 : x 1 = 0 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have b1 := hb 1 (by decide)
  have k2 : x 2 = 0 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have b2 := hb 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have b3 := hb 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have b4 := hb 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have b5 := hb 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have b6 := hb 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  omega

theorem bad13_12_20 : Bad13' 7 [0, 0, 0, 0, 0, 0, 0, 1] 633318731737854 := by
  intro i x c l₂ q hq hq0 hq1 S T h hb hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 3, 3, 3, 2, 2, 2, 3], [[0, 1, 0, 1, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0, 0, 0]]) by decide +kernel)
  have s0 := sum13_7 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 2 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
  have b0 := hb 0 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have b1 := hb 1 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have b2 := hb 2 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have b3 := hb 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have b4 := hb 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have b5 := hb 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have b6 := hb 6 (by decide)
  have r0 := hr [0, 1, 0, 1, 0, 0, 0, 0] (by decide) rfl
  have r1 := hr [0, 0, 1, 1, 0, 0, 0, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0 r1
  omega

theorem bad13_12_21 : Bad13' 7 [0, 0, 0, 0, 0, 0, 0, 1] 633318731279099 := by
  intro i x c l₂ q hq hq0 hq1 S T h hb hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 2, 3, 3, 2, 2, 2, 3], [[1, 0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0, 0, 0]]) by decide +kernel)
  have s0 := sum13_7 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have p0 := h.nonneg 0 (by decide)
  have b0 := hb 0 (by decide)
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have b1 := hb 1 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have b2 := hb 2 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have b3 := hb 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have b4 := hb 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have b5 := hb 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have b6 := hb 6 (by decide)
  have r0 := hr [1, 0, 0, 1, 0, 0, 0, 0] (by decide) rfl
  have r1 := hr [0, 0, 1, 1, 0, 0, 0, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0 r1
  omega

theorem bad13_12_22 : Bad13' 7 [0, 0, 0, 0, 0, 0, 0, 1] 4844175 := by
  intro i x c l₂ q hq hq0 hq1 S T h hb hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 3, 0, 2, 2, 2, 2, 3], [[1, 1, 1, 0, 0, 0, 0, 0]]) by decide +kernel)
  have s0 := sum13_7 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have p0 := h.nonneg 0 (by decide)
  have b0 := hb 0 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have b1 := hb 1 (by decide)
  have k2 : x 2 = 0 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have b2 := hb 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have b3 := hb 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have b4 := hb 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have b5 := hb 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have b6 := hb 6 (by decide)
  have r0 := hr [1, 1, 1, 0, 0, 0, 0, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0
  omega

theorem bad13_12_23 : Bad13' 7 [0, 0, 0, 0, 0, 0, 0, 1] 649871 := by
  intro i x c l₂ q hq hq0 hq1 S T h hb hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 3, 0, 2, 2, 2, 2, 3], [[1, 1, 0, 0, 0, 0, 0, 0]]) by decide +kernel)
  have s0 := sum13_7 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have p0 := h.nonneg 0 (by decide)
  have b0 := hb 0 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have b1 := hb 1 (by decide)
  have k2 : x 2 = 0 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have b2 := hb 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have b3 := hb 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have b4 := hb 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have b5 := hb 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have b6 := hb 6 (by decide)
  have r0 := hr [1, 1, 0, 0, 0, 0, 0, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0
  omega

theorem bad13_12_24 : Bad13' 7 [0, 0, 0, 0, 0, 0, 0, 1] 58024 := by
  intro i x c l₂ q hq hq0 hq1 S T h hb hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([0, 2, 2, 2, 2, 0, 2, 3], []) by decide +kernel)
  have s0 := sum13_7 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 0 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
  have b0 := hb 0 (by decide)
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have b1 := hb 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have b2 := hb 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have b3 := hb 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have b4 := hb 4 (by decide)
  have k5 : x 5 = 0 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have b5 := hb 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have b6 := hb 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  omega

theorem bad13_12_25 : Bad13' 7 [0, 0, 0, 0, 0, 0, 0, 1] 19327418024 := by
  intro i x c l₂ q hq hq0 hq1 S T h hb hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([0, 2, 2, 2, 2, 3, 3, 3], [[0, 0, 0, 0, 0, 1, 1, 0]]) by decide +kernel)
  have s0 := sum13_7 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 0 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
  have b0 := hb 0 (by decide)
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have b1 := hb 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have b2 := hb 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have b3 := hb 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have b4 := hb 4 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have b5 := hb 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have b6 := hb 6 (by decide)
  have r0 := hr [0, 0, 0, 0, 0, 1, 1, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0
  omega

theorem bad13_12_26 : Bad13' 7 [0, 0, 0, 0, 0, 0, 0, 1] 58018 := by
  intro i x c l₂ q hq hq0 hq1 S T h hb hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 0, 2, 2, 2, 0, 2, 3], []) by decide +kernel)
  have s0 := sum13_7 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 2 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
  have b0 := hb 0 (by decide)
  have k1 : x 1 = 0 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have b1 := hb 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have b2 := hb 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have b3 := hb 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have b4 := hb 4 (by decide)
  have k5 : x 5 = 0 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have b5 := hb 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have b6 := hb 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  omega

theorem bad13_12_27 : Bad13' 7 [0, 0, 0, 0, 0, 0, 0, 1] 19327418018 := by
  intro i x c l₂ q hq hq0 hq1 S T h hb hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([2, 0, 2, 2, 2, 3, 3, 3], [[0, 0, 0, 0, 0, 1, 1, 0]]) by decide +kernel)
  have s0 := sum13_7 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 2 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
  have b0 := hb 0 (by decide)
  have k1 : x 1 = 0 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have b1 := hb 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have b2 := hb 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have b3 := hb 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have b4 := hb 4 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have b5 := hb 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have b6 := hb 6 (by decide)
  have r0 := hr [0, 0, 0, 0, 0, 1, 1, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0
  omega

theorem bad13_12_28 : Bad13' 7 [0, 0, 0, 0, 0, 0, 0, 1] 647855 := by
  intro i x c l₂ q hq hq0 hq1 S T h hb hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 3, 2, 2, 2, 0, 2, 3], [[1, 1, 0, 0, 0, 0, 0, 0]]) by decide +kernel)
  have s0 := sum13_7 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have p0 := h.nonneg 0 (by decide)
  have b0 := hb 0 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have b1 := hb 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have b2 := hb 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have b3 := hb 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have b4 := hb 4 (by decide)
  have k5 : x 5 = 0 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have b5 := hb 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have b6 := hb 6 (by decide)
  have r0 := hr [1, 1, 0, 0, 0, 0, 0, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0
  omega

theorem bad13_12_29 : Bad13' 7 [0, 0, 0, 0, 0, 0, 0, 1] 324259173171330735 := by
  intro i x c l₂ q hq hq0 hq1 S T h hb hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 3, 2, 2, 2, 3, 3, 3], [[1, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 1, 0]]) by decide +kernel)
  have s0 := sum13_7 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have p0 := h.nonneg 0 (by decide)
  have b0 := hb 0 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have b1 := hb 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have b2 := hb 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have b3 := hb 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have b4 := hb 4 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have b5 := hb 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have b6 := hb 6 (by decide)
  have r0 := hr [1, 1, 0, 0, 0, 0, 0, 0] (by decide) rfl
  have r1 := hr [0, 0, 0, 0, 0, 1, 1, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0 r1
  omega

theorem bad13_12_30 : Bad13' 7 [0, 0, 0, 0, 0, 0, 0, 1] 324260292009721515 := by
  intro i x c l₂ q hq hq0 hq1 S T h hb hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 2, 2, 2, 2, 3, 3, 3], [[0, 0, 0, 0, 0, 1, 1, 0], [1, 0, 0, 0, 0, 1, 1, 0]]) by decide +kernel)
  have s0 := sum13_7 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have p0 := h.nonneg 0 (by decide)
  have b0 := hb 0 (by decide)
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have b1 := hb 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have b2 := hb 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have b3 := hb 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have b4 := hb 4 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have b5 := hb 5 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have b6 := hb 6 (by decide)
  have r0 := hr [0, 0, 0, 0, 0, 1, 1, 0] (by decide) rfl
  have r1 := hr [1, 0, 0, 0, 0, 1, 1, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0 r1
  omega

theorem bad13_12_31 : Bad13' 7 [0, 0, 0, 0, 0, 0, 0, 1] 40532396914896811 := by
  intro i x c l₂ q hq hq0 hq1 S T h hb hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 2, 2, 2, 3, 3, 2, 3], [[1, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 1, 0, 0]]) by decide +kernel)
  have s0 := sum13_7 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have p0 := h.nonneg 0 (by decide)
  have b0 := hb 0 (by decide)
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have b1 := hb 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have b2 := hb 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have b3 := hb 3 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have b4 := hb 4 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have b5 := hb 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have b6 := hb 6 (by decide)
  have r0 := hr [1, 0, 0, 0, 1, 0, 0, 0] (by decide) rfl
  have r1 := hr [0, 0, 0, 0, 1, 1, 0, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0 r1
  omega

theorem bad13_12_32 : Bad13' 7 [0, 0, 0, 0, 0, 0, 0, 1] 571746080123631 := by
  intro i x c l₂ q hq hq0 hq1 S T h hb hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 3, 2, 3, 2, 2, 2, 3], [[1, 0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0, 0, 0]]) by decide +kernel)
  have s0 := sum13_7 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have p0 := h.nonneg 0 (by decide)
  have b0 := hb 0 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have b1 := hb 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have b2 := hb 2 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have b3 := hb 3 (by decide)
  have k4 : x 4 = 2 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have b4 := hb 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have b5 := hb 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have b6 := hb 6 (by decide)
  have r0 := hr [1, 0, 0, 1, 0, 0, 0, 0] (by decide) rfl
  have r1 := hr [0, 1, 0, 1, 0, 0, 0, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0 r1
  omega

theorem bad13_12_33 : Bad13' 7 [0, 0, 0, 0, 0, 0, 0, 1] 59560 := by
  intro i x c l₂ q hq hq0 hq1 S T h hb hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([0, 2, 2, 2, 0, 2, 2, 3], []) by decide +kernel)
  have s0 := sum13_7 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 0 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
  have b0 := hb 0 (by decide)
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have b1 := hb 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have b2 := hb 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have b3 := hb 3 (by decide)
  have k4 : x 4 = 0 * q := hk 4 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have b4 := hb 4 (by decide)
  have k5 : x 5 = 2 * q := hk 5 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have b5 := hb 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have b6 := hb 6 (by decide)
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0
  omega

theorem bad13_12_34 : Bad13' 7 [0, 0, 0, 0, 0, 0, 0, 1] 2415980456 := by
  intro i x c l₂ q hq hq0 hq1 S T h hb hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([0, 2, 2, 2, 3, 3, 2, 3], [[0, 0, 0, 0, 1, 1, 0, 0]]) by decide +kernel)
  have s0 := sum13_7 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have k0 : x 0 = 0 * q := hk 0 (by decide)
  have p0 := h.nonneg 0 (by decide)
  have b0 := hb 0 (by decide)
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have b1 := hb 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have b2 := hb 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have b3 := hb 3 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have b4 := hb 4 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have b5 := hb 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have b6 := hb 6 (by decide)
  have r0 := hr [0, 0, 0, 0, 1, 1, 0, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0
  omega

theorem bad13_12_35 : Bad13' 7 [0, 0, 0, 0, 0, 0, 0, 1] 40533498573942699 := by
  intro i x c l₂ q hq hq0 hq1 S T h hb hl hE
  obtain ⟨hk, hr⟩ := sat_get hE (show dec _ = ([3, 2, 2, 2, 3, 3, 2, 3], [[0, 0, 0, 0, 1, 1, 0, 0], [1, 0, 0, 0, 1, 1, 0, 0]]) by decide +kernel)
  have s0 := sum13_7 S
  have f0 := h.first
  rw [hl, ← hq] at f0
  have p0 := h.nonneg 0 (by decide)
  have b0 := hb 0 (by decide)
  have k1 : x 1 = 2 * q := hk 1 (by decide)
  have p1 := h.nonneg 1 (by decide)
  have b1 := hb 1 (by decide)
  have k2 : x 2 = 2 * q := hk 2 (by decide)
  have p2 := h.nonneg 2 (by decide)
  have b2 := hb 2 (by decide)
  have k3 : x 3 = 2 * q := hk 3 (by decide)
  have p3 := h.nonneg 3 (by decide)
  have b3 := hb 3 (by decide)
  have p4 := h.nonneg 4 (by decide)
  have b4 := hb 4 (by decide)
  have p5 := h.nonneg 5 (by decide)
  have b5 := hb 5 (by decide)
  have k6 : x 6 = 2 * q := hk 6 (by decide)
  have p6 := h.nonneg 6 (by decide)
  have b6 := hb 6 (by decide)
  have r0 := hr [0, 0, 0, 0, 1, 1, 0, 0] (by decide) rfl
  have r1 := hr [1, 0, 0, 0, 1, 1, 0, 0] (by decide) rfl
  simp only [valN_eight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at f0 r0 r1
  omega

end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
