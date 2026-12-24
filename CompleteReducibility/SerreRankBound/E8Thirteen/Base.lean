/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.Char.Exclude
import CompleteReducibility.SerreRankBound.E8Large

/-!
# Tools for type `E₈` in characteristic `13`

`Bad13` and `Bad13'` say that a state at the end of a chain does not occur. The files `Cases1` to `Cases9` contain a proof for each state in the tables.
-/

set_option maxRecDepth 1000000
set_option linter.style.longLine false

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1

theorem fact_thirteen : Fact (Nat.Prime 13) := ⟨by norm_num⟩

instance {r : ℕ} (Z : List (List ℤ)) (j : Fin r) (D : Fin r → ℤ) (e c₀ : ℤ) : Decidable (Bnd Z j D e c₀) :=
  inferInstanceAs (Decidable (∀ l ∈ zer r :: Z, l.getD j 0 = e → -6 ≤ val D l - c₀ ∧ val D l - c₀ ≤ 6))

/-- The state `e` with the first vector `l₀` does not occur, if `α_g` has a value greater than `2 q` and is changed by the last step. -/
def Bad13 (j g : Fin 8) (l₀ : List ℕ) (e : ℕ) : Prop :=
  ∀ (i : ℕ) (x : Fin 8 → ℤ) (c : ℕ → List ℕ) (l₂ : List ℕ) (q : ℤ), q = ((13 ^ i : ℕ) : ℤ) → 0 < q → q % 12 = 1 → Sys 13 i 8 (signed posE8) j x → Lis 13 i 8 (signed posE8) j x →
    Chain 13 i 8 posE8 j x c l₂ → 2 * q < x g → (c 11).getD g 0 < l₂.getD g 0 → c 0 = l₀ → Sat q (dec e) (List.ofFn x) → False

/-- The state `e` with the first vector `l₀` does not occur, if there are no values greater than `2 q`. -/
def Bad13' (j : Fin 8) (l₀ : List ℕ) (e : ℕ) : Prop :=
  ∀ (i : ℕ) (x : Fin 8 → ℤ) (c : ℕ → List ℕ) (l₂ : List ℕ) (q : ℤ), q = ((13 ^ i : ℕ) : ℤ) → 0 < q → q % 12 = 1 → Sys 13 i 8 (signed posE8) j x → Lis 13 i 8 (signed posE8) j x →
    Chain 13 i 8 posE8 j x c l₂ → (∀ s, s ≠ j → x s ≤ 2 * q) → c 0 = l₀ → Sat q (dec e) (List.ofFn x) → False

theorem satK_get {q : ℤ} : ∀ {r : ℕ} {kn : List ℕ} {x : Fin r → ℤ}, SatK q kn (List.ofFn x) → ∀ s : Fin r, kn.getD s 3 ≠ 3 → x s = (kn.getD s 3 : ℕ) * q := by
  intro r
  induction r with
  | zero => exact fun _ s => s.elim0
  | succ r ih =>
    intro kn x h s hs
    rw [List.ofFn_succ] at h
    match kn, h with
    | [], h => exact h.elim
    | k :: kn, h =>
      refine Fin.cases (fun hs => ?_) (fun s hs => ?_) s hs
      · simpa using h.1 (by simpa using hs)
      · simpa using ih h.2 s (by simpa using hs)

theorem sat_get {q : ℤ} {e : ℕ} {kn : List ℕ} {res : List (List ℕ)} {x : Fin 8 → ℤ} (h : Sat q (dec e) (List.ofFn x)) (he : dec e = (kn, res)) :
    (∀ s : Fin 8, kn.getD s 3 ≠ 3 → x s = (kn.getD s 3 : ℕ) * q) ∧ ∀ d ∈ res, d.length = 8 → valN x d = 2 * q := by
  rw [he] at h
  exact ⟨satK_get h.1, fun d hd hl => by rw [← valL_ofFn x hl]; exact (h.2 d hd).2⟩

theorem valN_eight (x : Fin 8 → ℤ) (a b c d e f g h : ℕ) :
    valN x [a, b, c, d, e, f, g, h] = a * x 0 + b * x 1 + c * x 2 + d * x 3 + e * x 4 + f * x 5 + g * x 6 + h * x 7 := by
  rw [valN]; simp [Fin.sum_univ_succ]; ring

theorem val_eight (x : Fin 8 → ℤ) (a b c d e f g h : ℤ) :
    val x [a, b, c, d, e, f, g, h] = a * x 0 + b * x 1 + c * x 2 + d * x 3 + e * x 4 + f * x 5 + g * x 6 + h * x 7 := by
  rw [val]; simp [Fin.sum_univ_succ]; ring

theorem eq_affine {x : Fin 8 → ℤ} {q z : ℤ} (X D : Fin 8 → ℤ) (h0 : x 0 = X 0 * q + D 0 * z) (h1 : x 1 = X 1 * q + D 1 * z) (h2 : x 2 = X 2 * q + D 2 * z) (h3 : x 3 = X 3 * q + D 3 * z)
    (h4 : x 4 = X 4 * q + D 4 * z) (h5 : x 5 = X 5 * q + D 5 * z) (h6 : x 6 = X 6 * q + D 6 * z) (h7 : x 7 = X 7 * q + D 7 * z) : x = fun s => X s * q + D s * z := by
  funext s
  fin_cases s <;> assumption

theorem eq_scaled {x : Fin 8 → ℤ} {i : ℕ} {q : ℤ} (hq : q = ((13 ^ i : ℕ) : ℤ)) (X : Fin 8 → ℤ) (h0 : x 0 = X 0 * q) (h1 : x 1 = X 1 * q) (h2 : x 2 = X 2 * q) (h3 : x 3 = X 3 * q)
    (h4 : x 4 = X 4 * q) (h5 : x 5 = X 5 * q) (h6 : x 6 = X 6 * q) (h7 : x 7 = X 7 * q) : x = fun s => X s * ((13 ^ i : ℕ) : ℤ) := by
  funext s
  rw [← hq]
  fin_cases s <;> assumption

theorem sum13_0 {i : ℕ} {x : Fin 8 → ℤ} (S : Sys 13 i 8 (signed posE8) 0 x) : 64 * x 0 + 80 * x 1 + 112 * x 2 + 160 * x 3 + 128 * x 4 + 96 * x 5 + 64 * x 6 + 32 * x 7 = 0 := by
  have h := S.sum 1 one_ne_zero
  rwa [sum_map_val, show (List.ofFn fun s : Fin 8 => (((signed posE8).filter fun l => l.getD (((0 : Fin 8) : ℕ)) 0 = 1).map (·.getD s 0)).sum) = [64, 80, 112, 160, 128, 96, 64, 32] from by decide +kernel, val_eight] at h

theorem sum13_1 {i : ℕ} {x : Fin 8 → ℤ} (S : Sys 13 i 8 (signed posE8) 1 x) : 35 * x 0 + 56 * x 1 + 70 * x 2 + 105 * x 3 + 84 * x 4 + 63 * x 5 + 42 * x 6 + 21 * x 7 = 0 := by
  have h := S.sum 1 one_ne_zero
  rwa [sum_map_val, show (List.ofFn fun s : Fin 8 => (((signed posE8).filter fun l => l.getD (((1 : Fin 8) : ℕ)) 0 = 1).map (·.getD s 0)).sum) = [35, 56, 70, 105, 84, 63, 42, 21] from by decide +kernel, val_eight] at h

theorem sum13_5 {i : ℕ} {x : Fin 8 → ℤ} (S : Sys 13 i 8 (signed posE8) 5 x) : 24 * x 0 + 36 * x 1 + 48 * x 2 + 72 * x 3 + 60 * x 4 + 48 * x 5 + 32 * x 6 + 16 * x 7 = 0 := by
  have h := S.sum 1 one_ne_zero
  rwa [sum_map_val, show (List.ofFn fun s : Fin 8 => (((signed posE8).filter fun l => l.getD (((5 : Fin 8) : ℕ)) 0 = 1).map (·.getD s 0)).sum) = [24, 36, 48, 72, 60, 48, 32, 16] from by decide +kernel, val_eight] at h

theorem sum13_6 {i : ℕ} {x : Fin 8 → ℤ} (S : Sys 13 i 8 (signed posE8) 6 x) : 36 * x 0 + 54 * x 1 + 72 * x 2 + 108 * x 3 + 90 * x 4 + 72 * x 5 + 54 * x 6 + 27 * x 7 = 0 := by
  have h := S.sum 1 one_ne_zero
  rwa [sum_map_val, show (List.ofFn fun s : Fin 8 => (((signed posE8).filter fun l => l.getD (((6 : Fin 8) : ℕ)) 0 = 1).map (·.getD s 0)).sum) = [36, 54, 72, 108, 90, 72, 54, 27] from by decide +kernel, val_eight] at h

theorem sum13_7 {i : ℕ} {x : Fin 8 → ℤ} (S : Sys 13 i 8 (signed posE8) 7 x) : 56 * x 0 + 84 * x 1 + 112 * x 2 + 168 * x 3 + 140 * x 4 + 112 * x 5 + 84 * x 6 + 56 * x 7 = 0 := by
  have h := S.sum 1 one_ne_zero
  rwa [sum_map_val, show (List.ofFn fun s : Fin 8 => (((signed posE8).filter fun l => l.getD (((7 : Fin 8) : ℕ)) 0 = 1).map (·.getD s 0)).sum) = [56, 84, 112, 168, 140, 112, 84, 56] from by decide +kernel, val_eight] at h

end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
