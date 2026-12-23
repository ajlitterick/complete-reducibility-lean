/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Digits of the weights of a primitive vector for `SL₂`

Let `v` be a highest weight vector of weight `m` for `SL₂` in characteristic `p`, and let `Y_j v` be the first vector in the string of `v` which is not zero and does not
lead back to `v`, so `p ∣ C(m, j)`. Then `Y_j v` is again a highest weight vector, of weight `m - 2 j`, and `C(m, b) ≠ 0` whenever `b < j` and `C(j, b) ≠ 0`.
We show that `j = p ^ i (d + 1)`, where `d < p - 1` is the digit of `m` at `p ^ i`, and count the nonzero vectors in the two strings.

* `Digits.choose_pow_mul_add`: `C(p ^ i M + r, p ^ i a) ≡ C(M, a)` modulo `p`, for `r < p ^ i`.
* `Digits.exists_counts`: there are `A`, `B` with `C(m - 2 j, a) ≠ 0` for `a ∈ A` and `C(m, b) ≠ 0` for `b ∈ B`, such that `|A| + |B| ≥ p + 1` and `2 |A| + |B| ≥ 2 p`.
-/

namespace Digits

theorem choose_pow_mul_add {p : ℕ} (hp : p.Prime) (i : ℕ) : ∀ (M r a : ℕ), r < p ^ i → (p ^ i * M + r).choose (p ^ i * a) ≡ M.choose a [MOD p] := by
  have := Fact.mk hp
  induction i with
  | zero => intro M r a hr; obtain rfl : r = 0 := by simpa using hr
            simp only [pow_zero, one_mul, add_zero]; rfl
  | succ i ih =>
    intro M r a hr
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := p ^ (i + 1) * M + r) (k := p ^ (i + 1) * a) (p := p)
    have h1 : p ^ (i + 1) * a = p * (p ^ i * a) := by rw [pow_succ]; ring
    have h2 : (p ^ (i + 1) * M + r) / p = p ^ i * M + r / p := by
      rw [show p ^ (i + 1) * M + r = r + p * (p ^ i * M) by rw [pow_succ]; ring, Nat.add_mul_div_left _ _ hp.pos, add_comm]
    rw [h2, h1, Nat.mul_mod_right, Nat.choose_zero_right, one_mul, Nat.mul_div_cancel_left _ hp.pos] at h
    rw [h1]
    exact h.trans (ih M (r / p) a (Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact hr)))

theorem choose_digit {p : ℕ} (hp : p.Prime) (M₁ M₀ b₁ b₀ : ℕ) (h1 : M₀ < p) (h2 : b₀ < p) :
    (p * M₁ + M₀).choose (p * b₁ + b₀) ≡ M₀.choose b₀ * M₁.choose b₁ [MOD p] := by
  have := Fact.mk hp
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := p * M₁ + M₀) (k := p * b₁ + b₀) (p := p)
  rwa [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mul_add_div hp.pos, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt h1,
    Nat.div_eq_of_lt h2, add_zero, add_zero] at h

theorem not_dvd_choose_of_lt {p : ℕ} (hp : p.Prime) {n b : ℕ} (hn : n < p) (hb : b ≤ n) : ¬ p ∣ n.choose b := fun h =>
  absurd ((hp.dvd_factorial).1 (h.trans ⟨b.factorial * (n - b).factorial, by rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hb]⟩)) (by omega)

/-- **The digits of a primitive weight.** -/
theorem exists_counts {p : ℕ} (hp : p.Prime) {m j : ℕ} (hj : p ∣ m.choose j) (h2 : 2 * j ≤ m)
    (hmin : ∀ b, 1 ≤ b → b < j → ¬ p ∣ j.choose b → ¬ p ∣ m.choose b) :
    ∃ A B : Finset ℕ, (∀ a ∈ A, ¬ p ∣ (m - 2 * j).choose a) ∧ (∀ b ∈ B, ¬ p ∣ m.choose b) ∧ p + 1 ≤ A.card + B.card ∧ 2 * p ≤ 2 * A.card + B.card := by
  have hp2 := hp.two_le
  have hj0 : j ≠ 0 := by rintro rfl; rw [Nat.choose_zero_right] at hj; exact hp.one_lt.ne' (Nat.dvd_one.1 hj)
  obtain ⟨i, j', hj', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hj0 p hp.ne_one
  set q := p ^ i with hq
  have hq0 : 0 < q := pow_pos hp.pos i
  -- the digits of `m` and `j'`
  obtain ⟨M, r, hr, rfl⟩ : ∃ M r, r < q ∧ m = q * M + r := ⟨m / q, m % q, Nat.mod_lt _ hq0, (Nat.div_add_mod m q).symm⟩
  obtain ⟨M₁, M₀, hM₀, rfl⟩ : ∃ M₁ M₀, M₀ < p ∧ M = p * M₁ + M₀ := ⟨M / p, M % p, Nat.mod_lt _ hp.pos, (Nat.div_add_mod M p).symm⟩
  obtain ⟨s, t, ht, rfl⟩ : ∃ s t, t < p ∧ j' = p * s + t := ⟨j' / p, j' % p, Nat.mod_lt _ hp.pos, (Nat.div_add_mod j' p).symm⟩
  have ht0 : t ≠ 0 := by rintro rfl; exact hj' ⟨s, by ring⟩
  have cM : ∀ b₁ b₀, b₀ < p → (p ∣ (q * (p * M₁ + M₀) + r).choose (q * (p * b₁ + b₀)) ↔ p ∣ M₀.choose b₀ * M₁.choose b₁) := fun b₁ b₀ hb =>
    ((choose_pow_mul_add hp i _ r _ hr).trans (choose_digit hp _ _ _ _ hM₀ hb)).dvd_iff dvd_rfl
  have cj : ∀ b₁ b₀, b₀ < p → (p ∣ (q * (p * s + t)).choose (q * (p * b₁ + b₀)) ↔ p ∣ t.choose b₀ * s.choose b₁) := fun b₁ b₀ hb =>
    ((choose_pow_mul_add hp i (p * s + t) 0 _ hq0).trans (choose_digit hp _ _ _ _ ht hb)).dvd_iff dvd_rfl
  have h1p : ¬ p ∣ 1 := fun h => hp.one_lt.ne' (Nat.dvd_one.1 h)
  -- `j'` has one digit
  have hs : s = 0 := by
    by_contra hs
    have hps : 1 ≤ p * s := Nat.mul_pos hp.pos (Nat.pos_of_ne_zero hs)
    have a1 := hmin (q * (p * 0 + t)) (Nat.mul_pos hq0 (by omega)) (Nat.mul_lt_mul_of_pos_left (by omega) hq0) (by rw [cj 0 t ht]; simpa using h1p)
    have a2 := hmin (q * (p * s + 0)) (Nat.mul_pos hq0 (by omega)) (Nat.mul_lt_mul_of_pos_left (by omega) hq0) (by rw [cj s 0 hp.pos]; simpa using h1p)
    rw [cM _ _ ht, Nat.choose_zero_right, mul_one] at a1
    rw [cM _ _ hp.pos, Nat.choose_zero_right, one_mul] at a2
    rw [cM _ _ ht] at hj
    exact ((hp.dvd_mul).1 hj).elim a1 a2
  subst hs
  rw [cM _ _ ht, Nat.choose_zero_right, mul_one] at hj
  have hlt : M₀ < t := by
    by_contra h
    exact not_dvd_choose_of_lt hp hM₀ (not_lt.1 h) hj
  obtain rfl : t = M₀ + 1 := by
    by_contra h
    have a1 := hmin (q * (p * 0 + (t - 1))) (Nat.mul_pos hq0 (by omega)) (Nat.mul_lt_mul_of_pos_left (by omega) hq0)
      (by rw [cj 0 _ (by omega), Nat.choose_zero_right, mul_one]; exact not_dvd_choose_of_lt hp ht (by omega))
    rw [cM _ _ (by omega), Nat.choose_eq_zero_of_lt (by omega : M₀ < t - 1), zero_mul] at a1
    exact a1 (dvd_zero p)
  simp only [mul_zero, zero_add] at h2 ⊢
  have hM₁ : M₁ ≠ 0 := by
    rintro rfl
    have : q * (M₀ + 2) ≤ q * (2 * (M₀ + 1)) := Nat.mul_le_mul_left _ (by omega)
    have h3 : 2 * (q * (M₀ + 1)) = q * (2 * (M₀ + 1)) := by ring
    have h4 : q * (p * 0 + M₀) + r < q * (M₀ + 2) := by
      have : q * (M₀ + 2) = q * M₀ + 2 * q := by ring
      rw [mul_zero, zero_add]; omega
    omega
  obtain ⟨M₂, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM₁
  have hw : q * (p * M₂.succ + M₀) + r - 2 * (q * (M₀ + 1)) = q * (p * M₂ + (p - 2 - M₀)) + r := by
    have h3 : p * M₂.succ + M₀ = 2 * (M₀ + 1) + (p * M₂ + (p - 2 - M₀)) := by rw [Nat.mul_succ]; omega
    rw [h3, Nat.mul_add, show 2 * (q * (M₀ + 1)) = q * (2 * (M₀ + 1)) by ring]; omega
  have hinj : Function.Injective fun a => q * a := fun a b h => Nat.eq_of_mul_eq_mul_left hq0 h
  refine ⟨(Finset.range (p - 1 - M₀)).image fun a => q * a, ((Finset.range (M₀ + 1)).image fun a => q * a) ∪
    ((Finset.range (M₀ + 1)).image fun a => q * (p * M₂.succ + a)), fun a' ha' => ?_, fun b hb => ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ha'
    rw [Finset.mem_range] at ha
    rw [hw, ((choose_pow_mul_add hp i _ r _ hr).trans (by simpa using choose_digit hp M₂ (p - 2 - M₀) 0 a (by omega) (by omega))).dvd_iff dvd_rfl]
    exact not_dvd_choose_of_lt hp (by omega) (by omega)
  · rcases Finset.mem_union.1 hb with hb | hb <;> obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb <;> rw [Finset.mem_range] at ha
    · have := cM 0 a (by omega)
      rw [mul_zero, zero_add, Nat.choose_zero_right, mul_one] at this
      rw [this]; exact not_dvd_choose_of_lt hp hM₀ (by omega)
    · rw [cM _ a (by omega), Nat.choose_self, mul_one]; exact not_dvd_choose_of_lt hp hM₀ (by omega)
  · have hd : Disjoint ((Finset.range (M₀ + 1)).image fun a => q * a) ((Finset.range (M₀ + 1)).image fun a => q * (p * M₂.succ + a)) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨a', ha', h⟩ := Finset.mem_image.1 hx'
      rw [Finset.mem_range] at ha ha'
      have h3 : p * M₂.succ + a' = a := Nat.eq_of_mul_eq_mul_left hq0 h
      have : p ≤ p * M₂.succ := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      omega
    rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hinj,
      Finset.card_image_of_injective _ (f := fun a => q * (p * M₂.succ + a)) (fun a b h => by have := Nat.eq_of_mul_eq_mul_left hq0 h; omega), Finset.card_range,
      Finset.card_range]
    omega

end Digits
