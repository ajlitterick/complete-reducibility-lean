import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-!
# Weights of `Sp_4` in characteristic `5`: combinatorics in the plane

A set `Λ` of points `(a, b)` in `ℤ²` is a `PlaneSet` if it is closed under sign changes and the swap of the coordinates, and under the strings which are
forced by binomial coefficients that are not divisible by `5`. The weights of a rational module for a group of type `B_2` in characteristic `5` have this
property, in the coordinates given by the coroots of the short roots `(±2, 0)`, `(0, ±2)`; the long roots are `(±2, ±2)`.

* `PlaneSet.not_single_orbit`: an odd weight `(a, b)` with `|a| ≠ |b|` is not the only weight up to signs and the swap.
* `PlaneSet.eq_pow_of_diag`: if all weights are of the form `(±a, ±a)`, with `a` odd, then every `a` is a power of `5`.
* `PlaneSet.top_eq_or_card`: if all weights are `(±a + 2 u d, ±a + 2 v d)` with `|u| + |v| ≤ 2` and `a ≠ d` powers of `5`, then the highest weight is
  `(a, a)` or there are at least `20` weights.
-/

namespace PlaneWeights

theorem choose_mul5 (n j : ℕ) : (5 * n).choose (5 * j) ≡ n.choose j [MOD 5] := by
  have := Fact.mk (by norm_num : Nat.Prime 5)
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 5 * n) (k := 5 * j) (p := 5)
  simpa using h

theorem choose_pow_mul (t n j : ℕ) : (5 ^ t * n).choose (5 ^ t * j) ≡ n.choose j [MOD 5] := by
  induction t with
  | zero => simp; rfl
  | succ t ih =>
    have h1 : 5 ^ (t + 1) * n = 5 * (5 ^ t * n) := by ring
    have h2 : 5 ^ (t + 1) * j = 5 * (5 ^ t * j) := by ring
    rw [h1, h2]; exact (choose_mul5 _ _).trans ih

/-- Lucas' theorem for `5 ^ e (5 ^ (t + 1) q + r)`. -/
theorem choose_digits (e t q r j l : ℕ) (hr : r < 5) (hl : l < 5) :
    (5 ^ e * (5 ^ (t + 1) * q + r)).choose (5 ^ e * (5 ^ (t + 1) * j + l)) ≡ q.choose j * r.choose l [MOD 5] := by
  have := Fact.mk (by norm_num : Nat.Prime 5)
  refine (choose_pow_mul _ _ _).trans ?_
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 5 ^ (t + 1) * q + r) (k := 5 ^ (t + 1) * j + l) (p := 5)
  have h1 : 5 ^ (t + 1) * q + r = 5 * (5 ^ t * q) + r := by ring
  have h2 : 5 ^ (t + 1) * j + l = 5 * (5 ^ t * j) + l := by ring
  rw [h1, h2] at h ⊢
  have e1 : (5 * (5 ^ t * q) + r) % 5 = r := by omega
  have e2 : (5 * (5 ^ t * j) + l) % 5 = l := by omega
  have e3 : (5 * (5 ^ t * q) + r) / 5 = 5 ^ t * q := by omega
  have e4 : (5 * (5 ^ t * j) + l) / 5 = 5 ^ t * j := by omega
  rw [e1, e2, e3, e4] at h
  refine h.trans ?_
  rw [mul_comm]
  exact (choose_pow_mul t q j).mul_right _

theorem eq_pow_of_choose {c : ℕ} (hc : 0 < c) (h : ∀ j, 0 < j → j < c → 5 ∣ c.choose j) : ∃ s, c = 5 ^ s := by
  obtain ⟨s, q, hq, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hc.ne' 5 (by norm_num)
  refine ⟨s, ?_⟩
  have hs : 0 < 5 ^ s := by positivity
  rcases Nat.lt_or_ge 1 q with h1 | h1
  · have h2 := h (5 ^ s) hs (by nlinarith)
    have h3 := choose_pow_mul s q 1
    rw [mul_one, Nat.choose_one_right] at h3
    exact absurd ((Nat.modEq_zero_iff_dvd).1 (h3.symm.trans ((Nat.modEq_zero_iff_dvd).2 h2))) hq
  · have : q = 1 := by
      rcases Nat.eq_zero_or_pos q with rfl | h2
      · simp at hq
      · omega
    rw [this, mul_one]

theorem pow_sub_two (t : ℕ) (ht : 1 ≤ t) (r c : ℕ) (hr : r < 5) (hc : c + r = 5) :
    5 ^ (t + 1) = 5 ^ (0 + 1) * (5 ^ t - 1) + r + c := by
  have : 0 < 5 ^ t := by positivity
  rw [pow_succ]; omega

theorem abs_sum_le {u v : ℤ} (h : |u| + |v| ≤ 2) : -2 ≤ u + v ∧ u + v ≤ 2 ∧ -2 ≤ u - v ∧ u - v ≤ 2 := by
  have h1 := neg_abs_le u; have h2 := neg_abs_le v; have h3 := le_abs_self u; have h4 := le_abs_self v
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem abs_eq_one_of_pow {s r : ℕ} {x : ℤ} (h : |5 ^ s * x| = 5 ^ r) (hx : ¬ (5 : ℤ) ∣ x) : |x| = 1 := by
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 5 ^ s), Int.abs_eq_natAbs] at h
  have h1 : 5 ^ s * x.natAbs = 5 ^ r := by exact_mod_cast h
  have h2 : x.natAbs ∣ 5 ^ r := ⟨5 ^ s, by rw [← h1, mul_comm]⟩
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow (by norm_num)).1 h2
  rcases Nat.eq_zero_or_pos m with rfl | h3
  · rw [Int.abs_eq_natAbs, hm]; rfl
  · refine absurd ?_ hx
    have h4 : 5 ∣ x.natAbs := hm ▸ dvd_pow_self 5 h3.ne'
    omega

/-- If `- 5 ^ s + 2 j` is a power of `5` up to sign for all `j` such that `C(n, j)` is not divisible by `5`, then `n = 0` or `n = 5 ^ s`. -/
theorem eq_pow_of_chain {s n : ℕ} (hn0 : 0 < n) (hn : ∀ j, ¬ 5 ∣ n.choose j → ∃ r : ℕ, |-(5 : ℤ) ^ s + 2 * j| = 5 ^ r) : n = 5 ^ s := by
  obtain ⟨e, q, hq, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0.ne' 5 (by norm_num)
  have h1 : ∀ j, ¬ 5 ∣ q.choose j → ∃ r : ℕ, |-(5 : ℤ) ^ s + 2 * (5 ^ e * j)| = 5 ^ r := fun j hj => by
    have := hn (5 ^ e * j) fun h => hj ((Nat.modEq_zero_iff_dvd).1 ((choose_pow_mul e q j).symm.trans ((Nat.modEq_zero_iff_dvd).2 h)))
    push_cast at this
    exact this
  obtain ⟨r, hr⟩ := h1 1 (by rwa [Nat.choose_one_right])
  obtain rfl : e = s := by
    rcases Nat.lt_trichotomy e s with h | h | h
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h
      have h5 : (1 : ℤ) ≤ 5 ^ t := one_le_pow₀ (by norm_num)
      have h2 : -(5 : ℤ) ^ (e + t + 1) + 2 * (5 ^ e * ((1 : ℕ) : ℤ)) = 5 ^ e * (2 - 5 * 5 ^ t) := by push_cast; ring
      rw [h2] at hr
      have h3 := abs_eq_one_of_pow hr (by omega)
      rw [abs_eq (by norm_num)] at h3
      omega
    · exact h
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h
      have h5 : (1 : ℤ) ≤ 5 ^ t := one_le_pow₀ (by norm_num)
      have h2 : -(5 : ℤ) ^ s + 2 * (5 ^ (s + t + 1) * ((1 : ℕ) : ℤ)) = 5 ^ s * (10 * 5 ^ t - 1) := by push_cast; ring
      rw [h2] at hr
      have h3 := abs_eq_one_of_pow hr (by omega)
      rw [abs_eq (by norm_num)] at h3
      omega
  have h2 : ∀ j, ¬ 5 ∣ q.choose j → ¬ (5 : ℤ) ∣ 2 * j - 1 → |2 * (j : ℤ) - 1| = 1 := fun j hj hj' => by
    obtain ⟨r, hr⟩ := h1 j hj
    have h3 : -(5 : ℤ) ^ e + 2 * (5 ^ e * (j : ℤ)) = 5 ^ e * (2 * j - 1) := by ring
    rw [h3] at hr
    exact abs_eq_one_of_pow hr hj'
  suffices q = 1 by rw [this, mul_one]
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  by_cases h3 : q % 5 = 1
  · by_contra hq1
    obtain ⟨f, q', hq', hqq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := q / 5) (by omega) 5 (by norm_num)
    have h4 : ¬ 5 ∣ q.choose (5 ^ (0 + 1) * 5 ^ f + 0) := fun h => by
      have h5 : q = 5 ^ 0 * (5 ^ (0 + 1) * (5 ^ f * q') + 1) := by rw [← hqq]; omega
      have h6 := choose_digits 0 0 (5 ^ f * q') 1 (5 ^ f) 0 (by norm_num) (by norm_num)
      rw [← h5, pow_zero, one_mul] at h6
      have h7 := choose_pow_mul f q' 1
      rw [mul_one, Nat.choose_one_right] at h7
      rw [Nat.choose_zero_right, mul_one] at h6
      exact hq' ((Nat.modEq_zero_iff_dvd).1 ((h6.trans h7).symm.trans ((Nat.modEq_zero_iff_dvd).2 h)))
    have h5 : (1 : ℤ) ≤ 5 ^ f := one_le_pow₀ (by norm_num)
    have h6 : ((5 ^ (0 + 1) * 5 ^ f + 0 : ℕ) : ℤ) = 5 * 5 ^ f := by push_cast; ring
    have h7 := h2 _ h4 (by rw [h6]; omega)
    rw [h6, abs_eq (by norm_num)] at h7
    omega
  · have h4 : ¬ 5 ∣ q.choose 2 := fun h => by
      have h5 := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := q) (k := 2) (p := 5)
      have h6 := (Nat.modEq_zero_iff_dvd).1 (h5.symm.trans ((Nat.modEq_zero_iff_dvd).2 h))
      rw [show 2 / 5 = 0 from rfl, show 2 % 5 = 2 from rfl, Nat.choose_zero_right, mul_one] at h6
      have h7 : q % 5 = 2 ∨ q % 5 = 3 ∨ q % 5 = 4 := by omega
      rcases h7 with h7 | h7 | h7 <;> rw [h7] at h6 <;> revert h6 <;> decide
    have := h2 2 h4 (by norm_num)
    norm_num at this

/-- There is no such `n > 0` for `5 ^ s + 2 j` in place of `- 5 ^ s + 2 j`. -/
theorem not_chain_pos {s n : ℕ} (hn0 : 0 < n) (hn : ∀ j, ¬ 5 ∣ n.choose j → ∃ r : ℕ, |(5 : ℤ) ^ s + 2 * j| = 5 ^ r) : False := by
  obtain ⟨e, q, hq, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0.ne' 5 (by norm_num)
  obtain ⟨r, hr⟩ := hn (5 ^ e * 1) fun h => hq (by
    have := (Nat.modEq_zero_iff_dvd).1 ((choose_pow_mul e q 1).symm.trans ((Nat.modEq_zero_iff_dvd).2 h))
    rwa [Nat.choose_one_right] at this)
  push_cast at hr
  rcases Nat.lt_trichotomy e s with h | rfl | h
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h
    have h5 : (1 : ℤ) ≤ 5 ^ t := one_le_pow₀ (by norm_num)
    have h2 : (5 : ℤ) ^ (e + t + 1) + 2 * (5 ^ e * 1) = 5 ^ e * (2 + 5 * 5 ^ t) := by ring
    rw [h2] at hr
    have h3 := abs_eq_one_of_pow hr (by omega)
    rw [abs_eq (by norm_num)] at h3
    omega
  · have h2 : (5 : ℤ) ^ e + 2 * (5 ^ e * 1) = 5 ^ e * 3 := by ring
    rw [h2] at hr
    have h3 := abs_eq_one_of_pow hr (by norm_num)
    norm_num at h3
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h
    have h5 : (1 : ℤ) ≤ 5 ^ t := one_le_pow₀ (by norm_num)
    have h2 : (5 : ℤ) ^ s + 2 * (5 ^ (s + t + 1) * 1) = 5 ^ s * (10 * 5 ^ t + 1) := by ring
    rw [h2] at hr
    have h3 := abs_eq_one_of_pow hr (by omega)
    rw [abs_eq (by norm_num)] at h3
    omega

/-- Closed under signs, swap and strings modulo `5`. -/
structure PlaneSet (Λ : ℤ → ℤ → Prop) : Prop where
  neg : ∀ {a b}, Λ a b → Λ (-a) b
  swap : ∀ {a b}, Λ a b → Λ b a
  short : ∀ {a : ℕ} {b : ℤ}, Λ a b → (∀ n : ℕ, 1 ≤ n → ¬ Λ (a + 2 * n) b) → ∀ j, ¬ 5 ∣ a.choose j → Λ (a - 2 * j) b
  long : ∀ {a b : ℤ} {t : ℕ}, Λ a b → a - b = 2 * t → (∀ n : ℕ, 1 ≤ n → ¬ Λ (a + 2 * n) (b - 2 * n)) → ∀ j, ¬ 5 ∣ t.choose j → Λ (a - 2 * j) (b + 2 * j)

namespace PlaneSet

variable {Λ : ℤ → ℤ → Prop} (h : PlaneSet Λ)
include h

theorem neg' {a b : ℤ} (hab : Λ a b) : Λ a (-b) := h.swap (h.neg (h.swap hab))

theorem abs {a b : ℤ} (hab : Λ a b) : Λ |a| |b| := by
  rcases abs_choice a with h1 | h1 <;> rcases abs_choice b with h2 | h2 <;> rw [h1, h2]
  · exact hab
  · exact h.neg' hab
  · exact h.neg hab
  · exact h.neg (h.neg' hab)

/-- If all weights are diagonal and odd, then their coordinates are powers of `5`. -/
theorem eq_pow_of_diag (hd : ∀ a b, Λ a b → |a| = |b|) {a b : ℤ} (hab : Λ a b) (ha : a ≠ 0) : ∃ s : ℕ, |a| = 5 ^ s := by
  have h1 := h.abs hab
  rw [← hd a b hab] at h1
  obtain ⟨c, hc⟩ : ∃ c : ℕ, |a| = c := ⟨a.natAbs, by simp⟩
  have hc0 : 0 < c := by have := abs_pos.2 ha; omega
  rw [hc] at h1 ⊢
  obtain ⟨s, hs⟩ := eq_pow_of_choose hc0 fun j hj hjc => by
    by_contra h2
    have h3 := hd _ _ (h.short h1 (fun n hn h4 => by
      have := hd _ _ h4; rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at this; omega) j h2)
    rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ c), abs_eq (by positivity)] at h3
    omega
  exact ⟨s, by rw [hs]; push_cast; rfl⟩

/-- An odd weight `(a, b)` with `|a| ≠ |b|` is not the only weight up to signs and the swap. -/
theorem not_single_orbit {a b : ℤ} (hab : Λ a b) (hne : |a| ≠ |b|) (ha : ¬ 2 ∣ a) (hb : ¬ 2 ∣ b)
    (hall : ∀ x y, Λ x y → (|x| = |a| ∧ |y| = |b|) ∨ (|x| = |b| ∧ |y| = |a|)) : False := by
  -- we may assume `a > b > 0`
  obtain ⟨a, b, hab, hlt, hb0, ha, hb, hall⟩ : ∃ a b : ℕ, Λ a b ∧ b < a ∧ 0 < b ∧ ¬ 2 ∣ a ∧ ¬ 2 ∣ b ∧
      ∀ x y, Λ x y → (|x| = a ∧ |y| = b) ∨ (|x| = b ∧ |y| = a) := by
    have h1 := h.abs hab
    have ha' : ¬ 2 ∣ a.natAbs := by omega
    have hb' : ¬ 2 ∣ b.natAbs := by omega
    have ea : |a| = (a.natAbs : ℤ) := Int.abs_eq_natAbs a
    have eb : |b| = (b.natAbs : ℤ) := Int.abs_eq_natAbs b
    rw [ea, eb] at h1 hall hne
    rcases Nat.lt_or_gt_of_ne (fun h2 => hne (by rw [h2]) : a.natAbs ≠ b.natAbs) with h2 | h2
    · exact ⟨_, _, h.swap h1, h2, by omega, hb', ha', fun x y hxy => (hall x y hxy).symm⟩
    · exact ⟨_, _, h1, h2, by omega, ha', hb', hall⟩
  have key : ∀ x y, Λ x y → (x = a ∨ x = -a ∨ x = b ∨ x = -b) ∧ (y = a ∨ y = -a ∨ y = b ∨ y = -b) ∧ x * x + y * y = a * a + b * b := fun x y hxy => by
    rcases hall x y hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_eq (by positivity)] at h1 h2 <;>
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> refine ⟨by simp, by simp, by ring⟩
  have hrow : ∀ x : ℤ, Λ x b → x = a ∨ x = -a := fun x hx => by
    have h1 := (key _ _ hx).2.2
    have h2 : (x - a) * (x + a) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 h2 with h3 | h3 <;> omega
  have hcol : ∀ x : ℤ, Λ x a → x = b ∨ x = -b := fun x hx => by
    have h1 := (key _ _ hx).2.2
    have h2 : (x - b) * (x + b) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 h2 with h3 | h3 <;> omega
  obtain ⟨i, hi⟩ := eq_pow_of_choose (by omega : 0 < a) fun j hj hja => by
    by_contra h2
    have := hrow _ (h.short hab (fun n hn h4 => by have := hrow _ h4; omega) j h2)
    omega
  obtain ⟨l, hl⟩ := eq_pow_of_choose hb0 fun j hj hja => by
    by_contra h2
    have := hcol _ (h.short (h.swap hab) (fun n hn h4 => by have := hcol _ h4; omega) j h2)
    omega
  obtain ⟨c, hc⟩ : ∃ c : ℕ, a = b + 2 * c := ⟨(a - b) / 2, by omega⟩
  obtain ⟨u, hu⟩ := eq_pow_of_choose (by omega : 0 < c) fun j hj hjc => by
    by_contra h2
    have h3 := h.long (t := c) hab (by rw [hc]; push_cast; ring) (fun n hn h4 => by have := (key _ _ h4).1; omega) j h2
    have := (key _ _ h3).1
    have := (key _ _ h3).2.1
    omega
  -- `5 ^ i = 5 ^ l + 2 * 5 ^ u` is impossible
  rw [hi, hl, hu] at hc
  have hil : l < i := by
    by_contra h2
    have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 5) (not_lt.1 h2)
    omega
  have hiu : u < i := by
    by_contra h2
    have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 5) (not_lt.1 h2)
    have : 0 < 5 ^ l := by positivity
    omega
  rcases Nat.lt_trichotomy l u with h2 | rfl | h2
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt h2
    obtain ⟨e', rfl⟩ := Nat.exists_eq_add_of_lt hil
    have : 0 < 5 ^ l := by positivity
    have h3 : 5 ^ l * (5 * 5 ^ e') = 5 ^ l * (1 + 2 * (5 * 5 ^ e)) := by ring_nf at hc ⊢; omega
    have := Nat.eq_of_mul_eq_mul_left this h3
    omega
  · obtain ⟨e', rfl⟩ := Nat.exists_eq_add_of_lt hil
    have : 0 < 5 ^ l := by positivity
    have h3 : 5 ^ l * (5 * 5 ^ e') = 5 ^ l * 3 := by ring_nf at hc ⊢; omega
    have := Nat.eq_of_mul_eq_mul_left this h3
    omega
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt h2
    obtain ⟨e', rfl⟩ := Nat.exists_eq_add_of_lt hiu
    have : 0 < 5 ^ u := by positivity
    have h3 : 5 ^ u * (5 * 5 ^ e') = 5 ^ u * (5 * 5 ^ e + 2) := by ring_nf at hc ⊢; omega
    have := Nat.eq_of_mul_eq_mul_left this h3
    omega

/-- Six binomial coefficients not divisible by `5` in one row give `20` weights. -/
theorem card_of_row {a : ℕ} {b : ℤ} (hb : b ≠ 0) (hab : Λ a b) (hmax : ∀ n : ℕ, 1 ≤ n → ¬ Λ (a + 2 * n) b) (J : Finset ℕ) (hJ : 6 ≤ J.card)
    (hJ' : ∀ j ∈ J, ¬ 5 ∣ a.choose j) : ∃ S : Finset (ℤ × ℤ), 20 ≤ S.card ∧ ∀ x ∈ S, Λ x.1 x.2 := by
  classical
  let R : Finset ℤ := J.image fun j : ℕ => (a : ℤ) - 2 * j
  have hR : 6 ≤ R.card := by
    have h1 : R.card = J.card := Finset.card_image_of_injective _ fun x y (hxy : (a : ℤ) - 2 * x = a - 2 * y) => by omega
    rwa [h1]
  have hRΛ : ∀ x ∈ R, Λ x b := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    exact h.short hab hmax j (hJ' j hj)
  let D : Finset ℤ := {b, -b}
  have hD : D.card = 2 := Finset.card_pair (by omega)
  refine ⟨R ×ˢ D ∪ D ×ˢ R, ?_, fun x hx => ?_⟩
  · have h1 := Finset.card_union_add_card_inter (R ×ˢ D) (D ×ˢ R)
    have h2 : (R ×ˢ D ∩ D ×ˢ R).card ≤ (D ×ˢ D).card := Finset.card_le_card fun x hx => by
      simp only [Finset.mem_inter, Finset.mem_product] at hx ⊢
      exact ⟨hx.2.1, hx.1.2⟩
    rw [Finset.card_product, hD] at h2
    rw [Finset.card_product, Finset.card_product, hD] at h1
    omega
  · simp only [Finset.mem_union, Finset.mem_product, D, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with ⟨h1, h2 | h2⟩ | ⟨h2 | h2, h1⟩ <;> rw [h2]
    · exact hRΛ _ h1
    · exact h.neg' (hRΛ _ h1)
    · exact h.swap (hRΛ _ h1)
    · exact h.swap (h.neg' (hRΛ _ h1))

theorem card_of_digits {a : ℕ} {b : ℤ} (hb : b ≠ 0) (hab : Λ a b) (hmax : ∀ n : ℕ, 1 ≤ n → ¬ Λ (a + 2 * n) b) {e t q r : ℕ} (ha : a = 5 ^ e * (5 ^ (t + 1) * q + r))
    (hr : r < 5) (J1 J2 : Finset ℕ) (h1 : ∀ j ∈ J1, ¬ 5 ∣ q.choose j) (h2 : ∀ l ∈ J2, l ≤ r) (h3 : 6 ≤ J1.card * J2.card) :
    ∃ S : Finset (ℤ × ℤ), 20 ≤ S.card ∧ ∀ x ∈ S, Λ x.1 x.2 := by
  classical
  refine h.card_of_row hb hab hmax ((J1 ×ˢ J2).image fun x => 5 ^ e * (5 ^ (t + 1) * x.1 + x.2)) ?_ fun j hj => ?_
  · rw [Finset.card_image_of_injOn, Finset.card_product]; · exact h3
    rintro ⟨x1, x2⟩ hx ⟨y1, y2⟩ hy hxy
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hx hy
    have hx2 := h2 _ hx.2
    have hy2 := h2 _ hy.2
    have h4 := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 5 ^ e) hxy
    simp only [pow_succ] at h4
    have h5 : 5 * (5 ^ t * x1) + x2 = 5 * (5 ^ t * y1) + y2 := by rw [← mul_assoc, ← mul_assoc, mul_comm 5]; exact h4
    have h6 : x2 = y2 := by omega
    have h7 : 5 ^ t * x1 = 5 ^ t * y1 := by omega
    rw [Nat.eq_of_mul_eq_mul_left (by positivity) h7, h6]
  · obtain ⟨⟨j, l⟩, hjl, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨hj, hl⟩ := Finset.mem_product.1 hjl
    have hl' := h2 l hl
    intro h4
    have h5 := (choose_digits e t q r j l hr (lt_of_le_of_lt hl' hr)).symm.trans ((Nat.modEq_zero_iff_dvd).2 (ha ▸ h4))
    rcases (Nat.Prime.dvd_mul (by norm_num)).1 ((Nat.modEq_zero_iff_dvd).1 h5) with h6 | h6
    · exact h1 j hj h6
    · have : ∀ r < 5, ∀ l ≤ r, ¬ 5 ∣ r.choose l := by decide
      exact this r hr l hl' h6

/-- Let `a = 5 ^ i` and `d = 5 ^ s` be different, and let all weights be `(± a + 2 u d, ± a + 2 v d)` with `|u| + |v| ≤ 2`. Then the highest weight is
`(a, a)` or there are at least `20` weights. -/
theorem top_eq_or_card {i s : ℕ} (his : i ≠ s) (hbd : ∀ x y, Λ x y → ∃ ε ε' u v : ℤ, (ε = 1 ∨ ε = -1) ∧ (ε' = 1 ∨ ε' = -1) ∧ |u| + |v| ≤ 2 ∧
    x = ε * 5 ^ i + 2 * u * 5 ^ s ∧ y = ε' * 5 ^ i + 2 * v * 5 ^ s) {a b : ℤ} (hab : Λ a b) (ha : ∀ x y, Λ x y → x ≤ a) (hb : ∀ y, Λ a y → y ≤ b) :
    (a = 5 ^ i ∧ b = 5 ^ i) ∨ ∃ S : Finset (ℤ × ℤ), 20 ≤ S.card ∧ ∀ x ∈ S, Λ x.1 x.2 := by
  have hodd : ∀ x y, Λ x y → ¬ (2 : ℤ) ∣ x := fun x y hxy h2 => by
    obtain ⟨ε, ε', u, v, h1, -, -, h3, -⟩ := hbd x y hxy
    have h4 : (5 : ℤ) ^ i % 2 = 1 := Int.odd_iff.1 (Odd.pow (by decide))
    have h5 : (2 : ℤ) ∣ 2 * u * 5 ^ s := ⟨u * 5 ^ s, by ring⟩
    generalize (2 : ℤ) * u * 5 ^ s = w at *
    generalize (5 : ℤ) ^ i = z at *
    rcases h1 with rfl | rfl <;> omega
  have ha0 : 0 < a := by have := ha _ _ (h.neg hab); have := hodd _ _ hab; omega
  have hb0 : 0 < b := by have := hb _ (h.neg' hab); have := hodd _ _ (h.swap hab); omega
  have hba : b ≤ a := ha _ _ (h.swap hab)
  have hmaxa : ∀ (m : ℕ), (m : ℤ) = a → ∀ n : ℕ, 1 ≤ n → ¬ Λ (m + 2 * n) b := fun m hm n hn h1 => by have := ha _ _ h1; omega
  have hmaxb : ∀ (m : ℕ), (m : ℤ) = b → ∀ n : ℕ, 1 ≤ n → ¬ Λ (m + 2 * n) a := fun m hm n hn h1 => by have := hb _ (h.swap h1); omega
  -- a row of the first or second coordinate
  have hrow : ∀ {m : ℕ}, (m : ℤ) = a ∨ (m : ℤ) = b → ∀ {e t q r : ℕ}, m = 5 ^ e * (5 ^ (t + 1) * q + r) → r < 5 → ∀ J1 J2 : Finset ℕ, (∀ j ∈ J1, ¬ 5 ∣ q.choose j) →
      (∀ l ∈ J2, l ≤ r) → 6 ≤ J1.card * J2.card → ∃ S : Finset (ℤ × ℤ), 20 ≤ S.card ∧ ∀ x ∈ S, Λ x.1 x.2 := by
    intro m hm e t q r h1 h2 J1 J2 h3 h4 h5
    rcases hm with hm | hm
    · exact h.card_of_digits hb0.ne' (hm ▸ hab) (hmaxa m hm) h1 h2 J1 J2 h3 h4 h5
    · exact h.card_of_digits ha0.ne' (hm ▸ h.swap hab) (hmaxb m hm) h1 h2 J1 J2 h3 h4 h5
  have hr : ∀ r l : ℕ, l ∈ Finset.range (r + 1) → l ≤ r := fun r l hl => by have := Finset.mem_range.1 hl; omega
  obtain ⟨ε, ε', u, v, hε, hε', huv, hau, hbv⟩ := hbd a b hab
  have hu2 : |u| ≤ 2 := by have := abs_nonneg v; omega
  have hv2 : |v| ≤ 2 := by have := abs_nonneg u; omega
  rw [abs_le] at hu2 hv2
  rcases Nat.lt_or_gt_of_ne his with h1 | h1
  · -- `i < s`
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h1
    have e1 : (5 : ℤ) ^ (i + t + 1) = 5 ^ i * (5 * 5 ^ t) := by ring
    have hc : (0 : ℤ) < 5 ^ i := by positivity
    have hq : (0 : ℤ) < 5 ^ t := by positivity
    have hau' : a = 5 ^ i * (ε + 10 * (u * 5 ^ t)) := by rw [hau, e1]; ring
    have hbv' : b = 5 ^ i * (ε' + 10 * (v * 5 ^ t)) := by rw [hbv, e1]; ring
    have hau0 : 0 < ε + 10 * (u * 5 ^ t) := by rw [hau'] at ha0; exact (mul_pos_iff_of_pos_left hc).1 ha0
    have hbv0 : 0 < ε' + 10 * (v * 5 ^ t) := by rw [hbv'] at hb0; exact (mul_pos_iff_of_pos_left hc).1 hb0
    have hle : ε' + 10 * (v * 5 ^ t) ≤ ε + 10 * (u * 5 ^ t) := by rw [hau', hbv'] at hba; exact le_of_mul_le_mul_left hba hc
    have hu0 : 0 ≤ u := by
      by_contra hneg
      have : u * 5 ^ t ≤ -1 := by nlinarith
      omega
    have hv0 : 0 ≤ v := by
      by_contra hneg
      have : v * 5 ^ t ≤ -1 := by nlinarith
      omega
    by_cases hu : u = 0
    · left
      subst hu
      have : v * 5 ^ t ≤ 0 := by omega
      have hv : v = 0 := by nlinarith
      subst hv
      rw [hau', hbv']
      constructor
      · rcases hε with rfl | rfl <;> simp at hau0 ⊢
      · rcases hε' with rfl | rfl <;> simp at hbv0 ⊢
    · right
      obtain ⟨w, rfl⟩ := Int.eq_ofNat_of_zero_le hu0
      have hw : w = 1 ∨ w = 2 := by omega
      rcases hε with rfl | rfl
      · -- digits `2 u, 0, …, 0, 1`
        refine hrow (m := 5 ^ i * (5 ^ (t + 1) * (2 * w) + 1)) (.inl ?_) rfl (by norm_num) (Finset.range (2 * w + 1)) (Finset.range 2) ?_ (hr 1) ?_
        · rw [hau']; push_cast; ring
        · rcases hw with rfl | rfl <;> decide
        · rcases hw with rfl | rfl <;> simp
      · have h5 : 0 < 5 ^ t := by positivity
        refine hrow (m := 5 ^ i * (5 ^ (0 + 1) * (2 * w * 5 ^ t - 1) + 4)) (.inl ?_) rfl (by norm_num) {0, 2 * w * 5 ^ t - 1} (Finset.range 5) ?_ (hr 4) ?_
        · have h6 : 5 ^ (0 + 1) * (2 * w * 5 ^ t - 1) + 4 + 1 = 10 * (w * 5 ^ t) := by
            have : 1 ≤ 2 * w * 5 ^ t := Nat.succ_le_of_lt (by rcases hw with rfl | rfl <;> positivity)
            have e2 : 2 * w * 5 ^ t = 2 * (w * 5 ^ t) := by ring
            rw [e2] at this ⊢
            omega
          have h7 : ((5 ^ (0 + 1) * (2 * w * 5 ^ t - 1) + 4 : ℕ) : ℤ) = -1 + 10 * (w * 5 ^ t) := by
            have : ((5 ^ (0 + 1) * (2 * w * 5 ^ t - 1) + 4 + 1 : ℕ) : ℤ) = ((10 * (w * 5 ^ t) : ℕ) : ℤ) := by rw [h6]
            push_cast at this ⊢
            linarith
          rw [hau', Nat.cast_mul, h7]; push_cast; ring
        · intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;> simp
        · rw [Finset.card_pair, Finset.card_range]; · norm_num
          have : 2 ≤ 2 * w * 5 ^ t := by rcases hw with rfl | rfl <;> omega
          omega
  · -- `s < i`
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h1
    have hc : (0 : ℤ) < 5 ^ s := by positivity
    have e1 : (5 : ℤ) ^ (s + t + 1) = 5 ^ s * (5 * 5 ^ t) := by ring
    have hbd' : ∀ x y, Λ x y → ∃ ε ε' u v : ℤ, (ε = 1 ∨ ε = -1) ∧ (ε' = 1 ∨ ε' = -1) ∧ |u| + |v| ≤ 2 ∧
        x = 5 ^ s * (5 * ε * 5 ^ t + 2 * u) ∧ y = 5 ^ s * (5 * ε' * 5 ^ t + 2 * v) := fun x y hxy => by
      obtain ⟨ε, ε', u, v, h1, h2, h3, h4, h5⟩ := hbd x y hxy
      exact ⟨ε, ε', u, v, h1, h2, h3, by rw [h4, e1]; ring, by rw [h5, e1]; ring⟩
    have hau' : a = 5 ^ s * (5 * ε * 5 ^ t + 2 * u) := by rw [hau, e1]; ring
    have hbv' : b = 5 ^ s * (5 * ε' * 5 ^ t + 2 * v) := by rw [hbv, e1]; ring
    have hau0 : 0 < 5 * ε * 5 ^ t + 2 * u := by rw [hau'] at ha0; exact (mul_pos_iff_of_pos_left hc).1 ha0
    have hbv0 : 0 < 5 * ε' * 5 ^ t + 2 * v := by rw [hbv'] at hb0; exact (mul_pos_iff_of_pos_left hc).1 hb0
    have hle : 5 * ε' * 5 ^ t + 2 * v ≤ 5 * ε * 5 ^ t + 2 * u := by rw [hau', hbv'] at hba; exact le_of_mul_le_mul_left hba hc
    have h5t : (1 : ℤ) ≤ 5 ^ t := one_le_pow₀ (by norm_num)
    obtain rfl : ε = 1 := by
      rcases hε with rfl | rfl
      · rfl
      · omega
    obtain rfl : ε' = 1 := by
      rcases hε' with rfl | rfl
      · rfl
      · omega
    have hvu : v ≤ u := by omega
    -- a coordinate `5 ^ (t + 1) + 2 w` with `w > 0`
    have hpos : ∀ {x w : ℤ}, (x = a ∨ x = b) → x = 5 ^ s * (5 * 1 * 5 ^ t + 2 * w) → w = 1 ∨ w = 2 → ∃ S : Finset (ℤ × ℤ), 20 ≤ S.card ∧ ∀ x ∈ S, Λ x.1 x.2 := by
      intro x w hx hxw hw
      rcases hw with rfl | rfl
      · refine hrow (m := 5 ^ s * (5 ^ (t + 1) * 1 + 2)) ?_ rfl (by norm_num) (Finset.range 2) (Finset.range 3) (by decide) (hr 2) (by simp)
        have : ((5 ^ s * (5 ^ (t + 1) * 1 + 2) : ℕ) : ℤ) = x := by rw [hxw]; push_cast; ring
        rwa [this]
      · refine hrow (m := 5 ^ s * (5 ^ (t + 1) * 1 + 4)) ?_ rfl (by norm_num) (Finset.range 2) (Finset.range 5) (by decide) (hr 4) (by simp)
        have : ((5 ^ s * (5 ^ (t + 1) * 1 + 4) : ℕ) : ℤ) = x := by rw [hxw]; push_cast; ring
        rwa [this]
    -- a coordinate `5 ^ (t + 1) + 2 w` with `w < 0` and `t ≥ 1`
    have hneg : 1 ≤ t → ∀ {x w : ℤ}, (x = a ∨ x = b) → x = 5 ^ s * (5 * 1 * 5 ^ t + 2 * w) → w = -1 ∨ w = -2 →
        ∃ S : Finset (ℤ × ℤ), 20 ≤ S.card ∧ ∀ x ∈ S, Λ x.1 x.2 := by
      intro ht x w hx hxw hw
      obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' ht
      have h6 : 0 < 5 ^ t' := by positivity
      have h7 : 5 ^ (t' + 1) - 1 = 5 * (5 ^ t' - 1) + 4 := by rw [pow_succ]; omega
      have hq1 : ¬ 5 ∣ 5 ^ (t' + 1) - 1 := by omega
      have hJ : ∀ j ∈ ({0, 1, 5 ^ (t' + 1) - 1} : Finset ℕ), ¬ 5 ∣ (5 ^ (t' + 1) - 1).choose j := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl
        · simp
        · rwa [Nat.choose_one_right]
        · simp
      have hcard : ({0, 1, 5 ^ (t' + 1) - 1} : Finset ℕ).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair]
        · omega
        · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      have key : ∀ r c : ℕ, r < 5 → c + r = 5 → ((5 ^ s * (5 ^ (0 + 1) * (5 ^ (t' + 1) - 1) + r) : ℕ) : ℤ) = 5 ^ s * (5 * 1 * 5 ^ (t' + 1) - c) := fun r c h8 h9 => by
        have h10 := pow_sub_two (t' + 1) ht r c h8 h9
        have h11 : ((5 ^ (t' + 1 + 1) : ℕ) : ℤ) = ((5 ^ (0 + 1) * (5 ^ (t' + 1) - 1) + r : ℕ) : ℤ) + c := by exact_mod_cast h10
        have h12 : ((5 ^ (0 + 1) * (5 ^ (t' + 1) - 1) + r : ℕ) : ℤ) = 5 * 1 * 5 ^ (t' + 1) - c := by
          rw [eq_sub_iff_add_eq, ← h11]; push_cast; ring
        rw [Nat.cast_mul, h12]; push_cast; ring
      rcases hw with rfl | rfl
      · refine hrow (m := 5 ^ s * (5 ^ (0 + 1) * (5 ^ (t' + 1) - 1) + 3)) ?_ rfl (by norm_num) _ (Finset.range 4) hJ (hr 3) (by rw [hcard]; simp)
        have : ((5 ^ s * (5 ^ (0 + 1) * (5 ^ (t' + 1) - 1) + 3) : ℕ) : ℤ) = x := by rw [key 3 2 (by norm_num) (by norm_num), hxw]; push_cast; ring
        rwa [this]
      · refine hrow (m := 5 ^ s * (5 ^ (0 + 1) * (5 ^ (t' + 1) - 1) + 1)) ?_ rfl (by norm_num) _ (Finset.range 2) hJ (hr 1) (by rw [hcard]; simp)
        have : ((5 ^ s * (5 ^ (0 + 1) * (5 ^ (t' + 1) - 1) + 1) : ℕ) : ℤ) = x := by rw [key 1 4 (by norm_num) (by norm_num), hxw]; push_cast; ring
        rwa [this]
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · -- the weights are `5 ^ s (x, y)` with `x, y ∈ {±1, ±3, ±5, …}`
      by_cases hu : 0 < u
      · exact .inr (hpos (.inl rfl) hau' (by omega))
      have hno : ∀ x y : ℤ, Λ (5 ^ s * x) (5 ^ s * y) → |x| ≤ 3 → |y| ≤ 1 → False := fun x y hxy hx hy => by
        obtain ⟨ε, ε', u, v, h1, h2, h3, h4, h5⟩ := hbd' _ _ hxy
        have h6 := mul_left_cancel₀ hc.ne' h4
        have h7 := mul_left_cancel₀ hc.ne' h5
        rw [abs_le] at hx hy
        rw [pow_zero, mul_one] at h6 h7
        obtain ⟨h8, h9, h10, h11⟩ := abs_sum_le h3
        clear hau hbv hau' hbv' h4 h5
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> omega
      have hv2' : -2 ≤ u + v := (abs_sum_le huv).1
      have hd : ∀ m : ℕ, 1 ≤ m → m < 5 → ¬ 5 ∣ (5 ^ s * m).choose (5 ^ s * 1) := fun m h2 h3 h4 => by
        have h5 := (choose_pow_mul s m 1).symm.trans ((Nat.modEq_zero_iff_dvd).2 h4)
        rw [Nat.choose_one_right] at h5
        have := (Nat.modEq_zero_iff_dvd).1 h5
        omega
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (u = 0 ∧ v = 0) ∨ (u = 0 ∧ v = -1) ∨ (u = 0 ∧ v = -2) ∨ (u = -1 ∧ v = -1) := by omega
      · left; rw [hau', hbv', e1]; constructor <;> ring
      · -- `(5, 3)`
        exfalso
        have h2 := h.long (t := 5 ^ s * 4) (h.neg' hab) (by rw [hau', hbv']; push_cast; ring) (fun n hn h3 => by have := ha _ _ h3; omega) (5 ^ s * 1)
          (hd 4 (by norm_num) (by norm_num))
        have e2 : a - 2 * ((5 ^ s * 1 : ℕ) : ℤ) = 5 ^ s * 3 := by rw [hau']; push_cast; ring
        have e3 : -b + 2 * ((5 ^ s * 1 : ℕ) : ℤ) = 5 ^ s * (-1) := by rw [hbv']; push_cast; ring
        rw [e2, e3] at h2
        exact hno _ _ h2 (by norm_num) (by norm_num)
      · -- `(5, 1)`
        exfalso
        have h2 := h.long (t := 5 ^ s * 3) (h.neg' hab) (by rw [hau', hbv']; push_cast; ring) (fun n hn h3 => by have := ha _ _ h3; omega) (5 ^ s * 1)
          (hd 3 (by norm_num) (by norm_num))
        have e2 : a - 2 * ((5 ^ s * 1 : ℕ) : ℤ) = 5 ^ s * 3 := by rw [hau']; push_cast; ring
        have e3 : -b + 2 * ((5 ^ s * 1 : ℕ) : ℤ) = 5 ^ s * 1 := by rw [hbv']; push_cast; ring
        rw [e2, e3] at h2
        exact hno _ _ h2 (by norm_num) (by norm_num)
      · -- `(3, 3)`
        exfalso
        have e4 : ((5 ^ s * 3 : ℕ) : ℤ) = a := by rw [hau']; push_cast; ring
        have h2 := h.short (a := 5 ^ s * 3) (e4 ▸ hab) (hmaxa _ e4) (5 ^ s * 1) (hd 3 (by norm_num) (by norm_num))
        have e2 : ((5 ^ s * 3 : ℕ) : ℤ) - 2 * ((5 ^ s * 1 : ℕ) : ℤ) = 5 ^ s * 1 := by push_cast; ring
        have e3 : b = 5 ^ s * 3 := by rw [hbv']; ring
        rw [e2, e3] at h2
        exact hno _ _ (h.swap h2) (by norm_num) (by norm_num)
    · by_cases hu : u = 0
      · subst hu
        by_cases hv : v = 0
        · subst hv; left; rw [hau', hbv', e1]; constructor <;> ring
        · exact .inr (hneg ht (.inr rfl) hbv' (by omega))
      · rcases lt_or_gt_of_ne hu with h2 | h2
        · exact .inr (hneg ht (.inl rfl) hau' (by omega))
        · exact .inr (hpos (.inl rfl) hau' (by omega))

end PlaneSet

end PlaneWeights
