/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Linked weights and the lowest alcove

For a reductive group in characteristic `p` write `μ ⊢ lam` if `L(μ)` is a composition factor of a highest weight module of weight `lam`. If `lam` is in the closure of the
lowest alcove then `μ ⊢ lam` holds only for `μ = lam`. We prove versions of this for the classical types and for type `G₂`, as statements about integer vectors and an abstract
relation, which satisfies three properties of `⊢`:

* the Casimir operator takes the same value on `μ` and `lam` modulo `p`;
* translation: if `μ ⊢ lam` and `V` is a module with one-dimensional highest weight space of weight `w` then `μ + w ⊢ lam + ν` for a weight `ν` of `V`, here
  used for one small module `V`;
* restriction to the Levi subgroup which belongs to the last `n - 1` coordinates, if `μ` and `lam` agree in the first coordinate (not used in rank two).

All vectors are shifted by `ρ`, which is compatible with the three properties. For the types `A`, `B`, `C`, `D` the relation is a family `R n` of relations on integer vectors of
length `n`, one for each Levi subgroup in the chain; for `n` larger than the rank take the empty relation.

* `LinkageA`: the properties for type `A`; `R n m l` for `m = μ + ρ`, `l = lam + ρ`, `ρ = (n - 1, …, 1, 0)`.
* `LinkageA.lt_of_ne`: if `R (n + 1) m l` and `m ≠ l` then `p < l 0 - l n`.
* `LinkageBCD`: the properties for types `B`, `C`, `D`; here `m = 2 (μ + ρ)`, `l = 2 (lam + ρ)`, so that all entries are integers.
* `LinkageBCD.lt_of_ne`: if `R (n + 1) m l` and `m ≠ l` then `p < l 0`, that is `p < 2 (lam 0 + ρ 0)`.
* `LinkageC2`, `LinkageC2.lt_of_ne`: type `C₂`: if `μ ≠ lam` then `p < l₁ + l₂`, `l = lam + ρ`.
* `LinkageG2`, `LinkageG2.exists_perm`: type `G₂`: the values of `μ + ρ` on the three short coroots `a₀, a₁, a₂` with sum zero are modulo `p` a permutation of
  those of `± (lam + ρ)`, or `p` divides `⟨μ + ρ, a₀⟩ + 1`. `two_mul_le_of_perm`: in the first case `2 p ≤ ⟨μ + ρ, a₀⟩ + ⟨lam + ρ, a₀⟩`.

For the types `A` to `D` only `p` odd and positive is used, not that `p` is a prime.
-/

namespace IntVector

theorem sum_sq_add_single {n : ℕ} (l : Fin n → ℤ) (j : Fin n) (c : ℤ) : ∑ i, (l + Pi.single j c : Fin n → ℤ) i ^ 2 = ∑ i, l i ^ 2 + (2 * c * l j + c ^ 2) := by
  classical
  have h : ∀ i, (l + Pi.single j c : Fin n → ℤ) i ^ 2 = l i ^ 2 + if i = j then 2 * c * l j + c ^ 2 else 0 := fun i => by
    by_cases hi : i = j
    · subst hi; simp; ring
    · simp [hi]
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j, ite_eq_left (Finset.mem_univ j)]

theorem eq_of_dvd_two_mul {p a b : ℤ} (hp : Odd p) (h : p ∣ 2 * (a - b)) (h1 : a - b < p) (h2 : b - a < p) : a = b := by
  have h3 : p ∣ a - b := (Int.isCoprime_two_right.2 hp).dvd_of_dvd_mul_left h
  have := Int.eq_zero_of_abs_lt_dvd h3 (abs_lt.2 ⟨by linarith, h1⟩)
  linarith

/-- The properties of the relation `μ ⊢ lam` which are used for type `A`, on vectors shifted by `ρ = (n - 1, …, 1, 0)`. -/
structure LinkageA (p : ℤ) (R : ∀ n, (Fin n → ℤ) → (Fin n → ℤ) → Prop) : Prop where
  /-- both weights are dominant -/
  anti_left : ∀ {n m l}, R n m l → StrictAnti m
  anti_right : ∀ {n m l}, R n m l → StrictAnti l
  /-- the difference is a sum of positive roots: only the total, the first and the last coordinate are used -/
  sum_eq : ∀ {n m l}, R n m l → ∑ i, m i = ∑ i, l i
  first_le : ∀ {n m l}, R (n + 1) m l → m 0 ≤ l 0
  le_last : ∀ {n m l}, R (n + 1) m l → l (Fin.last n) ≤ m (Fin.last n)
  /-- the Casimir operator (twice the difference of its values) -/
  casimir : ∀ {n m l}, R n m l → p ∣ ∑ i, l i ^ 2 - ∑ i, m i ^ 2
  /-- translation by the natural module, with weights `e j` -/
  translate : ∀ {n m l}, R (n + 1) m l → ∃ j, R (n + 1) (m + Pi.single 0 1) (l + Pi.single j 1)
  /-- restriction to a Levi subgroup -/
  tail : ∀ {n m l}, R (n + 1) m l → m 0 = l 0 → R n (Fin.tail m) (Fin.tail l)

namespace LinkageA

variable {p : ℤ} {R : ∀ n, (Fin n → ℤ) → (Fin n → ℤ) → Prop}

/-- One translation step: the first coordinate of `m` agrees modulo `p` with a coordinate of `l`. -/
theorem exists_dvd (h : LinkageA p R) {n : ℕ} {m l : Fin (n + 1) → ℤ} (hR : R (n + 1) m l) :
    ∃ j, R (n + 1) (m + Pi.single 0 1) (l + Pi.single j 1) ∧ p ∣ 2 * (m 0 - l j) := by
  obtain ⟨j, hj⟩ := h.translate hR
  refine ⟨j, hj, ?_⟩
  have h1 := h.casimir hj
  rw [sum_sq_add_single, sum_sq_add_single] at h1
  have h2 := dvd_sub (h.casimir hR) h1
  convert h2 using 1
  ring

/-- Type `A`: if `m ≠ l` are linked then `l` is not in the closure of the lowest alcove: `l 0 - l n > p`. -/
theorem lt_of_ne (h : LinkageA p R) (hp : Odd p) : ∀ {n : ℕ} {m l : Fin (n + 1) → ℤ}, R (n + 1) m l → m ≠ l → p < l 0 - l (Fin.last n) := by
  intro n
  induction n with
  | zero =>
    intro m l hR hne
    refine absurd (funext fun i => ?_) hne
    have := h.sum_eq hR
    simpa [Fin.fin_one_eq_zero i] using this
  | succ n ih =>
    intro m l hR hne
    by_contra! hlt
    obtain ⟨k, hk⟩ : ∃ k : ℕ, l 0 - m 0 = k := ⟨(l 0 - m 0).toNat, by have := h.first_le hR; omega⟩
    induction k generalizing m l with
    | zero =>
      have h0 : m 0 = l 0 := by push_cast at hk; omega
      have h1 := ih (h.tail hR h0) fun h1 => hne (by rw [← Fin.cons_self_tail m, ← Fin.cons_self_tail l, h0, h1])
      have h2 : l 1 < l 0 := h.anti_right hR (by simp)
      simp only [Fin.tail, Fin.succ_zero_eq_one, Fin.succ_last] at h1
      change p < l 1 - l (Fin.last (n + 1)) at h1
      omega
    | succ k ihk =>
      obtain ⟨j, hj, hd⟩ := h.exists_dvd hR
      have h0 : m (Fin.last (n + 1)) < m 0 := h.anti_left hR (Fin.last_pos)
      have h1 := h.le_last hR
      have h2 : l j ≤ l 0 := (h.anti_right hR).antitone (Fin.zero_le j)
      have h3 : l (Fin.last (n + 1)) ≤ l j := (h.anti_right hR).antitone (Fin.le_last j)
      push_cast at hk
      have h4 : m 0 = l j := eq_of_dvd_two_mul hp hd (by omega) (by omega)
      have hj0 : j ≠ 0 := by rintro rfl; omega
      have hjl : j ≠ Fin.last (n + 1) := by rintro rfl; omega
      have e1 : (l + Pi.single j 1 : Fin (n + 1 + 1) → ℤ) 0 = l 0 := by simp [hj0.symm]
      have e2 : (l + Pi.single j 1 : Fin (n + 1 + 1) → ℤ) (Fin.last (n + 1)) = l (Fin.last (n + 1)) := by simp [hjl.symm]
      have e3 : (m + Pi.single 0 1 : Fin (n + 1 + 1) → ℤ) 0 = m 0 + 1 := by simp
      refine ihk hj (fun he => ?_) (by rw [e1, e2]; exact hlt) (by rw [e1, e3]; omega)
      have h5 := congrFun he j
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hj0, add_zero] at h5
      have h6 : m j < m 0 := h.anti_left hR (Fin.pos_of_ne_zero hj0)
      omega

end LinkageA

/-- The properties of the relation `μ ⊢ lam` which are used for types `B`, `C`, `D`, on the vectors `m = 2 (μ + ρ)`, `l = 2 (lam + ρ)`. The Levi subgroups in the
chain have the same type and smaller rank. -/
structure LinkageBCD (p : ℤ) (R : ∀ n, (Fin n → ℤ) → (Fin n → ℤ) → Prop) : Prop where
  /-- the weights and `ρ` are integral or half-integral, and the difference is in the root lattice -/
  parity : ∀ {n m l}, R n m l → ∀ i j, 2 ∣ m i - l j
  /-- both weights are dominant (in type `D` the last coordinate may be negative) -/
  abs_lt_left : ∀ {n m l}, R (n + 1) m l → ∀ i, i ≠ 0 → |m i| < m 0
  abs_lt_right : ∀ {n m l}, R (n + 1) m l → ∀ i, i ≠ 0 → |l i| < l 0
  /-- the second alternative is needed only for the torus of type `D₁` -/
  pos_or_eq : ∀ {n m l}, R (n + 1) m l → 0 < m 0 ∨ m = l
  /-- the difference is a sum of positive roots: only the first coordinate is used -/
  first_le : ∀ {n m l}, R (n + 1) m l → m 0 ≤ l 0
  /-- the Casimir operator, up to a factor which is a power of two -/
  casimir : ∀ {n m l}, R n m l → p ∣ ∑ i, l i ^ 2 - ∑ i, m i ^ 2
  /-- translation by the natural module, with weights `± e j`, and `0` in type `B` -/
  translate : ∀ {n m l}, R (n + 1) m l → R (n + 1) (m + Pi.single 0 2) l ∨
    ∃ j, R (n + 1) (m + Pi.single 0 2) (l + Pi.single j 2) ∨ R (n + 1) (m + Pi.single 0 2) (l + Pi.single j (-2))
  /-- restriction to a Levi subgroup -/
  tail : ∀ {n m l}, R (n + 1) m l → m 0 = l 0 → R n (Fin.tail m) (Fin.tail l)

namespace LinkageBCD

variable {p : ℤ} {R : ∀ n, (Fin n → ℤ) → (Fin n → ℤ) → Prop}

/-- One translation step: the first coordinate of `m` agrees modulo `p` with a coordinate of `l` up to sign, or (weight `0` of the natural module) `p` divides
`m 0 + 1`. -/
theorem exists_dvd (h : LinkageBCD p R) (hp : Odd p) {n : ℕ} {m l : Fin (n + 1) → ℤ} (hR : R (n + 1) m l) :
    (R (n + 1) (m + Pi.single 0 2) l ∧ p ∣ m 0 + 1) ∨ ∃ j, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ R (n + 1) (m + Pi.single 0 2) (l + Pi.single j (2 * s)) ∧
      p ∣ m 0 - s * l j := by
  have h2 : IsCoprime p 4 := by
    have : IsCoprime p 2 := Int.isCoprime_two_right.2 hp
    simpa using this.mul_right this
  have h0 := h.casimir hR
  rcases h.translate hR with h1 | ⟨j, h1 | h1⟩
  · refine Or.inl ⟨h1, h2.dvd_of_dvd_mul_left ?_⟩
    have h3 := h.casimir h1
    rw [sum_sq_add_single] at h3
    convert dvd_sub h0 h3 using 1
    ring
  · refine Or.inr ⟨j, 1, Or.inl rfl, h1, h2.dvd_of_dvd_mul_left ?_⟩
    have h3 := h.casimir h1
    rw [sum_sq_add_single, sum_sq_add_single] at h3
    convert dvd_sub h0 h3 using 1
    ring
  · refine Or.inr ⟨j, -1, Or.inr rfl, h1, h2.dvd_of_dvd_mul_left ?_⟩
    have h3 := h.casimir h1
    rw [sum_sq_add_single, sum_sq_add_single] at h3
    convert dvd_sub h0 h3 using 1
    ring

/-- Types `B`, `C`, `D`: if `m ≠ l` are linked then `l 0 > p`, where `l 0 = 2 (lam 0 + ρ 0)`. -/
theorem lt_of_ne (h : LinkageBCD p R) (hp : Odd p) : ∀ {n : ℕ} {m l : Fin n → ℤ}, R n m l → m ≠ l → ∃ hn : 0 < n, p < l ⟨0, hn⟩ := by
  intro n
  induction n with
  | zero => exact fun _ hne => absurd (Subsingleton.elim _ _) hne
  | succ n ih =>
    intro m l hR hne
    refine ⟨n.succ_pos, ?_⟩
    change p < l 0
    by_contra! hlt
    obtain ⟨k, hk⟩ : ∃ k : ℕ, l 0 - m 0 = k := ⟨(l 0 - m 0).toNat, by have := h.first_le hR; omega⟩
    induction k using Nat.strong_induction_on generalizing m l with
    | _ k ihk =>
    have hpos : 0 < m 0 := (h.pos_or_eq hR).resolve_right hne
    have hpar := h.parity hR 0
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · have h0 : m 0 = l 0 := by push_cast at hk; omega
      obtain ⟨hn, h1⟩ := ih (h.tail hR h0) fun h1 => hne (by rw [← Fin.cons_self_tail m, ← Fin.cons_self_tail l, h0, h1])
      have h2 := h.abs_lt_right hR (Fin.succ ⟨0, hn⟩) (Fin.succ_ne_zero _)
      have h3 := le_abs_self (l (Fin.succ ⟨0, hn⟩))
      simp only [Fin.tail] at h1
      omega
    have hp0 := hpar 0
    have e3 : (m + Pi.single 0 2 : Fin (n + 1) → ℤ) 0 = m 0 + 2 := by simp
    rcases h.exists_dvd hp hR with ⟨-, hd⟩ | ⟨j, s, hs, hj, hd⟩
    · obtain ⟨c, hc⟩ := hp
      have := Int.le_of_dvd (by omega) hd
      omega
    · have hle : |l j| ≤ l 0 := by
        by_cases hj0 : j = 0
        · rw [hj0, abs_of_pos (by omega)]
        · exact (h.abs_lt_right hR j hj0).le
      rw [abs_le] at hle
      have hpj := hpar j
      have h4 : m 0 = s * l j := by
        have h5 : 2 * p ∣ m 0 - s * l j := by
          refine IsCoprime.mul_dvd (Int.isCoprime_two_left.2 hp) ?_ hd
          rcases hs with rfl | rfl <;> omega
        have := Int.eq_zero_of_abs_lt_dvd h5 (abs_lt.2 (by rcases hs with rfl | rfl <;> constructor <;> omega))
        linarith
      have hj0 : j ≠ 0 := by rintro rfl; rcases hs with rfl | rfl <;> omega
      have e1 : (l + Pi.single j (2 * s) : Fin (n + 1) → ℤ) 0 = l 0 := by simp [hj0.symm]
      refine ihk (k - 2) (by omega) hj (fun he => ?_) (by rw [e1]; exact hlt) (by rw [e1, e3]; omega)
      have h5 := congrFun he j
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hj0, add_zero] at h5
      have h6 := abs_lt.1 (h.abs_lt_left hR j hj0)
      rcases hs with rfl | rfl <;> omega

end LinkageBCD
/-! ### Three coordinates in a field -/

theorem exists_perm_of_sums {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (f g : Fin 3 → K) (j : Fin 3) (h0 : f 0 = g j) (h1 : ∑ i, f i = ∑ i, g i)
    (hs : ∑ i, f i ^ 2 = ∑ i, g i ^ 2) : ∃ σ : Equiv.Perm (Fin 3), ∀ i, f i = g (σ i) := by
  have e1 := Equiv.sum_comp (Equiv.swap 0 j) g
  have e2 := Equiv.sum_comp (Equiv.swap 0 j) fun i => g i ^ 2
  rw [← e1] at h1
  rw [← e2] at hs
  have h0' : f 0 = g (Equiv.swap 0 j 0) := by rw [Equiv.swap_apply_left]; exact h0
  simp only [Fin.sum_univ_three] at h1 hs
  rw [← h0'] at h1 hs
  set b := g (Equiv.swap 0 j 1) with hb
  set c := g (Equiv.swap 0 j 2) with hc
  have h3 : f 2 = b + c - f 1 := by linear_combination h1
  have h4 : 2 * ((f 1 - b) * (f 1 - c)) = 0 := by rw [h3] at hs; linear_combination hs
  rcases mul_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left h2) with h5 | h5
  · refine ⟨Equiv.swap 0 j, fun i => ?_⟩
    fin_cases i
    · exact h0'
    · exact sub_eq_zero.1 h5
    · change f 2 = c
      rw [h3]; linear_combination -h5
  · refine ⟨(Equiv.swap 1 2).trans (Equiv.swap 0 j), fun i => ?_⟩
    fin_cases i
    · exact h0'
    · exact sub_eq_zero.1 h5
    · change f 2 = b
      rw [h3]; linear_combination -h5

/-- The integral form: a congruence for one coordinate and the congruences for the sum and the sum of squares give a permutation. -/
theorem exists_perm_of_dvd {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (m l : Fin 3 → ℤ) (j : Fin 3) (h0 : (p : ℤ) ∣ m 0 - l j) (h1 : ∑ i, m i = ∑ i, l i)
    (hs : (p : ℤ) ∣ ∑ i, l i ^ 2 - ∑ i, m i ^ 2) : ∃ σ : Equiv.Perm (Fin 3), ∀ i, (p : ℤ) ∣ m i - l (σ i) := by
  have key : ∀ a b : ℤ, (p : ℤ) ∣ a - b ↔ (a : ZMod p) = b := fun a b => by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
  simp only [key] at h0 hs ⊢
  push_cast at hs
  exact exists_perm_of_sums (K := ZMod p) (Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])) (fun i => (m i : ZMod p)) (fun i => (l i : ZMod p)) j h0
    (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod p) h1) hs.symm

/-! ### Type `C₂` -/

/-- The properties of the relation `μ ⊢ lam` for type `C₂`, where `R m₁ m₂ l₁ l₂` stands for `m = μ + ρ`, `l = lam + ρ`, `ρ = (2, 1)`. -/
structure LinkageC2 (p : ℤ) (R : ℤ → ℤ → ℤ → ℤ → Prop) : Prop where
  /-- both weights are dominant -/
  dom_left : ∀ {m₁ m₂ l₁ l₂}, R m₁ m₂ l₁ l₂ → 0 < m₂ ∧ m₂ < m₁
  dom_right : ∀ {m₁ m₂ l₁ l₂}, R m₁ m₂ l₁ l₂ → 0 < l₂ ∧ l₂ < l₁
  /-- the difference is a sum of positive roots -/
  first_le : ∀ {m₁ m₂ l₁ l₂}, R m₁ m₂ l₁ l₂ → m₁ ≤ l₁
  sum_le : ∀ {m₁ m₂ l₁ l₂}, R m₁ m₂ l₁ l₂ → m₁ + m₂ ≤ l₁ + l₂
  parity : ∀ {m₁ m₂ l₁ l₂}, R m₁ m₂ l₁ l₂ → 2 ∣ l₁ + l₂ - (m₁ + m₂)
  /-- the Casimir operator -/
  casimir : ∀ {m₁ m₂ l₁ l₂}, R m₁ m₂ l₁ l₂ → p ∣ l₁ ^ 2 + l₂ ^ 2 - (m₁ ^ 2 + m₂ ^ 2)
  /-- translation by the natural module, with weights `(± 1, 0)`, `(0, ± 1)` -/
  translate : ∀ {m₁ m₂ l₁ l₂}, R m₁ m₂ l₁ l₂ → ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (R (m₁ + 1) m₂ (l₁ + s) l₂ ∨ R (m₁ + 1) m₂ l₁ (l₂ + s))

namespace LinkageC2

variable {p : ℕ} {R : ℤ → ℤ → ℤ → ℤ → Prop} {m₁ m₂ l₁ l₂ : ℤ}

/-- Type `C₂`: the squares of the coordinates of `μ + ρ` are modulo `p` a permutation of those of `lam + ρ`. -/
theorem sq_dvd (h : LinkageC2 p R) (hp : Odd (p : ℤ)) (hR : R m₁ m₂ l₁ l₂) :
    ((p : ℤ) ∣ m₁ ^ 2 - l₁ ^ 2 ∧ (p : ℤ) ∣ m₂ ^ 2 - l₂ ^ 2) ∨ ((p : ℤ) ∣ m₁ ^ 2 - l₂ ^ 2 ∧ (p : ℤ) ∣ m₂ ^ 2 - l₁ ^ 2) := by
  have h0 := h.casimir hR
  have hc : IsCoprime (p : ℤ) 2 := Int.isCoprime_two_right.2 hp
  obtain ⟨s, hs, h1 | h1⟩ := h.translate hR
  · have h2 : (p : ℤ) ∣ m₁ - s * l₁ := by
      refine hc.dvd_of_dvd_mul_left ?_
      convert dvd_sub h0 (h.casimir h1) using 1
      rcases hs with rfl | rfl <;> ring
    have h3 : (p : ℤ) ∣ m₁ ^ 2 - l₁ ^ 2 := by
      convert h2.mul_right (m₁ + s * l₁) using 1
      rcases hs with rfl | rfl <;> ring
    refine Or.inl ⟨h3, ?_⟩
    rw [← dvd_neg]
    convert dvd_add h0 h3 using 1
    ring
  · have h2 : (p : ℤ) ∣ m₁ - s * l₂ := by
      refine hc.dvd_of_dvd_mul_left ?_
      convert dvd_sub h0 (h.casimir h1) using 1
      rcases hs with rfl | rfl <;> ring
    have h3 : (p : ℤ) ∣ m₁ ^ 2 - l₂ ^ 2 := by
      convert h2.mul_right (m₁ + s * l₂) using 1
      rcases hs with rfl | rfl <;> ring
    refine Or.inr ⟨h3, ?_⟩
    rw [← dvd_neg]
    convert dvd_add h0 h3 using 1
    ring

/-- For `0 < a, b` with `a + b < 2 p` and `p ∣ a ^ 2 - b ^ 2`: `a = b` or `a + b = p` (if also `|a - b| < p`). -/
theorem eq_or_add_eq (hp : p.Prime) {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (ha' : a < p) (hb' : b < p) (h : (p : ℤ) ∣ a ^ 2 - b ^ 2) : a = b ∨ a + b = p := by
  have h1 : (p : ℤ) ∣ (a - b) * (a + b) := by convert h using 1; ring
  rcases (Nat.prime_iff_prime_int.1 hp).dvd_or_dvd h1 with h2 | h2
  · left
    have := Int.eq_zero_of_abs_lt_dvd h2 (abs_lt.2 ⟨by omega, by omega⟩)
    omega
  · right
    have h3 : (p : ℤ) ∣ a + b - p := dvd_sub_self_right.2 h2
    have := Int.eq_zero_of_abs_lt_dvd h3 (abs_lt.2 ⟨by omega, by omega⟩)
    omega

/-- Type `C₂`: if `μ ⊢ lam` and `μ ≠ lam` then `lam` is not in the closure of the lowest alcove: `p < l₁ + l₂`. -/
theorem lt_of_ne (h : LinkageC2 p R) (hp : p.Prime) (hp2 : p ≠ 2) (hR : R m₁ m₂ l₁ l₂) (hne : ¬ (m₁ = l₁ ∧ m₂ = l₂)) : (p : ℤ) < l₁ + l₂ := by
  by_contra! hlt
  have hodd := hp.odd_of_ne_two hp2
  have hodd' : Odd (p : ℤ) := by exact_mod_cast hodd
  obtain ⟨a1, a2⟩ := h.dom_left hR
  obtain ⟨b1, b2⟩ := h.dom_right hR
  have h1 := h.first_le hR
  have h2 := h.sum_le hR
  have h3 := h.parity hR
  obtain ⟨c, hc⟩ := hodd'
  rcases h.sq_dvd (by exact_mod_cast hodd) hR with ⟨h4, h5⟩ | ⟨h4, h5⟩
  · have := eq_or_add_eq hp (by omega) (by omega) (by omega) (by omega) h4
    have := eq_or_add_eq hp (by omega) (by omega) (by omega) (by omega) h5
    omega
  · have := eq_or_add_eq hp (by omega) (by omega) (by omega) (by omega) h4
    have := eq_or_add_eq hp (by omega) (by omega) (by omega) (by omega) h5
    omega

end LinkageC2

/-! ### Type `G₂` -/

/-- The weight `a j` of the seven-dimensional module for `G₂`, by its values on the three short coroots `a₀, a₁, a₂` with sum zero. -/
def g2Weight (j : Fin 3) : Fin 3 → ℤ := fun i => if i = j then 2 else -1

/-- The properties of the relation `μ ⊢ lam` for type `G₂`. The vectors `m`, `l` are the values of `μ + ρ`, `lam + ρ` on the three short coroots `a₀, a₁, a₂` with
sum zero, where `a₀` belongs to the highest short root; for `ρ` this is `(5, -1, -4)`. The weight with labels `a` (short simple root) and `c` (long simple root)
has the values `(2 a + 3 c, -a, -a - 3 c)`. -/
structure LinkageG2 (p : ℤ) (R : (Fin 3 → ℤ) → (Fin 3 → ℤ) → Prop) : Prop where
  sum_left : ∀ {m l}, R m l → ∑ i, m i = 0
  sum_right : ∀ {m l}, R m l → ∑ i, l i = 0
  /-- the values of a weight on the three coroots are congruent modulo three -/
  three_dvd_left : ∀ {m l}, R m l → 3 ∣ m 0 - m 1
  three_dvd_right : ∀ {m l}, R m l → 3 ∣ l 0 - l 1
  /-- both weights are dominant -/
  dom_left : ∀ {m l}, R m l → m 1 < 0 ∧ m 2 < m 1
  dom_right : ∀ {m l}, R m l → l 1 < 0 ∧ l 2 < l 1
  /-- the difference is a sum of positive roots: only the first coordinate is used -/
  first_le : ∀ {m l}, R m l → m 0 ≤ l 0
  /-- the Casimir operator, up to a factor `6` -/
  casimir : ∀ {m l}, R m l → p ∣ ∑ i, l i ^ 2 - ∑ i, m i ^ 2
  /-- translation by the module of dimension seven -/
  translate : ∀ {m l}, R m l → R (m + g2Weight 0) l ∨ ∃ j, R (m + g2Weight 0) (l + g2Weight j) ∨ R (m + g2Weight 0) (l - g2Weight j)

theorem sum_sq_add_g2Weight (m : Fin 3 → ℤ) (h : ∑ i, m i = 0) (j : Fin 3) : ∑ i, (m + g2Weight j) i ^ 2 = ∑ i, m i ^ 2 + (6 * m j + 6) := by
  rw [Fin.sum_univ_three] at h
  fin_cases j <;> simp [Fin.sum_univ_three, g2Weight] <;> linear_combination (-2) * h

theorem sum_sq_sub_g2Weight (m : Fin 3 → ℤ) (h : ∑ i, m i = 0) (j : Fin 3) : ∑ i, (m - g2Weight j) i ^ 2 = ∑ i, m i ^ 2 + (-(6 * m j) + 6) := by
  rw [Fin.sum_univ_three] at h
  fin_cases j <;> simp [Fin.sum_univ_three, g2Weight] <;> linear_combination 2 * h

/-- Type `G₂`: if `μ ⊢ lam` then the values of `μ + ρ` on the short coroots are modulo `p` a permutation of those of `± (lam + ρ)`, or `p` divides
`⟨μ + ρ, a₀⟩ + 1`. -/
theorem LinkageG2.exists_perm {p : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) {R : (Fin 3 → ℤ) → (Fin 3 → ℤ) → Prop} (h : LinkageG2 p R) {m l : Fin 3 → ℤ} (hR : R m l) :
    (p : ℤ) ∣ m 0 + 1 ∨ ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∃ σ : Equiv.Perm (Fin 3), ∀ i, (p : ℤ) ∣ m i - s * l (σ i) := by
  have h0 := h.casimir hR
  have hc : IsCoprime (p : ℤ) 6 := by
    have : Nat.Coprime p 6 := by
      rw [show 6 = 2 * 3 by rfl]
      exact Nat.Coprime.mul_right ((Nat.coprime_primes hp.out Nat.prime_two).2 (by omega)) ((Nat.coprime_primes hp.out Nat.prime_three).2 (by omega))
    exact_mod_cast Nat.isCoprime_iff_coprime.2 this
  have hm := h.sum_left hR
  have hl := h.sum_right hR
  rcases h.translate hR with h1 | ⟨j, h1 | h1⟩
  · left
    refine hc.dvd_of_dvd_mul_left ?_
    have h2 := h.casimir h1
    rw [sum_sq_add_g2Weight m hm] at h2
    convert dvd_sub h0 h2 using 1
    ring
  · refine Or.inr ⟨1, Or.inl rfl, ?_⟩
    have h2 := h.casimir h1
    rw [sum_sq_add_g2Weight m hm, sum_sq_add_g2Weight l hl] at h2
    have h3 : (p : ℤ) ∣ m 0 - l j := hc.dvd_of_dvd_mul_left (by convert dvd_sub h0 h2 using 1; ring)
    simpa using exists_perm_of_dvd (by omega) m l j h3 (hm.trans hl.symm) h0
  · refine Or.inr ⟨-1, Or.inr rfl, ?_⟩
    have h2 := h.casimir h1
    rw [sum_sq_add_g2Weight m hm, sum_sq_sub_g2Weight l hl] at h2
    have h3 : (p : ℤ) ∣ m 0 - (-l) j := hc.dvd_of_dvd_mul_left (by rw [Pi.neg_apply]; convert dvd_sub h0 h2 using 1; ring)
    simpa using exists_perm_of_dvd (by omega) m (-l) j h3 (by simp [hm, hl]) (by simpa using h0)

/-- Type `G₂`: if `m`, `l` are congruent up to a permutation and a sign, and not equal, then `m 0 + l 0 ≥ 2 p`. -/
theorem two_mul_le_of_perm {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {m l : Fin 3 → ℤ} (hm : ∑ i, m i = 0) (hl : ∑ i, l i = 0) (hm3 : 3 ∣ m 0 - m 1)
    (hl3 : 3 ∣ l 0 - l 1) (dm : m 1 < 0 ∧ m 2 < m 1) (dl : l 1 < 0 ∧ l 2 < l 1) (hne : m ≠ l) {s : ℤ} (hs : s = 1 ∨ s = -1) {σ : Equiv.Perm (Fin 3)}
    (h : ∀ i, (p : ℤ) ∣ m i - s * l (σ i)) : 2 * (p : ℤ) ≤ m 0 + l 0 := by
  choose v hv using h
  rw [Fin.sum_univ_three] at hm hl
  have hsum : ∑ i, l (σ i) = 0 := by rw [Equiv.sum_comp σ l, Fin.sum_univ_three]; exact hl
  rw [Fin.sum_univ_three] at hsum
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have habs : ∀ i, |m i - s * l (σ i)| ≤ m 0 + l 0 := fun i => by
    have h1 : |m i| ≤ m 0 := by rw [abs_le]; fin_cases i <;> simp <;> omega
    have h2 : ∀ j, |l j| ≤ l 0 := fun j => by rw [abs_le]; fin_cases j <;> simp <;> omega
    have h3 := h2 (σ i)
    rw [abs_le] at h1 h3 ⊢
    rcases hs with rfl | rfl <;> constructor <;> omega
  by_contra! hlt
  have hv1 : ∀ i, |v i| < 2 := fun i => by
    have h1 := habs i
    rw [hv i, abs_mul, abs_of_pos hp0] at h1
    by_contra! h2
    nlinarith
  have hv0 : v 0 + v 1 + v 2 = 0 := by
    have : (p : ℤ) * (v 0 + v 1 + v 2) = 0 := by linear_combination -(hv 0) - (hv 1) - (hv 2) + hm - s * hsum
    exact (mul_eq_zero.1 this).resolve_left hp0.ne'
  have h3p : IsCoprime (3 : ℤ) p := by
    exact_mod_cast Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes Nat.prime_three hp).2 (by omega))
  have hl3' : ∀ i j, 3 ∣ l i - l j := fun i j => by fin_cases i <;> fin_cases j <;> simp <;> omega
  have hv3 : ∀ i j, 3 ∣ m i - m j → 3 ∣ v i - v j := fun i j hij => by
    refine h3p.dvd_of_dvd_mul_left ?_
    have h1 : (p : ℤ) * (v i - v j) = (m i - m j) - s * (l (σ i) - l (σ j)) := by linear_combination -(hv i) + (hv j)
    rw [h1]
    exact dvd_sub hij ((hl3' _ _).mul_left s)
  have w1 := hv3 0 1 hm3
  have w2 := hv3 0 2 (by omega)
  have b0 := abs_lt.1 (hv1 0)
  have b1 := abs_lt.1 (hv1 1)
  have b2 := abs_lt.1 (hv1 2)
  have z0 : v 0 = 0 := by omega
  have z1 : v 1 = 0 := by omega
  have z2 : v 2 = 0 := by omega
  have e0 := hv 0
  have e1 := hv 1
  have e2 := hv 2
  rw [z0, mul_zero] at e0
  rw [z1, mul_zero] at e1
  rw [z2, mul_zero] at e2
  have hinj : ∀ i j, i ≠ j → σ i ≠ σ j := fun i j hij h => hij (σ.injective h)
  have i01 := hinj 0 1 (by decide)
  have i02 := hinj 0 2 (by decide)
  have i12 := hinj 1 2 (by decide)
  refine hne (funext fun i => ?_)
  generalize σ 0 = a at *
  generalize σ 1 = b at *
  generalize σ 2 = c at *
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at i01 i02 i12 e0 e1 e2 <;> rcases hs with rfl | rfl <;> fin_cases i <;> simp <;> omega

end IntVector
