/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Classical.FlagParabolics

/-!
# Levels of the flag cocharacters `λ_m`

For the standard bases `simpleB/C/D n` of `ClassicalRoots` and `λ_m = flagWt n m` (`1` on the first
`m` coordinates), the node `α_{j+1}` is `simple n j` (0-indexed `j`).  We prove
`⟨α_k, λ_{j+1}⟩ = δ_{kj}` (B: all `j`; C: all `j`, except the long end node pairs to `2` with
`λ_n`; D: `j + 2 < n`), hence `⟨β, λ_{j+1}⟩` is the coefficient of `α_{j+1}` in `β`.
D spin nodes: `λ_{n-1}` pairs to `1` with both `α_{n-1}` and `α_n`, and `λ_n = Σ ε` pairs to `0`
with `α_{n-1}` and to `2` with `α_n` (doubled level).  Also `⟨β, λ_m⟩ ∈ [-2, 2]` on `Φ`.
-/

open Finset AlgebraicGeometry.GroupScheme.FlagParabolics

namespace ClassicalRoots

variable {n : ℕ}

lemma epsN_dot_flagWt (a m : ℕ) :
    epsN n a ⬝ᵥ flagWt n m = if a < n ∧ a < m then 1 else 0 := by
  by_cases h : a < n
  · have : epsN n a = eps (⟨a, h⟩ : Fin n) := by
      ext x; simp [epsN, eps, Pi.single_apply, Fin.ext_iff]
    rw [this, eps_dot]; simp [flagWt, h]
  · have : epsN n a = 0 := by
      ext x; have := x.2; simp [epsN]; omega
    simp [this, h]

lemma pairB (k j : Fin n) : simpleB n k ⬝ᵥ flagWt n (j + 1) = if k = j then 1 else 0 := by
  have hk := k.2; have hj := j.2
  unfold simpleB
  by_cases h1 : (k : ℕ) + 1 < n
  · rw [ite_eq_left h1, sub_dotProduct, epsN_dot_flagWt, epsN_dot_flagWt]
    simp only [Fin.ext_iff]; split_ifs <;> omega
  · rw [ite_eq_right h1, epsN_dot_flagWt]
    simp only [Fin.ext_iff]; split_ifs <;> omega

lemma pairC (k j : Fin n) : simpleC n k ⬝ᵥ flagWt n (j + 1) =
    if k = j then (if k.val + 1 < n then 1 else 2) else 0 := by
  have hk := k.2; have hj := j.2
  unfold simpleC
  by_cases h1 : (k : ℕ) + 1 < n
  · rw [ite_eq_left h1, sub_dotProduct, epsN_dot_flagWt, epsN_dot_flagWt]
    simp only [Fin.ext_iff]; split_ifs <;> omega
  · rw [ite_eq_right h1, smul_dotProduct, epsN_dot_flagWt]
    simp only [Fin.ext_iff, smul_eq_mul]; split_ifs <;> omega

lemma pairD (k j : Fin n) (hj : j.val + 2 < n) :
    simpleD n k ⬝ᵥ flagWt n (j + 1) = if k = j then 1 else 0 := by
  have hk := k.2
  unfold simpleD
  by_cases h1 : (k : ℕ) + 1 < n
  · rw [ite_eq_left h1, sub_dotProduct, epsN_dot_flagWt, epsN_dot_flagWt]
    simp only [Fin.ext_iff]; split_ifs <;> omega
  · rw [ite_eq_right h1, add_dotProduct, epsN_dot_flagWt, epsN_dot_flagWt]
    simp only [Fin.ext_iff]; split_ifs <;> omega

/-- D spin nodes, `λ_{n-1}`: pairs to `1` with `α_{n-1}` and `α_n`, `0` with the others. -/
lemma pairD_spin1 (hn : 2 ≤ n) (k : Fin n) :
    simpleD n k ⬝ᵥ flagWt n (n - 1) =
      if k.val = n - 2 ∨ k.val = n - 1 then 1 else 0 := by
  have hk := k.2
  unfold simpleD
  by_cases h1 : (k : ℕ) + 1 < n
  · rw [ite_eq_left h1, sub_dotProduct, epsN_dot_flagWt, epsN_dot_flagWt]
    split_ifs <;> omega
  · rw [ite_eq_right h1, add_dotProduct, epsN_dot_flagWt, epsN_dot_flagWt]
    split_ifs <;> omega

/-- D, `λ_n = Σ ε`: pairs to `0` with `α_k` (`k < n-1`) and to `2` with `α_n` (doubled). -/
lemma pairD_spin2 (hn : 2 ≤ n) (k : Fin n) :
    simpleD n k ⬝ᵥ flagWt n n = if k.val = n - 1 then 2 else 0 := by
  have hk := k.2
  unfold simpleD
  by_cases h1 : (k : ℕ) + 1 < n
  · rw [ite_eq_left h1, sub_dotProduct, epsN_dot_flagWt, epsN_dot_flagWt]
    split_ifs <;> omega
  · rw [ite_eq_right h1, add_dotProduct, epsN_dot_flagWt, epsN_dot_flagWt]
    split_ifs <;> omega

/-- Pairing with `λ` of a combination of simple roots picks out the weighted coefficient. -/
lemma dot_sum_simple {ι : Type*} [Fintype ι] (simple : ι → Fin n → ℤ) (c : ι → ℤ)
    (w : Fin n → ℤ) : (∑ k, c k • simple k) ⬝ᵥ w = ∑ k, c k * (simple k ⬝ᵥ w) := by
  rw [sum_dotProduct]
  exact Finset.sum_congr rfl fun k _ => by rw [smul_dotProduct, smul_eq_mul]

/-- Type B: `⟨β, λ_{j+1}⟩` is the coefficient of `α_{j+1}`. -/
theorem levelB (c : Fin n → ℤ) (j : Fin n) :
    (∑ k, c k • simpleB n k) ⬝ᵥ flagWt n (j + 1) = c j := by
  rw [dot_sum_simple, Finset.sum_eq_single j]
  · simp [pairB]
  · intro k _ hk; simp [pairB, hk]
  · simp

/-- Type C: the same, with the long end node `α_n` having level doubled
(`⟨β, λ_n⟩ = 2 c_n`); here `j + 1 < n`. -/
theorem levelC (c : Fin n → ℤ) (j : Fin n) (hj : j.val + 1 < n) :
    (∑ k, c k • simpleC n k) ⬝ᵥ flagWt n (j + 1) = c j := by
  rw [dot_sum_simple, Finset.sum_eq_single j]
  · simp [pairC, hj]
  · intro k _ hk; simp [pairC, hk]
  · simp

theorem levelC_last (c : Fin n → ℤ) (j : Fin n) (hj : ¬ j.val + 1 < n) :
    (∑ k, c k • simpleC n k) ⬝ᵥ flagWt n (j + 1) = 2 * c j := by
  rw [dot_sum_simple, Finset.sum_eq_single j]
  · simp [pairC, hj]; ring
  · intro k _ hk; simp [pairC, hk]
  · simp

/-- Type D: `⟨β, λ_{j+1}⟩` is the coefficient of `α_{j+1}` for `j + 2 < n` (i.e. `m ≤ n-2`). -/
theorem levelD (c : Fin n → ℤ) (j : Fin n) (hj : j.val + 2 < n) :
    (∑ k, c k • simpleD n k) ⬝ᵥ flagWt n (j + 1) = c j := by
  rw [dot_sum_simple, Finset.sum_eq_single j]
  · simp [pairD _ _ hj]
  · intro k _ hk; simp [pairD _ _ hj, hk]
  · simp

/-- D spin node `n-1`: level is `c_{n-1} + c_n`. -/
theorem levelD_spin1 (hn : 2 ≤ n) (c : Fin n → ℤ) :
    (∑ k, c k • simpleD n k) ⬝ᵥ flagWt n (n - 1) =
      c ⟨n - 2, by omega⟩ + c ⟨n - 1, by omega⟩ := by
  rw [dot_sum_simple]
  simp only [pairD_spin1 hn, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, show (Finset.univ.filter fun k : Fin n => k.val = n - 2 ∨ k.val = n - 1)
      = {⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} by
    ext k; simp [Fin.ext_iff]]
  rw [Finset.sum_pair]; intro h; have := congrArg Fin.val h; simp at this; omega

/-- D spin node `λ_n = Σ ε`: level is `2 c_n`. -/
theorem levelD_spin2 (hn : 2 ≤ n) (c : Fin n → ℤ) :
    (∑ k, c k • simpleD n k) ⬝ᵥ flagWt n n = 2 * c ⟨n - 1, by omega⟩ := by
  rw [dot_sum_simple, Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
  · simp [pairD_spin2 hn]; ring
  · intro k _ hk
    have : k.val ≠ n - 1 := fun h => hk (Fin.ext h)
    simp [pairD_spin2 hn, this]
  · simp

/-! ### Range of levels -/

lemma flagWt_dot_long {i j : Fin n} {s t : ℤ} (m : ℕ) :
    (s • eps i + t • eps j) ⬝ᵥ flagWt n m = s * flagWt n m i + t * flagWt n m j := by
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, eps_dot, eps_dot]; rfl

lemma level_long_le (m : ℕ) {β : Fin n → ℤ} (hβ : IsLong β) :
    -2 ≤ β ⬝ᵥ flagWt n m ∧ β ⬝ᵥ flagWt n m ≤ 2 := by
  obtain ⟨i, j, -, s, t, hs, ht, rfl⟩ := hβ
  rw [flagWt_dot_long]
  rcases flagWt_range n m i with h1 | h1 <;> rcases flagWt_range n m j with h2 | h2 <;>
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp [h1, h2]

/-- Long roots: level `2` iff `β = ε_i + ε_j` with `i ≠ j` both `< m`. -/
lemma level_long_eq_two (m : ℕ) {β : Fin n → ℤ} (hβ : IsLong β) (h : β ⬝ᵥ flagWt n m = 2) :
    ∃ i j : Fin n, i ≠ j ∧ i.val < m ∧ j.val < m ∧ β = eps i + eps j := by
  obtain ⟨i, j, hij, s, t, hs, ht, rfl⟩ := hβ
  rw [flagWt_dot_long] at h
  rcases flagWt_range n m i with h1 | h1 <;> rcases flagWt_range n m j with h2 | h2 <;>
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp [h1, h2] at h
  refine ⟨i, j, hij, ?_, ?_, by simp⟩ <;> by_contra hc <;> simp_all [flagWt]

/-- Long roots: level `-2` iff `β = -ε_i - ε_j` with `i ≠ j` both `< m`. -/
lemma level_long_eq_neg_two (m : ℕ) {β : Fin n → ℤ} (hβ : IsLong β)
    (h : β ⬝ᵥ flagWt n m = -2) :
    ∃ i j : Fin n, i ≠ j ∧ i.val < m ∧ j.val < m ∧ β = -(eps i + eps j) := by
  obtain ⟨i, j, hij, s, t, hs, ht, rfl⟩ := hβ
  rw [flagWt_dot_long] at h
  rcases flagWt_range n m i with h1 | h1 <;> rcases flagWt_range n m j with h2 | h2 <;>
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp [h1, h2] at h
  refine ⟨i, j, hij, ?_, ?_, by simp [add_comm]⟩ <;> by_contra hc <;> simp_all [flagWt]

lemma level_short (m : ℕ) {β : Fin n → ℤ} (hβ : IsShort β) :
    -1 ≤ β ⬝ᵥ flagWt n m ∧ β ⬝ᵥ flagWt n m ≤ 1 := by
  obtain ⟨i, s, hs, rfl⟩ := hβ
  simp only [smul_dotProduct, eps_dot, smul_eq_mul]
  rcases flagWt_range n m i with h1 | h1 <;> rcases hs with rfl | rfl <;> simp [h1]

/-- Double roots `±2ε_i`: level `±2` if `i < m`, else `0`. -/
lemma level_double (m : ℕ) {β : Fin n → ℤ} (hβ : IsDouble β) :
    ∃ i : Fin n, ∃ s : ℤ, IsSign s ∧ β = (2 * s) • eps i ∧
      β ⬝ᵥ flagWt n m = if i.val < m then 2 * s else 0 := by
  obtain ⟨i, s, hs, rfl⟩ := hβ
  refine ⟨i, s, hs, rfl, ?_⟩
  simp only [smul_dotProduct, eps_dot, smul_eq_mul, flagWt]
  split_ifs <;> simp

lemma level_double_le (m : ℕ) {β : Fin n → ℤ} (hβ : IsDouble β) :
    -2 ≤ β ⬝ᵥ flagWt n m ∧ β ⬝ᵥ flagWt n m ≤ 2 := by
  obtain ⟨i, s, hs, -, h⟩ := level_double m hβ
  rw [h]; rcases hs with rfl | rfl <;> split_ifs <;> omega

theorem level_PhiD (m : ℕ) {β : Fin n → ℤ} (hβ : β ∈ PhiD n) :
    -2 ≤ β ⬝ᵥ flagWt n m ∧ β ⬝ᵥ flagWt n m ≤ 2 :=
  level_long_le m (mem_PhiD.1 hβ)

theorem level_PhiB (m : ℕ) {β : Fin n → ℤ} (hβ : β ∈ PhiB n) :
    -2 ≤ β ⬝ᵥ flagWt n m ∧ β ⬝ᵥ flagWt n m ≤ 2 := by
  rcases mem_PhiB.1 hβ with h | h
  · exact level_long_le m h
  · have := level_short m h; omega

theorem level_PhiC (m : ℕ) {β : Fin n → ℤ} (hβ : β ∈ PhiC n) :
    -2 ≤ β ⬝ᵥ flagWt n m ∧ β ⬝ᵥ flagWt n m ≤ 2 := by
  rcases mem_PhiC.1 hβ with h | h
  · exact level_long_le m h
  · exact level_double_le m h

end ClassicalRoots

