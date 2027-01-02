/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.NthRewrite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Three or four weights

Let `R` be a set of roots in a torsion-free group `X` with coroots `cor`, such that every root `α` has another root `β` which is not proportional to `α` and with
`⟨α, β^∨⟩ ≠ 0` (this holds for an irreducible root system of rank at least two). Let `ω` be a family of elements of `X` which is stable under the reflections, as a
multiset.

* `neg_of_pair_sum`: let `ω` have four elements with sum zero. If `ω_i + ω_j` is a multiple of a root, then `ω` is stable under `-1`.
* `eq_zero_of_three`: if `ω` has three elements and is stable under `-1`, then `ω = 0`.
-/

namespace FourWeights

variable {X : Type*} [AddCommGroup X] [IsAddTorsionFree X] {R : Set X} {cor : X → X →+ ℤ}

/-- Every root has a root which is neither proportional nor orthogonal to it. -/
def HasNeighbours (R : Set X) (cor : X → X →+ ℤ) : Prop :=
  ∀ α ∈ R, ∃ β ∈ R, cor β α ≠ 0 ∧ ∀ m n : ℤ, m • α = n • β → m = 0

/-- The family `ω` is stable under the reflections, as a multiset. -/
def Stable (R : Set X) (cor : X → X →+ ℤ) {n : ℕ} (ω : Fin n → X) : Prop :=
  ∀ β ∈ R, ∃ π : Equiv.Perm (Fin n), ∀ i, ω (π i) = ω i - cor β (ω i) • β

omit [IsAddTorsionFree X] in
theorem ne_zero_of_two (h2 : ∀ β ∈ R, cor β β = 2) {β : X} (hβ : β ∈ R) : β ≠ 0 := fun h => by
  have := h2 β hβ; rw [h, map_zero] at this; omega

theorem smul_eq_zero' {β : X} (hβ : β ≠ 0) {m : ℤ} (h : m • β = 0) : m = 0 := by
  by_contra hm; exact hβ ((IsAddTorsionFree.zsmul_eq_zero_iff_right hm).1 h)

theorem sum_eq_zero (h2 : ∀ β ∈ R, cor β β = 2) (hss : ∀ x, (∀ β ∈ R, cor β x = 0) → x = 0) {n : ℕ} {ω : Fin n → X} (hω : Stable R cor ω) : ∑ i, ω i = 0 := by
  refine hss _ fun β hβ => ?_
  obtain ⟨π, hπ⟩ := hω β hβ
  have h1 : ∑ i, ω (π i) = ∑ i, ω i := Equiv.sum_comp π ω
  simp only [hπ, Finset.sum_sub_distrib, ← Finset.sum_smul] at h1
  rw [map_sum]
  exact smul_eq_zero' (ne_zero_of_two h2 hβ) (sub_eq_self.1 h1)

theorem exists_others {a b : Fin 4} (hab : a ≠ b) : ∃ c d : Fin 4, c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ c ≠ d ∧ (∀ i, i = a ∨ i = b ∨ i = c ∨ i = d) := by
  revert a b; decide

omit [IsAddTorsionFree X] in
theorem sum_four {a b c d : Fin 4} (hab : a ≠ b) (h1 : c ≠ a) (h2 : c ≠ b) (h3 : d ≠ a) (h4 : d ≠ b) (h5 : c ≠ d) (ω : Fin 4 → X) : ∑ i, ω i = ω a + ω b + (ω c + ω d) := by
  have h6 : (Finset.univ : Finset (Fin 4)) = {a, b, c, d} := by
    symm; apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h5] <;> simp [*, Ne.symm]
  rw [h6, Finset.sum_insert, Finset.sum_insert, Finset.sum_pair h5]
  · abel
  · simp [h2.symm, h4.symm]
  · simp [hab, h1.symm, h3.symm]

/-- A family of four elements with sum zero which contains `x` and `- x` is stable under `-1`. -/
theorem neg_of_opposite {X : Type*} [AddCommGroup X] [IsAddTorsionFree X]
    {ω : Fin 4 → X} (h0 : ∑ i, ω i = 0) {a b : Fin 4} (hab : a ≠ b) (h : ω a + ω b = 0) : ∃ π : Equiv.Perm (Fin 4), ∀ i, ω (π i) = -ω i := by
  obtain ⟨c, d, h1, h2, h3, h4, h5, hall⟩ := exists_others hab
  rw [sum_four hab h1 h2 h3 h4 h5, h, zero_add] at h0
  refine ⟨Equiv.swap a b * Equiv.swap c d, fun i => ?_⟩
  rw [Equiv.Perm.mul_apply]
  rcases hall i with rfl | rfl | rfl | rfl
  · rw [Equiv.swap_apply_of_ne_of_ne h1.symm h3.symm, Equiv.swap_apply_left]; exact eq_neg_of_add_eq_zero_right h
  · rw [Equiv.swap_apply_of_ne_of_ne h2.symm h4.symm, Equiv.swap_apply_right]; exact eq_neg_of_add_eq_zero_left h
  · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h3 h4]; exact eq_neg_of_add_eq_zero_right h0
  · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h1 h2]; exact eq_neg_of_add_eq_zero_left h0

/-- The case of two different indices. -/
theorem neg_of_pair_sum_ne (h2 : ∀ β ∈ R, cor β β = 2) (hR : HasNeighbours R cor) {ω : Fin 4 → X} (hω : Stable R cor ω) (h0 : ∑ i, ω i = 0) {α : X} (hα : α ∈ R)
    {a b : Fin 4} (hab : a ≠ b) {n : ℤ} (h : ω a + ω b = n • α) : ∃ π : Equiv.Perm (Fin 4), ∀ i, ω (π i) = -ω i := by
  by_contra hno
  have hopp : ∀ i j, i ≠ j → ω i + ω j ≠ 0 := fun i j hij h1 => hno (neg_of_opposite h0 hij h1)
  have hα0 := ne_zero_of_two h2 hα
  have hn : n ≠ 0 := fun hn => hopp a b hab (by rw [h, hn, zero_smul])
  obtain ⟨π, hπ⟩ := hω α hα
  have hcor : cor α (ω a) + cor α (ω b) = 2 * n := by rw [← map_add, h, map_zsmul, h2 α hα, smul_eq_mul]; ring
  -- `ω_c` and `ω_d` are the images of `ω_a` and `ω_b` under the reflection
  obtain ⟨c, d, h1, h2', h3, h4, h5, hall, hc, hd⟩ : ∃ c d : Fin 4, c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ c ≠ d ∧ (∀ i, i = a ∨ i = b ∨ i = c ∨ i = d) ∧
      ω c = ω a - cor α (ω a) • α ∧ ω d = ω b - cor α (ω b) • α := by
    obtain ⟨c, d, h1, h2', h3, h4, h5, hall⟩ := exists_others hab
    have hs := h0
    rw [sum_four hab h1 h2' h3 h4 h5, h] at hs
    have hb : ω b = n • α - ω a := eq_sub_of_add_eq' h
    have e : cor α (ω b) = 2 * n - cor α (ω a) := by omega
    -- it is enough to know one of the two equations
    have k1 : ω c = ω a - cor α (ω a) • α → ω d = ω b - cor α (ω b) • α := fun h6 => by
      have h7 : ω d = -(n • α) - ω c := by rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero, ← hs]; abel
      rw [h7, h6, hb, ← hb, e, hb, sub_smul, mul_smul, two_smul]; abel
    have k1' : ω d = ω a - cor α (ω a) • α → ω c = ω b - cor α (ω b) • α := fun h6 => by
      have h7 : ω c = -(n • α) - ω d := by rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero, ← hs]; abel
      rw [h7, h6, hb, ← hb, e, hb, sub_smul, mul_smul, two_smul]; abel
    have k2 : ω c = ω b - cor α (ω b) • α → ω d = ω a - cor α (ω a) • α := fun h6 => by
      have h7 : ω d = -(n • α) - ω c := by rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero, ← hs]; abel
      rw [h7, h6, hb, ← hb, e, hb, sub_smul, mul_smul, two_smul]; abel
    have k2' : ω d = ω b - cor α (ω b) • α → ω c = ω a - cor α (ω a) • α := fun h6 => by
      have h7 : ω c = -(n • α) - ω d := by rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero, ← hs]; abel
      rw [h7, h6, hb, ← hb, e, hb, sub_smul, mul_smul, two_smul]; abel
    have hall' : ∀ i, i = a ∨ i = b ∨ i = d ∨ i = c := fun i => by rcases hall i with h | h | h | h <;> simp [h]
    have ha := hπ a
    rcases hall (π a) with h6 | h6 | h6 | h6 <;> rw [h6] at ha
    · -- `ω_a` is fixed
      have h7 : cor α (ω a) = 0 := smul_eq_zero' hα0 (sub_eq_self.1 ha.symm)
      have hb' := hπ b
      rcases hall (π b) with h8 | h8 | h8 | h8 <;> rw [h8] at hb'
      · exact absurd (π.injective (h6.trans h8.symm)) hab
      · have h9 : cor α (ω b) = 0 := smul_eq_zero' hα0 (sub_eq_self.1 hb'.symm)
        omega
      · exact ⟨d, c, h3, h4, h1, h2', h5.symm, hall', k2 hb', hb'⟩
      · exact ⟨c, d, h1, h2', h3, h4, h5, hall, k2' hb', hb'⟩
    · exfalso
      have h7 : cor α (ω b) = -cor α (ω a) := by rw [ha, map_sub, map_zsmul, h2 α hα, smul_eq_mul]; ring
      omega
    · exact ⟨c, d, h1, h2', h3, h4, h5, hall, ha, k1 ha⟩
    · exact ⟨d, c, h3, h4, h1, h2', h5.symm, hall', ha, k1' ha⟩
  -- all pairs except `{a, c}` and `{b, d}` have sums which are multiples of `α`
  have hpair : ∀ i j, i ≠ j → (∃ m : ℤ, ω i + ω j = m • α) ∨ (i = a ∧ j = c) ∨ (i = c ∧ j = a) ∨ (i = b ∧ j = d) ∨ (i = d ∧ j = b) := by
    have e1 : ω c + ω d = (-n) • α := by
      rw [hc, hd, neg_smul]
      have : (cor α (ω a) • α + cor α (ω b) • α : X) = n • α + n • α := by rw [← add_smul, hcor, two_mul, add_smul]
      calc _ = (ω a + ω b) - (cor α (ω a) • α + cor α (ω b) • α) := by abel
        _ = _ := by rw [this, h]; abel
    have e2 : ω a + ω d = (n - cor α (ω b)) • α := by rw [hd, sub_smul, ← h]; abel
    have e3 : ω b + ω c = (n - cor α (ω a)) • α := by rw [hc, sub_smul, ← h]; abel
    intro i j hij
    rcases hall i with rfl | rfl | rfl | rfl <;> rcases hall j with rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hij
      | exact .inr (.inl ⟨rfl, rfl⟩)
      | exact .inr (.inr (.inl ⟨rfl, rfl⟩))
      | exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
      | exact .inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))
      | exact .inl ⟨_, h⟩
      | exact .inl ⟨_, (add_comm _ _).trans h⟩
      | exact .inl ⟨_, e1⟩
      | exact .inl ⟨_, (add_comm _ _).trans e1⟩
      | exact .inl ⟨_, e2⟩
      | exact .inl ⟨_, (add_comm _ _).trans e2⟩
      | exact .inl ⟨_, e3⟩
      | exact .inl ⟨_, (add_comm _ _).trans e3⟩
  -- the reflection for a neighbour of `α`
  obtain ⟨β, hβ, hβα, hprop⟩ := hR α hα
  obtain ⟨τ, hτ⟩ := hω β hβ
  have key : ∀ i j, i ≠ j → (∃ m : ℤ, ω i + ω j = m • α) → ¬ ∃ m : ℤ, ω (τ i) + ω (τ j) = m • α := by
    rintro i j hij ⟨m, hm⟩ ⟨m', hm'⟩
    have h6 : ω (τ i) + ω (τ j) = m • α - (m * cor β α) • β := by
      have h7 : cor β (ω i) + cor β (ω j) = m * cor β α := by rw [← map_add, hm, map_zsmul, smul_eq_mul]
      rw [hτ, hτ, ← hm, ← h7, add_smul]; abel
    rw [h6] at hm'
    have h8 : (m - m') • α = (m * cor β α) • β := by rw [sub_smul, ← hm']; abel
    have h9 := hprop _ _ h8
    rw [h9, zero_smul] at h8
    have h10 := smul_eq_zero' (ne_zero_of_two h2 hβ) h8.symm
    have h11 := (mul_eq_zero.1 h10).resolve_right hβα
    exact hopp i j hij (by rw [hm, h11, zero_smul])
  have e2 : ω a + ω d = (n - cor α (ω b)) • α := by rw [hd, sub_smul, ← h]; abel
  have h6 := (hpair (τ a) (τ b) fun h => hab (τ.injective h)).resolve_left (key a b hab ⟨_, h⟩)
  have h7 := (hpair (τ a) (τ d) fun h => h3.symm (τ.injective h)).resolve_left (key a d h3.symm ⟨_, e2⟩)
  have h8 : τ b = τ d := by
    rcases h6 with ⟨h6, h6'⟩ | ⟨h6, h6'⟩ | ⟨h6, h6'⟩ | ⟨h6, h6'⟩ <;> rcases h7 with ⟨h7, h7'⟩ | ⟨h7, h7'⟩ | ⟨h7, h7'⟩ | ⟨h7, h7'⟩ <;> rw [h6'] <;> rw [h7'] <;>
      rw [h6] at h7 <;> (exfalso; first | exact h1 h7 | exact h1 h7.symm | exact hab h7 | exact hab h7.symm | exact h3 h7 | exact h3 h7.symm | exact h2' h7 | exact h2' h7.symm | exact h4 h7 | exact h4 h7.symm | exact h5 h7 | exact h5 h7.symm)
  exact h4.symm (τ.injective h8)

/-- **Four weights.** -/
theorem neg_of_pair_sum (h2 : ∀ β ∈ R, cor β β = 2) (hR : HasNeighbours R cor) {ω : Fin 4 → X} (hω : Stable R cor ω) (h0 : ∑ i, ω i = 0)
    (hz : ∀ i, ω i = 0 → (∀ j, ω j = 0) ∨ ∃ β ∈ R, ∃ n : ℤ, ∃ j, ω j = n • β ∧ ω j ≠ 0) {α : X} (hα : α ∈ R)
    {a b : Fin 4} {n : ℤ} (h : ω a + ω b = n • α) : ∃ π : Equiv.Perm (Fin 4), ∀ i, ω (π i) = -ω i := by
  by_cases hab : a = b
  swap
  · exact neg_of_pair_sum_ne h2 hR hω h0 hα hab h
  subst hab
  -- a nonzero weight `x` with `2 x = m β`
  have key : ∀ {β : X} {m : ℤ} {i : Fin 4}, β ∈ R → ω i + ω i = m • β → ω i ≠ 0 → ∃ π : Equiv.Perm (Fin 4), ∀ i, ω (π i) = -ω i := fun {β m i} hβ h3 h4 => by
    obtain ⟨π, hπ⟩ := hω β hβ
    have h5 : cor β (ω i) = m := by
      have := congrArg (cor β) h3
      rw [map_add, map_zsmul, h2 β hβ, smul_eq_mul] at this; omega
    have h6 : ω (π i) = -ω i := by rw [hπ, h5, ← h3]; abel
    refine neg_of_opposite h0 (a := i) (b := π i) (fun h7 => h4 ?_) (by rw [h6, add_neg_cancel])
    rw [← h7] at h6
    have h8 : (2 : ℕ) • ω i = 0 := by rw [two_nsmul]; nth_rewrite 1 [h6]; exact neg_add_cancel _
    exact (nsmul_eq_zero_iff_right (by norm_num)).1 h8
  by_cases ha : ω a = 0
  · rcases hz a ha with h3 | ⟨β, hβ, m, j, hj, hj0⟩
    · exact ⟨1, fun i => by rw [h3, h3, neg_zero]⟩
    · exact key (m := 2 * m) hβ (by rw [hj, ← add_smul]; congr 1; ring) hj0
  · exact key hα h ha

/-- **Three weights.** -/
theorem eq_zero_of_three (h2 : ∀ β ∈ R, cor β β = 2) (hR : HasNeighbours R cor) (hss : ∀ x, (∀ β ∈ R, cor β x = 0) → x = 0) {ω : Fin 3 → X}
    (hω : Stable R cor ω) (hneg : ∃ π : Equiv.Perm (Fin 3), ∀ i, ω (π i) = -ω i) (i : Fin 3) : ω i = 0 := by
  have h0 := sum_eq_zero h2 hss hω
  rw [Fin.sum_univ_three] at h0
  have hself : ∀ x : X, x = -x → x = 0 := fun x hx => by
    have h8 : (2 : ℕ) • x = 0 := by rw [two_nsmul]; nth_rewrite 1 [hx]; exact neg_add_cancel _
    exact (nsmul_eq_zero_iff_right (by norm_num)).1 h8
  -- one of the weights is zero
  obtain ⟨π, hπ⟩ := hneg
  obtain ⟨a, ha⟩ : ∃ a, ω a = 0 := by
    by_cases hfix : ∃ a, π a = a
    · obtain ⟨a, ha⟩ := hfix
      exact ⟨a, hself _ (by rw [← hπ, ha])⟩
    · push Not at hfix
      have h3 : π (π (π 0)) = 0 := by
        have : ∀ π : Equiv.Perm (Fin 3), (∀ a, π a ≠ a) → π (π (π 0)) = 0 := by decide
        exact this π hfix
      refine ⟨0, hself _ ?_⟩
      nth_rewrite 1 [← h3]
      rw [hπ, hπ, hπ, neg_neg]
  -- the others are `x` and `-x`
  have hx : ∀ i j, ω i = ω j ∨ ω i = -ω j ∨ ω i = 0 ∨ ω j = 0 := by
    intro i j
    have h1 : ∀ x y : X, x + y = 0 → x = -y := fun x y h => eq_neg_of_add_eq_zero_left h
    fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at ha <;> rw [ha] at h0 <;> simp only [zero_add, add_zero] at h0 <;>
      have h3 := h1 _ _ h0 <;> have h4 := h1 _ _ ((add_comm _ _).trans h0) <;>
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> tauto
  by_contra hi
  have key : ∀ β ∈ R, cor β (ω i) ≠ 0 → (2 : ℤ) • ω i = cor β (ω i) • β := fun β hβ h3 => by
    obtain ⟨τ, hτ⟩ := hω β hβ
    have h4 := hτ i
    have hβ0 := ne_zero_of_two h2 hβ
    rcases hx (τ i) i with h5 | h5 | h5 | h5
    · rw [h5] at h4; exact absurd (smul_eq_zero' hβ0 (sub_eq_self.1 h4.symm)) h3
    · rw [h5] at h4
      rw [two_smul, ← sub_eq_zero]
      have : ω i + ω i - cor β (ω i) • β = (ω i - cor β (ω i) • β) + ω i := by abel
      rw [this, ← h4, neg_add_cancel]
    · rw [h5] at h4
      have h6 := congrArg (cor β) (sub_eq_zero.1 h4.symm)
      rw [map_zsmul, h2 β hβ, smul_eq_mul] at h6; omega
    · exact absurd h5 hi
  obtain ⟨α, hα, hα0⟩ : ∃ β ∈ R, cor β (ω i) ≠ 0 := by
    by_contra! h; exact hi (hss _ h)
  obtain ⟨β, hβ, hβα, hprop⟩ := hR α hα
  have h3 := key α hα hα0
  have h4 : cor β (ω i) ≠ 0 := fun h5 => by
    have h6 := congrArg (cor β) h3
    rw [map_zsmul, map_zsmul, h5, smul_eq_mul, smul_eq_mul, mul_zero] at h6
    exact (mul_ne_zero hα0 hβα) h6.symm
  exact hα0 (hprop _ _ (h3.symm.trans (key β hβ h4)))

end FourWeights
