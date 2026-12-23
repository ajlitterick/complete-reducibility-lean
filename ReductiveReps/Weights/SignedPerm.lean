/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.RootData.ClassicalRoots
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Powerset

/-!
# Orbits of signed permutations

* `exists_sp_eq`: two vectors with the same constant absolute value of the entries are conjugate under signed permutations.
* `exists_large_orbit`: a vector in `ℤ^r` with nonzero entries whose absolute values are not all equal has at least `r 2^r` images under signed permutations.
-/

namespace ClassicalRoots

variable {n : ℕ}

theorem exists_sp_eq {x y : Fin n → ℤ} {c : ℤ} (hx : ∀ i, |x i| = c) (hy : ∀ i, |y i| = c) : ∃ s : Fin n → ℤ, (∀ i, IsSign (s i)) ∧ sp s 1 x = y := by
  refine ⟨fun i => if y i = x i then 1 else -1, fun i => by beta_reduce; split_ifs <;> simp [IsSign], ?_⟩
  funext i
  have h1 := (hx i).trans (hy i).symm
  rcases abs_eq_abs.1 h1 with h | h
  · simp [sp, h]
  · by_cases h2 : y i = x i
    · simp [sp, h2]
    · change (if y i = x i then (1 : ℤ) else -1) * x i = y i
      rw [ite_eq_right h2]; omega

theorem le_choose {r j : ℕ} (h1 : 1 ≤ j) (h2 : j < r) : r ≤ r.choose j := by
  induction r generalizing j with
  | zero => omega
  | succ r ih =>
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [Nat.choose_succ_succ']
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · have h3 := ih hj (by omega)
      have h4 : 0 < r.choose (j + 1) := Nat.choose_pos (by omega)
      omega

theorem exists_large_orbit {x : Fin n → ℤ} (h0 : ∀ i, x i ≠ 0) {i j : Fin n} (hij : |x i| ≠ |x j|) :
    ∃ S : Finset (Fin n → ℤ), n * 2 ^ n ≤ S.card ∧ ∀ y ∈ S, ∃ (s : Fin n → ℤ) (σ : Equiv.Perm (Fin n)), (∀ i, IsSign (s i)) ∧ y = sp s σ x := by
  classical
  let K : Finset (Fin n) := Finset.univ.filter fun l => |x l| = |x i|
  have hK1 : 1 ≤ K.card := Finset.card_pos.2 ⟨i, by simp [K]⟩
  have hK2 : K.card < n := by
    have : K ⊂ Finset.univ := Finset.filter_ssubset.2 ⟨j, Finset.mem_univ _, fun h => hij h.symm⟩
    simpa using Finset.card_lt_card this
  -- a permutation which carries `K'` to `K`
  have hperm : ∀ K' : Finset (Fin n), ∃ σ : Equiv.Perm (Fin n), K'.card = K.card → ∀ l, σ l ∈ K ↔ l ∈ K' := fun K' => by
    by_cases h : K'.card = K.card
    · have e1 : K' ≃ K := Finset.equivOfCardEq h
      have e2 : {l // l ∉ K'} ≃ {l // l ∉ K} := Fintype.equivOfCardEq (by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe, h])
      refine ⟨(Equiv.sumCompl (· ∈ K')).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ K))), fun _ l => ?_⟩
      by_cases hl : l ∈ K'
      · simp [hl, Equiv.sumCompl_symm_apply_of_pos]
      · simp only [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hl, Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr, hl, iff_false]
        exact (e2 ⟨l, hl⟩).2
    · exact ⟨1, fun h' => absurd h' h⟩
  choose σ hσ using hperm
  let sg : Finset (Fin n) → Fin n → ℤ := fun T l => if l ∈ T then -1 else 1
  have hsg : ∀ T l, IsSign (sg T l) := fun T l => by simp only [sg]; split_ifs <;> simp [IsSign]
  let F : Finset (Fin n) × Finset (Fin n) → Fin n → ℤ := fun q => sp (sg q.2) (σ q.1) x
  refine ⟨((Finset.powersetCard K.card Finset.univ) ×ˢ (Finset.univ : Finset (Finset (Fin n)))).image F, ?_, fun y hy => ?_⟩
  · rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    · exact Nat.mul_le_mul_right _ (le_choose hK1 hK2)
    · rintro ⟨K1, T1⟩ h1 ⟨K2, T2⟩ h2 h12
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_powersetCard] at h1 h2
      have habs : ∀ (T K' : Finset (Fin n)) l, |sp (sg T) (σ K') x l| = |x (σ K' l)| := fun T K' l => by
        simp only [sp, abs_mul]
        rcases hsg T l with h | h <;> simp [h]
      have hmem : ∀ (T K' : Finset (Fin n)), K'.card = K.card → ∀ l, l ∈ K' ↔ |sp (sg T) (σ K') x l| = |x i| := fun T K' h l => by
        rw [habs, ← hσ K' h l]; simp [K]
      have h12' : sp (sg T1) (σ K1) x = sp (sg T2) (σ K2) x := h12
      have hKK : K1 = K2 := by
        ext l; rw [hmem T1 K1 h1.1.2, hmem T2 K2 h2.1.2, h12']
      subst hKK
      congr 1
      ext l
      have h3 := mul_right_cancel₀ (h0 _) (congrFun h12' l : sg T1 l * x (σ K1 l) = sg T2 l * x (σ K1 l))
      simp only [sg] at h3
      by_cases a : l ∈ T1 <;> by_cases c : l ∈ T2 <;> simp [a, c] at h3 ⊢
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨_, _, hsg q.2, rfl⟩

end ClassicalRoots
