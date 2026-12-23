/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.RootData.MaximalSubsystems

/-!
# Extended Dynkin diagrams, and heredity of bad and torsion primes

The extended Cartan matrix, and the proof that bad primes and torsion primes of a maximal closed subsystem are such primes for the root system.
-/

open Matrix Function Relation

namespace AlgebraicGeometry

namespace GroupScheme

universe u

/-! ### Extended Cartan Matrix and Heredity of Bad & Torsion Primes -/

section ExtendedDynkinHeredity

/-- The extended Cartan matrix `C̃_t` of a simple Dynkin type `t`, indexed by `Option (Fin t.rank)`
where `none` corresponds to `-θ` (the negative of the highest root) and `some i` to the simple
root `α_i`. -/
def SimpleDynkinType.extCartanMatrix (t : SimpleDynkinType) :
    Matrix (Option (Fin t.rank)) (Option (Fin t.rank)) ℤ :=
  Matrix.of fun u v =>
    match u, v with
    | none, none => 2
    | none, some j =>
        -(t.dualSymmetriser j : ℤ) * (t.cartanMatrix *ᵥ fun k => (t.highestCorootCoeff k : ℤ)) j
    | some i, none =>
        -(t.cartanMatrix *ᵥ fun k => (t.highestCorootCoeff k : ℤ)) i
    | some i, some j => t.cartanMatrix i j

/-- Graph degree of a vertex `v` in a generalised Cartan matrix `M`: number of `u ≠ v` with
`M v u ≠ 0`. -/
def cartanDeg {κ : Type*} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℤ) (v : κ) : ℕ :=
  (Finset.univ.filter fun u : κ => u ≠ v ∧ M v u ≠ 0).card

/-- Principal submatrices never increase vertex degrees. -/
lemma cartanDeg_submatrix_le {κ₁ κ₂ : Type*} [Fintype κ₁] [DecidableEq κ₁]
    [Fintype κ₂] [DecidableEq κ₂] (M : Matrix κ₂ κ₂ ℤ) {f : κ₁ → κ₂} (hf : Function.Injective f)
    (v : κ₁) : cartanDeg (M.submatrix f f) v ≤ cartanDeg M (f v) := by
  simp only [cartanDeg]
  have hsub : (Finset.univ.filter fun u : κ₁ => u ≠ v ∧ M (f v) (f u) ≠ 0).image f ⊆
      Finset.univ.filter fun u' : κ₂ => u' ≠ f v ∧ M (f v) u' ≠ 0 := by
    intro u' hu'
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hu' ⊢
    obtain ⟨u, ⟨huv, hne⟩, rfl⟩ := hu'
    exact ⟨hf.ne huv, hne⟩
  calc (Finset.univ.filter fun u : κ₁ => u ≠ v ∧ M.submatrix f f v u ≠ 0).card
      = ((Finset.univ.filter fun u : κ₁ => u ≠ v ∧ M (f v) (f u) ≠ 0).image f).card :=
        (Finset.card_image_of_injective _ hf).symm
    _ ≤ (Finset.univ.filter fun u' : κ₂ => u' ≠ f v ∧ M (f v) u' ≠ 0).card :=
        Finset.card_le_card hsub

/-- Upper bound on `cartanDeg` by listing all possible neighbours. -/
private lemma cartanDeg_le_card_of_subset {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ ℤ) (v : κ) (S : Finset κ)
    (h : ∀ u : κ, u ≠ v → M v u ≠ 0 → u ∈ S) : cartanDeg M v ≤ S.card := by
  refine Finset.card_le_card fun u hu => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
  exact h u hu.1 hu.2

/-- Explicit `C *ᵥ c^∨` for `A n` (`n ≥ 2`). -/
private lemma mulVec_highestCoroot_A {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (CartanMatrix.A n *ᵥ fun _ => (1 : ℤ)) i =
      if i.val = 0 ∨ i.val = n - 1 then 1 else 0 := by
  have hi := i.isLt
  simp only [Matrix.mulVec, dotProduct, mul_one]
  let S : Finset (Fin n) := Finset.univ.filter fun j => j = i ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val
  rw [← Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hj
    simp [CartanMatrix.A, Ne.symm hj.1, hj.2.1, hj.2.2]]
  by_cases hi0 : i.val = 0
  · have hS : S = {i, ⟨1, by omega⟩} := by
      ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (rfl | h | h); · exact Or.inl rfl
        · exact Or.inr (Fin.ext (by dsimp; omega))
        · omega
      · rintro (rfl | rfl); · exact Or.inl rfl
        · exact Or.inr (Or.inl (by dsimp; omega))
    have hne : i ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    rw [hS, Finset.sum_pair hne]
    simp [CartanMatrix.A, hi0, hne]
  · by_cases hin1 : i.val = n - 1
    · have hS : S = {i, ⟨n - 2, by omega⟩} := by
        ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro (rfl | h | h); · exact Or.inl rfl
          · omega
          · exact Or.inr (Fin.ext (by dsimp; omega))
        · rintro (rfl | rfl); · exact Or.inl rfl
          · exact Or.inr (Or.inr (by dsimp; omega))
      have hne : i ≠ ⟨n - 2, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      rw [hS, Finset.sum_pair hne]
      have h1 : n - 2 + 1 = i.val := by omega
      simp [CartanMatrix.A, hin1, hne, h1]
    · have hS : S = {i, ⟨i.val - 1, by omega⟩, ⟨i.val + 1, by omega⟩} := by
        ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro (rfl | h | h); · exact Or.inl rfl
          · exact Or.inr (Or.inr (Fin.ext (by dsimp; omega)))
          · exact Or.inr (Or.inl (Fin.ext (by dsimp; omega)))
        · rintro (rfl | rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (by dsimp; omega))
          · exact Or.inr (Or.inl rfl)
      have hne1 : i ≠ ⟨i.val - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hne2 : i ≠ ⟨i.val + 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hne12 : (⟨i.val - 1, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [hS, Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_pair hne12]
      have ha1 : i.val - 1 + 1 = i.val := by omega
      simp [CartanMatrix.A, hi0, hin1, hne1, hne2, ha1]

/-- Explicit `C *ᵥ c^∨` for `B n` (`n ≥ 3`). -/
private lemma mulVec_highestCoroot_B {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (CartanMatrix.B n *ᵥ fun k => ((SimpleDynkinType.B n).highestCorootCoeff k : ℤ)) i =
      if i.val = 1 then 1 else 0 := by
  have hi := i.isLt
  let c : Fin n → ℤ := fun k => ((SimpleDynkinType.B n).highestCorootCoeff k : ℤ)
  have hc_val : ∀ k : Fin n, c k = if k.val = 0 ∨ k.val = n - 1 then 1 else 2 := fun k => by
    dsimp [c, SimpleDynkinType.highestCorootCoeff]; split_ifs <;> rfl
  simp only [Matrix.mulVec, dotProduct]
  change ∑ j : Fin n, CartanMatrix.B n i j * c j = _
  let S : Finset (Fin n) := Finset.univ.filter fun j => j = i ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val
  rw [← Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hj
    simp [CartanMatrix.B, Ne.symm hj.1, hj.2.1, hj.2.2]]
  by_cases hi0 : i.val = 0
  · have hS : S = {i, ⟨1, by omega⟩} := by
      ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (rfl | h | h); · exact Or.inl rfl
        · exact Or.inr (Fin.ext (by dsimp; omega))
        · omega
      · rintro (rfl | rfl); · exact Or.inl rfl
        · exact Or.inr (Or.inl (by dsimp; omega))
    have hne : i ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    have h1n : (1 : ℕ) ≠ n - 1 := by omega
    rw [hS, Finset.sum_pair hne, hc_val, hc_val]
    simp [CartanMatrix.B, hi0, hne, h1n]
  · by_cases hin1 : i.val = n - 1
    · have hS : S = {i, ⟨n - 2, by omega⟩} := by
        ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro (rfl | h | h); · exact Or.inl rfl
          · omega
          · exact Or.inr (Fin.ext (by dsimp; omega))
        · rintro (rfl | rfl); · exact Or.inl rfl
          · exact Or.inr (Or.inr (by dsimp; omega))
      have hne : i ≠ ⟨n - 2, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have h1 : n - 2 + 1 = i.val := by omega
      have h2 : ¬ (i.val + 1 = n - 2) := by omega
      have h3 : n - 2 ≠ 0 := by omega
      have h4 : n - 2 ≠ n - 1 := by omega
      have h5 : i.val ≠ 1 := by omega
      have hne2 : n ≠ 2 := by omega
      rw [hS, Finset.sum_pair hne, hc_val, hc_val]
      simp [CartanMatrix.B, hin1, hne, h1, h3, h4, hne2]
    · have hS : S = {i, ⟨i.val - 1, by omega⟩, ⟨i.val + 1, by omega⟩} := by
        ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro (rfl | h | h); · exact Or.inl rfl
          · exact Or.inr (Or.inr (Fin.ext (by dsimp; omega)))
          · exact Or.inr (Or.inl (Fin.ext (by dsimp; omega)))
        · rintro (rfl | rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (by dsimp; omega))
          · exact Or.inr (Or.inl rfl)
      have hne1 : i ≠ ⟨i.val - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hne2 : i ≠ ⟨i.val + 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hne12 : (⟨i.val - 1, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [hS, Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_pair hne12,
        hc_val, hc_val, hc_val]
      have ha1 : i.val - 1 + 1 = i.val := by omega
      have ha2 : ¬ (i.val + 1 = i.val - 1) := by omega
      simp only [CartanMatrix.B, Matrix.of_apply, ↓reduceIte, hne1, hne2, ha1, ha2, hi0, hin1,
        or_self]
      by_cases hi1 : i.val = 1 <;> by_cases hin2 : i.val + 1 = n - 1
      · have h_1 : i.val - 1 = 0 := by omega
        have h_2 : ¬ (i.val + 1 = 0) := by omega
        rw [hi1] at hin2 h_1 h_2
        simp [hi1, hin2]
      · have h_1 : i.val - 1 = 0 := by omega
        have h_2 : ¬ (i.val + 1 = 0) := by omega
        rw [hi1] at hin2 h_1 h_2
        simp [hi1, hin2, h_2]
      · have h_1 : ¬ (i.val - 1 = 0) := by omega
        have h_2 : ¬ (i.val - 1 = n - 1) := by omega
        have h_3 : ¬ (i.val + 1 = 0) := by omega
        simp [hi1, hin2, h_1, h_2]
      · have h_1 : ¬ (i.val - 1 = 0) := by omega
        have h_2 : ¬ (i.val - 1 = n - 1) := by omega
        have h_3 : ¬ (i.val + 1 = 0) := by omega
        simp [hi1, hin2, h_1, h_2]

/-- Explicit `C *ᵥ c^∨` for `C n` (`n ≥ 3`). -/
private lemma mulVec_highestCoroot_C {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (CartanMatrix.C n *ᵥ fun _ => (1 : ℤ)) i = if i.val = 0 then 1 else 0 := by
  have hi := i.isLt
  simp only [Matrix.mulVec, dotProduct, mul_one]
  let S : Finset (Fin n) := Finset.univ.filter fun j => j = i ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val
  rw [← Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hj
    simp [CartanMatrix.C, Ne.symm hj.1, hj.2.1, hj.2.2]]
  by_cases hi0 : i.val = 0
  · have hS : S = {i, ⟨1, by omega⟩} := by
      ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (rfl | h | h); · exact Or.inl rfl
        · exact Or.inr (Fin.ext (by dsimp; omega))
        · omega
      · rintro (rfl | rfl); · exact Or.inl rfl
        · exact Or.inr (Or.inl (by dsimp; omega))
    have hne : i ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    rw [hS, Finset.sum_pair hne]
    simp [CartanMatrix.C, hi0, hne]
  · by_cases hin1 : i.val = n - 1
    · have hS : S = {i, ⟨n - 2, by omega⟩} := by
        ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro (rfl | h | h); · exact Or.inl rfl
          · omega
          · exact Or.inr (Fin.ext (by dsimp; omega))
        · rintro (rfl | rfl); · exact Or.inl rfl
          · exact Or.inr (Or.inr (by dsimp; omega))
      have hne : i ≠ ⟨n - 2, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have h1 : n - 2 + 1 = i.val := by omega
      have h2 : ¬ (n - 1 + 1 = n - 2) := by omega
      have h3 : n - 1 ≠ 0 := by omega
      rw [hS, Finset.sum_pair hne]
      simp [CartanMatrix.C, hin1, hne, h1, h2, h3]
    · have hS : S = {i, ⟨i.val - 1, by omega⟩, ⟨i.val + 1, by omega⟩} := by
        ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro (rfl | h | h); · exact Or.inl rfl
          · exact Or.inr (Or.inr (Fin.ext (by dsimp; omega)))
          · exact Or.inr (Or.inl (Fin.ext (by dsimp; omega)))
        · rintro (rfl | rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (by dsimp; omega))
          · exact Or.inr (Or.inl rfl)
      have hne1 : i ≠ ⟨i.val - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hne2 : i ≠ ⟨i.val + 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hne12 : (⟨i.val - 1, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [hS, Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_pair hne12]
      have ha1 : i.val - 1 + 1 = i.val := by omega
      have ha2 : ¬ (i.val + 1 = i.val - 1) := by omega
      simp [CartanMatrix.C, hi0, hin1, hne1, hne2, ha1, ha2]

/-- Explicit `C *ᵥ c^∨` for `D n` (`n ≥ 4`). -/
private lemma mulVec_highestCoroot_D {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    (CartanMatrix.DBourbaki n *ᵥ fun k => ((SimpleDynkinType.D n).highestCorootCoeff k : ℤ)) i =
      if i.val = 1 then 1 else 0 := by
  have hi := i.isLt
  have hnotle2 : ¬ n ≤ 2 := by omega
  let c : Fin n → ℤ := fun k => ((SimpleDynkinType.D n).highestCorootCoeff k : ℤ)
  have hc_val : ∀ k : Fin n, c k = if k.val = 0 ∨ k.val = n - 2 ∨ k.val = n - 1 then 1 else 2 := fun k => by
    dsimp [c, SimpleDynkinType.highestCorootCoeff]; split_ifs <;> rfl
  simp only [Matrix.mulVec, dotProduct]
  change ∑ j : Fin n, CartanMatrix.DBourbaki n i j * c j = _
  -- Compute row sum on the finite neighbourhood of `i`.
  let S : Finset (Fin n) := Finset.univ.filter fun j => CartanMatrix.DBourbaki n i j ≠ 0
  rw [← Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
    rw [hj, zero_mul]]
  have hD_adj : ∀ j : Fin n, CartanMatrix.DBourbaki n i j ≠ 0 ↔
      j = i ∨ (i.val + 1 = j.val ∧ j.val + 2 < n) ∨ (j.val + 1 = i.val ∧ i.val + 2 < n) ∨
      (i.val + 3 = n ∧ (j.val + 2 = n ∨ j.val + 1 = n)) ∨
      (j.val + 3 = n ∧ (i.val + 2 = n ∨ i.val + 1 = n)) := fun j => by
    simp only [CartanMatrix.DBourbaki, Matrix.of_apply, hnotle2, ↓reduceIte]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte]
      split_ifs <;> simp_all [Ne.symm hij]
  by_cases hi0 : i.val = 0
  · have hS : S = {i, ⟨1, by omega⟩} := by
      ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hD_adj,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
        · exact Or.inl rfl
        · exact Or.inr (Fin.ext (by dsimp; omega))
        · omega
        · omega
        · omega
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)
    have hne : i ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    rw [hS, Finset.sum_pair hne, hc_val, hc_val]
    have h1a : ¬ (1 = n - 2 ∨ 1 = n - 1) := by omega
    have h1b : (i.val + 1 = 1 ∧ 1 + 2 < n) := ⟨by omega, by omega⟩
    simp [CartanMatrix.DBourbaki, hnotle2, hi0, hne, h1a, h1b]
  · by_cases hin1 : i.val = n - 1
    · have hS : S = {i, ⟨n - 3, by omega⟩} := by
        ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hD_adj,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
          · exact Or.inl rfl
          · omega
          · omega
          · omega
          · exact Or.inr (Fin.ext (by dsimp; omega))
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by dsimp; omega, Or.inr (by omega)⟩)))
      have hne : i ≠ ⟨n - 3, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      rw [hS, Finset.sum_pair hne, hc_val, hc_val]
      have ha : ¬ (n - 3 = 0 ∨ n - 3 = n - 2 ∨ n - 3 = n - 1) := by omega
      have hb : n - 3 + 3 = n ∧ (n - 1 + 2 = n ∨ n - 1 + 1 = n) := ⟨by omega, Or.inr (by omega)⟩
      have hc : ¬ (n - 1 + 1 = n - 3 ∧ n - 3 + 2 < n) := by omega
      have hd : ¬ (n - 3 + 1 = n - 1 ∧ n - 1 + 2 < n) := by omega
      have he : ¬ (n - 1 + 3 = n ∧ (n - 3 + 2 = n ∨ n - 3 + 1 = n)) := by omega
      have hf : n ≠ 2 := by omega
      simp [CartanMatrix.DBourbaki, hnotle2, hin1, hne, ha, hb, hc, hd, he, hf]
    · by_cases hin2 : i.val = n - 2
      · have hS : S = {i, ⟨n - 3, by omega⟩} := by
          ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hD_adj,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
            · exact Or.inl rfl
            · omega
            · omega
            · omega
            · exact Or.inr (Fin.ext (by dsimp; omega))
          · rintro (rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by dsimp; omega, Or.inl (by omega)⟩)))
        have hne : i ≠ ⟨n - 3, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        rw [hS, Finset.sum_pair hne, hc_val, hc_val]
        have ha : ¬ (n - 3 = 0 ∨ n - 3 = n - 2 ∨ n - 3 = n - 1) := by omega
        have hb : n - 3 + 3 = n ∧ (n - 2 + 2 = n ∨ n - 2 + 1 = n) := ⟨by omega, Or.inl (by omega)⟩
        have hc : ¬ (n - 2 + 1 = n - 3 ∧ n - 3 + 2 < n) := by omega
        have hd : ¬ (n - 3 + 1 = n - 2 ∧ n - 2 + 2 < n) := by omega
        have he : ¬ (n - 2 + 3 = n ∧ (n - 3 + 2 = n ∨ n - 3 + 1 = n)) := by omega
        have hf : n - 2 ≠ 1 := by omega
        simp [CartanMatrix.DBourbaki, hnotle2, hin2, hne, ha, hb, hc, hd, he, hf]
      · by_cases hin3 : i.val = n - 3
        · have hS : S = {i, ⟨i.val - 1, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} := by
            ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hD_adj,
              Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (rfl | ⟨h, h2⟩ | ⟨h, _⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩)
              · exact Or.inl rfl
              · omega
              · exact Or.inr (Or.inl (Fin.ext (by dsimp; omega)))
              · exact Or.inr (Or.inr (Or.inl (Fin.ext (by dsimp; omega))))
              · exact Or.inr (Or.inr (Or.inr (Fin.ext (by dsimp; omega))))
              · omega
              · omega
            · rintro (rfl | rfl | rfl | rfl)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, by omega⟩))
              · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, Or.inl (by dsimp; omega)⟩)))
              · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, Or.inr (by dsimp; omega)⟩)))
          have hne01 : i ≠ ⟨i.val - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hne02 : i ≠ ⟨n - 2, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hne03 : i ≠ ⟨n - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hne12 : (⟨i.val - 1, by omega⟩ : Fin n) ≠ ⟨n - 2, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hne13 : (⟨i.val - 1, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hne23 : (⟨n - 2, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          rw [hS, Finset.sum_insert (by simp [hne01, hne02, hne03]),
            Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_pair hne23,
            hc_val, hc_val, hc_val, hc_val]
          have hDi : CartanMatrix.DBourbaki n i i = 2 := by simp [CartanMatrix.DBourbaki]
          have hDm : CartanMatrix.DBourbaki n i ⟨i.val - 1, by omega⟩ = -1 := by
            have ha : ¬ (i.val + 1 = i.val - 1 ∧ i.val - 1 + 2 < n) := by omega
            have hb : i.val - 1 + 1 = i.val ∧ i.val + 2 < n := ⟨by omega, by omega⟩
            simp [CartanMatrix.DBourbaki, hnotle2, hne01, ha, hb]
          have hDn2 : CartanMatrix.DBourbaki n i ⟨n - 2, by omega⟩ = -1 := by
            have ha : ¬ (i.val + 1 = n - 2 ∧ n - 2 + 2 < n) := by omega
            have hb : ¬ (n - 2 + 1 = i.val ∧ i.val + 2 < n) := by omega
            have hc : i.val + 3 = n ∧ (n - 2 + 2 = n ∨ n - 2 + 1 = n) := ⟨by omega, Or.inl (by omega)⟩
            simp [CartanMatrix.DBourbaki, hnotle2, hne02, ha, hb, hc]
          have hDn1 : CartanMatrix.DBourbaki n i ⟨n - 1, by omega⟩ = -1 := by
            have ha : ¬ (i.val + 1 = n - 1 ∧ n - 1 + 2 < n) := by omega
            have hb : ¬ (n - 1 + 1 = i.val ∧ i.val + 2 < n) := by omega
            have hc : i.val + 3 = n ∧ (n - 1 + 2 = n ∨ n - 1 + 1 = n) := ⟨by omega, Or.inr (by omega)⟩
            simp [CartanMatrix.DBourbaki, hnotle2, hne03, ha, hb, hc]
          rw [hDi, hDm, hDn2, hDn1]
          have hci : ¬ (i.val = 0 ∨ i.val = n - 2 ∨ i.val = n - 1) := by omega
          by_cases hi1 : i.val = 1
          · have h1_not : ¬ (1 = n - 2 ∨ 1 = n - 1) := by omega
            simp [hi1, h1_not]
          · have hm0 : ¬ (i.val - 1 = 0 ∨ i.val - 1 = n - 2 ∨ i.val - 1 = n - 1) := by omega
            simp [hci, hm0, hi1]
        · -- Generic interior vertex `1 ≤ i ≤ n - 4`.
          have hS : S = {i, ⟨i.val - 1, by omega⟩, ⟨i.val + 1, by omega⟩} := by
            ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hD_adj,
              Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (rfl | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h | h⟩)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr (Fin.ext (by dsimp; omega)))
              · exact Or.inr (Or.inl (Fin.ext (by dsimp; omega)))
              · omega
              · omega
              · omega
            · rintro (rfl | rfl | rfl)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, by omega⟩))
              · exact Or.inr (Or.inl ⟨rfl, by dsimp; omega⟩)
          have hne01 : i ≠ ⟨i.val - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hne02 : i ≠ ⟨i.val + 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hne12 : (⟨i.val - 1, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          rw [hS, Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_pair hne12,
            hc_val, hc_val, hc_val]
          have hDi : CartanMatrix.DBourbaki n i i = 2 := by simp [CartanMatrix.DBourbaki]
          have hDm : CartanMatrix.DBourbaki n i ⟨i.val - 1, by omega⟩ = -1 := by
            have ha : ¬ (i.val + 1 = i.val - 1 ∧ i.val - 1 + 2 < n) := by omega
            have hb : i.val - 1 + 1 = i.val ∧ i.val + 2 < n := ⟨by omega, by omega⟩
            simp [CartanMatrix.DBourbaki, hnotle2, hne01, ha, hb]
          have hDp : CartanMatrix.DBourbaki n i ⟨i.val + 1, by omega⟩ = -1 := by
            have ha : i.val + 1 = i.val + 1 ∧ i.val + 1 + 2 < n := ⟨rfl, by omega⟩
            simp [CartanMatrix.DBourbaki, hnotle2, hne02, ha]
          rw [hDi, hDm, hDp]
          have hci : ¬ (i.val = 0 ∨ i.val = n - 2 ∨ i.val = n - 1) := by omega
          have hcp : ¬ (i.val + 1 = n - 2 ∨ i.val + 1 = n - 1) := by omega
          by_cases hi1 : i.val = 1
          · have h1_not : ¬ (1 = n - 2 ∨ 1 = n - 1) := by omega
            have h2_not : ¬ (2 = n - 2 ∨ 2 = n - 1) := by omega
            simp [hi1, h1_not, h2_not]
          · have hm0 : ¬ (i.val - 1 = 0 ∨ i.val - 1 = n - 2 ∨ i.val - 1 = n - 1) := by omega
            simp [hci, hcp, hm0, hi1]

private lemma SimpleDynkinType.isBadPrime_mem_235 (s : SimpleDynkinType) (p : ℕ)
    (hp : s.IsBadPrime p) : p = 2 ∨ p = 3 ∨ p = 5 := by
  cases s <;> simp [SimpleDynkinType.IsBadPrime] at hp <;> tauto

private lemma SimpleDynkinType.isTorsionPrime_mem_235 (s : SimpleDynkinType) (p : ℕ)
    (hp : s.IsTorsionPrime p) : p = 2 ∨ p = 3 ∨ p = 5 := by
  cases s <;> simp [SimpleDynkinType.IsTorsionPrime] at hp <;> tauto

private lemma SimpleDynkinType.isBadPrime_mem_23_of_ne_E8 (s : SimpleDynkinType) (hne : s ≠ .E8)
    (p : ℕ) (hp : s.IsBadPrime p) : p = 2 ∨ p = 3 := by
  cases s with
  | E8 => exact absurd rfl hne
  | _ => simp [SimpleDynkinType.IsBadPrime] at hp <;> tauto

private lemma SimpleDynkinType.isTorsionPrime_mem_23_of_ne_E8 (s : SimpleDynkinType) (hne : s ≠ .E8)
    (p : ℕ) (hp : s.IsTorsionPrime p) : p = 2 ∨ p = 3 := by
  cases s with
  | E8 => exact absurd rfl hne
  | _ => simp [SimpleDynkinType.IsTorsionPrime] at hp <;> tauto

private lemma extCartanMatrix_A_none_some {n : ℕ} (hn : 2 ≤ n)
    (j : Fin (SimpleDynkinType.A n).rank) :
    (SimpleDynkinType.A n).extCartanMatrix none (some j) =
      if j.val = 0 ∨ j.val = n - 1 then -1 else 0 := by
  change -((1 : ℕ) : ℤ) * (CartanMatrix.A n *ᵥ fun _ => (1 : ℤ)) j = _
  rw [mulVec_highestCoroot_A hn j]
  split_ifs <;> norm_num

private lemma extCartanMatrix_A_some_none {n : ℕ} (hn : 2 ≤ n)
    (i : Fin (SimpleDynkinType.A n).rank) :
    (SimpleDynkinType.A n).extCartanMatrix (some i) none =
      if i.val = 0 ∨ i.val = n - 1 then -1 else 0 := by
  change -(CartanMatrix.A n *ᵥ fun _ => (1 : ℤ)) i = _
  rw [mulVec_highestCoroot_A hn i]
  split_ifs <;> norm_num

private lemma extCartanMatrix_A_some_some (n : ℕ)
    (i j : Fin (SimpleDynkinType.A n).rank) :
    (SimpleDynkinType.A n).extCartanMatrix (some i) (some j) =
      if i = j then 2 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0 := by
  let i' : Fin n := i
  let j' : Fin n := j
  change CartanMatrix.A n i' j' = _
  simp only [CartanMatrix.A, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left (rfl : i' = j'), ite_eq_left rfl]
  · have hij' : i' ≠ j' := hij
    simp only [hij, hij', ↓reduceIte]; rfl

private lemma extCartanMatrix_B2_ne_neg3
    (u v : Option (Fin (SimpleDynkinType.B 2).rank)) (huv : u ≠ v) :
    (SimpleDynkinType.B 2).extCartanMatrix u v ≠ -3 := by
  cases u with
  | none =>
    cases v with
    | none => exact absurd rfl huv
    | some j =>
      change -(((SimpleDynkinType.B 2).dualSymmetriser j : ℤ)) *
        (CartanMatrix.B 2 *ᵥ fun k => ((SimpleDynkinType.B 2).highestCorootCoeff k : ℤ)) j ≠ -3
      fin_cases j <;> decide
  | some i =>
    cases v with
    | none =>
      change -(CartanMatrix.B 2 *ᵥ fun k => ((SimpleDynkinType.B 2).highestCorootCoeff k : ℤ)) i ≠ -3
      fin_cases i <;> decide
    | some j =>
      change CartanMatrix.B 2 i j ≠ -3
      fin_cases i <;> fin_cases j <;> decide

private lemma extCartanMatrix_B_none_some {n : ℕ} (hn : 3 ≤ n)
    (j : Fin (SimpleDynkinType.B n).rank) :
    (SimpleDynkinType.B n).extCartanMatrix none (some j) =
      if j.val = 1 then -1 else 0 := by
  change -(((SimpleDynkinType.B n).dualSymmetriser j : ℤ)) *
    (CartanMatrix.B n *ᵥ fun k => ((SimpleDynkinType.B n).highestCorootCoeff k : ℤ)) j = _
  rw [mulVec_highestCoroot_B hn j]
  dsimp only [SimpleDynkinType.dualSymmetriser]
  by_cases hj1 : j.val = 1
  · have h1n : (1 : ℕ) ≠ n - 1 := by omega
    simp [hj1, h1n]
  · simp [hj1]

private lemma extCartanMatrix_B_some_none {n : ℕ} (hn : 3 ≤ n)
    (i : Fin (SimpleDynkinType.B n).rank) :
    (SimpleDynkinType.B n).extCartanMatrix (some i) none =
      if i.val = 1 then -1 else 0 := by
  change -(CartanMatrix.B n *ᵥ fun k => ((SimpleDynkinType.B n).highestCorootCoeff k : ℤ)) i = _
  rw [mulVec_highestCoroot_B hn i]
  split_ifs <;> norm_num

private lemma extCartanMatrix_B_some_some (n : ℕ)
    (i j : Fin (SimpleDynkinType.B n).rank) :
    (SimpleDynkinType.B n).extCartanMatrix (some i) (some j) =
      if i = j then 2
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then
        (if j.val = n - 1 then -2 else -1)
      else 0 := by
  let i' : Fin n := i
  let j' : Fin n := j
  change CartanMatrix.B n i' j' = _
  have hi : i'.val < n := i'.isLt
  have hj : j'.val < n := j'.isLt
  simp only [CartanMatrix.B, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left (rfl : i' = j'), ite_eq_left rfl]
  · have hij' : i' ≠ j' := hij
    simp only [hij, hij', ↓reduceIte]
    change (if i'.val + 1 = j'.val then if j'.val = n - 1 then (-2 : ℤ) else -1
        else if j'.val + 1 = i'.val then -1 else 0) =
      if i'.val + 1 = j'.val ∨ j'.val + 1 = i'.val then
        (if j'.val = n - 1 then -2 else -1)
      else 0
    split_ifs <;> first | rfl | omega

private lemma extCartanMatrix_C_none_some {n : ℕ} (hn : 3 ≤ n)
    (j : Fin (SimpleDynkinType.C n).rank) :
    (SimpleDynkinType.C n).extCartanMatrix none (some j) =
      if j.val = 0 then -2 else 0 := by
  change -(((SimpleDynkinType.C n).dualSymmetriser j : ℤ)) *
    (CartanMatrix.C n *ᵥ fun _ => (1 : ℤ)) j = _
  rw [mulVec_highestCoroot_C hn j]
  dsimp only [SimpleDynkinType.dualSymmetriser]
  by_cases hj0 : j.val = 0
  · have h0n : (0 : ℕ) ≠ n - 1 := by omega
    simp [hj0, h0n]
  · simp [hj0]

private lemma extCartanMatrix_C_some_none {n : ℕ} (hn : 3 ≤ n)
    (i : Fin (SimpleDynkinType.C n).rank) :
    (SimpleDynkinType.C n).extCartanMatrix (some i) none =
      if i.val = 0 then -1 else 0 := by
  change -(CartanMatrix.C n *ᵥ fun _ => (1 : ℤ)) i = _
  rw [mulVec_highestCoroot_C hn i]
  split_ifs <;> norm_num

private lemma extCartanMatrix_C_some_some (n : ℕ)
    (i j : Fin (SimpleDynkinType.C n).rank) :
    (SimpleDynkinType.C n).extCartanMatrix (some i) (some j) =
      if i = j then 2
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then
        (if i.val = n - 1 then -2 else -1)
      else 0 := by
  let i' : Fin n := i
  let j' : Fin n := j
  change CartanMatrix.C n i' j' = _
  have hi : i'.val < n := i'.isLt
  have hj : j'.val < n := j'.isLt
  simp only [CartanMatrix.C, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left (rfl : i' = j'), ite_eq_left rfl]
  · have hij' : i' ≠ j' := hij
    simp only [hij, hij', ↓reduceIte]
    change (if i'.val + 1 = j'.val then (-1 : ℤ)
        else if j'.val + 1 = i'.val then if i'.val = n - 1 then -2 else -1 else 0) =
      if i'.val + 1 = j'.val ∨ j'.val + 1 = i'.val then
        (if i'.val = n - 1 then -2 else -1)
      else 0
    split_ifs <;> first | rfl | omega

private lemma extCartanMatrix_D_none_some {n : ℕ} (hn : 4 ≤ n)
    (j : Fin (SimpleDynkinType.D n).rank) :
    (SimpleDynkinType.D n).extCartanMatrix none (some j) =
      if j.val = 1 then -1 else 0 := by
  change -((1 : ℕ) : ℤ) *
    (CartanMatrix.DBourbaki n *ᵥ fun k => ((SimpleDynkinType.D n).highestCorootCoeff k : ℤ)) j = _
  rw [mulVec_highestCoroot_D hn j]
  split_ifs <;> norm_num

private lemma extCartanMatrix_D_some_none {n : ℕ} (hn : 4 ≤ n)
    (i : Fin (SimpleDynkinType.D n).rank) :
    (SimpleDynkinType.D n).extCartanMatrix (some i) none =
      if i.val = 1 then -1 else 0 := by
  change -(CartanMatrix.DBourbaki n *ᵥ fun k => ((SimpleDynkinType.D n).highestCorootCoeff k : ℤ)) i = _
  rw [mulVec_highestCoroot_D hn i]
  split_ifs <;> norm_num

private lemma extCartanMatrix_D_some_some {n : ℕ} (hn : 4 ≤ n)
    (i j : Fin (SimpleDynkinType.D n).rank) :
    (SimpleDynkinType.D n).extCartanMatrix (some i) (some j) =
      if i = j then 2
      else if (i.val + 1 = j.val ∧ j.val + 2 < n) ∨
              (j.val + 1 = i.val ∧ i.val + 2 < n) ∨
              (i.val + 3 = n ∧ (j.val + 2 = n ∨ j.val + 1 = n)) ∨
              (j.val + 3 = n ∧ (i.val + 2 = n ∨ i.val + 1 = n)) then -1
      else 0 := by
  let i' : Fin n := i
  let j' : Fin n := j
  change CartanMatrix.DBourbaki n i' j' = _
  have hnot2 : ¬ n ≤ 2 := by omega
  simp only [CartanMatrix.DBourbaki, Matrix.of_apply, hnot2, ↓reduceIte]
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left (rfl : i' = j'), ite_eq_left rfl]
  · have hij' : i' ≠ j' := hij
    simp only [hij, hij', ↓reduceIte]
    change (if i'.val + 1 = j'.val ∧ j'.val + 2 < n then (-1 : ℤ)
        else if j'.val + 1 = i'.val ∧ i'.val + 2 < n then -1
        else if i'.val + 3 = n ∧ (j'.val + 2 = n ∨ j'.val + 1 = n) then -1
        else if j'.val + 3 = n ∧ (i'.val + 2 = n ∨ i'.val + 1 = n) then -1 else 0) =
      if (i'.val + 1 = j'.val ∧ j'.val + 2 < n) ∨
         (j'.val + 1 = i'.val ∧ i'.val + 2 < n) ∨
         (i'.val + 3 = n ∧ (j'.val + 2 = n ∨ j'.val + 1 = n)) ∨
         (j'.val + 3 = n ∧ (i'.val + 2 = n ∨ i'.val + 1 = n)) then -1
      else 0
    split_ifs <;> first | rfl | tauto

set_option maxHeartbeats 400000 in
-- The proof is long and does not elaborate within the default limit.
/-- **Heredity of bad primes and torsion primes** under proper principal submatrices of extended
Cartan matrices `t.extCartanMatrix`.
If `s, t` are canonical `SimpleDynkinType`s and `s.cartanMatrix` embeds as a principal submatrix
of `t.extCartanMatrix` omitting at least one vertex, then:
1. `∀ p, s.IsBadPrime p → t.IsBadPrime p`
2. `∀ p, s.IsTorsionPrime p → t.IsTorsionPrime p`. -/
theorem heredity_of_extCartan_submatrix {s t : SimpleDynkinType}
    (hs : s.IsCanonical) (ht : t.IsCanonical)
    {f : Fin s.rank → Option (Fin t.rank)} (hf_inj : Function.Injective f)
    (hf_proper : ∃ x : Option (Fin t.rank), x ∉ Set.range f)
    (hmat : t.extCartanMatrix.submatrix f f = s.cartanMatrix) :
    (∀ p, s.IsBadPrime p → t.IsBadPrime p) ∧ (∀ p, s.IsTorsionPrime p → t.IsTorsionPrime p) := by
  -- Rank bound: `s.rank ≤ t.rank` (since `f` omits an element of `Option (Fin t.rank)`, card `t.rank + 1`).
  have hrank_le : s.rank ≤ t.rank := by
    obtain ⟨x₀, hx₀⟩ := hf_proper
    have hlt : (Finset.univ.image f).card < (Finset.univ : Finset (Option (Fin t.rank))).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq =>
        hx₀ (by
          have : x₀ ∈ Finset.univ.image f := by rw [heq]; exact Finset.mem_univ _
          simpa using this)⟩)
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin,
      Finset.card_univ, Fintype.card_option, Fintype.card_fin] at hlt
    omega
  -- Helper: entry transfer from `s.cartanMatrix` to `t.extCartanMatrix`.
  have hentry : ∀ a b : Fin s.rank, t.extCartanMatrix (f a) (f b) = s.cartanMatrix a b := fun a b =>
    congrFun (congrFun hmat a) b
  -- Helper: degree transfer `cartanDeg s.cartanMatrix a ≤ cartanDeg t.extCartanMatrix (f a)`.
  have hdeg_le : ∀ a : Fin s.rank, cartanDeg s.cartanMatrix a ≤ cartanDeg t.extCartanMatrix (f a) := fun a => by
    rw [← hmat]; exact cartanDeg_submatrix_le t.extCartanMatrix hf_inj a
  -- Elementary witnesses for `s` ruling out bad/torsion types.
  have hwitness_G2 : s = .G2 → ∃ a b : Fin s.rank, a ≠ b ∧ s.cartanMatrix a b = -3 := by
    rintro rfl; exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, by decide⟩
  have hwitness_F4 : s = .F4 → ∃ a b : Fin s.rank, a ≠ b ∧ s.cartanMatrix a b = -2 ∧
      2 ≤ cartanDeg s.cartanMatrix a ∧ 2 ≤ cartanDeg s.cartanMatrix b := by
    rintro rfl
    exact ⟨⟨1, by decide⟩, ⟨2, by decide⟩, by decide, by decide, by decide, by decide⟩
  have hwitness_B_ge3 : ∀ m, 3 ≤ m → s = .B m →
      ∃ a b : Fin s.rank, a ≠ b ∧ s.cartanMatrix a b = -2 ∧ 2 ≤ cartanDeg s.cartanMatrix a := by
    rintro m hm rfl
    refine ⟨⟨m - 2, by dsimp [SimpleDynkinType.rank]; omega⟩,
      ⟨m - 1, by dsimp [SimpleDynkinType.rank]; omega⟩,
      fun h => by have := congrArg Fin.val h; dsimp at this; omega, ?_, ?_⟩
    · change CartanMatrix.B m ⟨m - 2, by omega⟩ ⟨m - 1, by omega⟩ = -2
      have h1 : ¬ ((⟨m - 2, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩) := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have h2 : m - 2 + 1 = m - 1 := by omega
      simp [CartanMatrix.B, Matrix.of_apply, h1, h2]
    · -- Neighbors of `m - 2` include `m - 3` and `m - 1`.
      let u1 : Fin m := ⟨m - 3, by omega⟩
      let u2 : Fin m := ⟨m - 1, by omega⟩
      let v0 : Fin m := ⟨m - 2, by omega⟩
      have hne12 : u1 ≠ u2 := fun h => by have := congrArg Fin.val h; dsimp [u1, u2] at this; omega
      have hsub : ({u1, u2} : Finset (Fin m)) ⊆
          Finset.univ.filter fun u : Fin m =>
            u ≠ v0 ∧ CartanMatrix.B m v0 u ≠ 0 := by
        intro u hu
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · refine ⟨fun h => by have := congrArg Fin.val h; dsimp [u1, v0] at this; omega, ?_⟩
          have h1 : ¬ (v0 = u1) := fun h => by
            have := congrArg Fin.val h; dsimp [u1, v0] at this; omega
          have h2 : ¬ (m - 2 + 1 = m - 3) := by omega
          have h3 : m - 3 + 1 = m - 2 := by omega
          simp [CartanMatrix.B, Matrix.of_apply, u1, v0, h1, h2, h3]
        · refine ⟨fun h => by have := congrArg Fin.val h; dsimp [u2, v0] at this; omega, ?_⟩
          have h1 : ¬ (v0 = u2) := fun h => by
            have := congrArg Fin.val h; dsimp [u2, v0] at this; omega
          have h2 : m - 2 + 1 = m - 1 := by omega
          simp [CartanMatrix.B, Matrix.of_apply, u2, v0, h1, h2]
      calc 2 = ({u1, u2} : Finset (Fin m)).card := (Finset.card_pair hne12).symm
        _ ≤ _ := Finset.card_le_card hsub
  have hwitness_BC : ∀ m, (2 ≤ m ∧ s = .B m) ∨ (3 ≤ m ∧ s = .C m) →
      ∃ a b : Fin s.rank, a ≠ b ∧ s.cartanMatrix a b = -2 := by
    rintro m (⟨hm, rfl⟩ | ⟨hm, rfl⟩)
    · refine ⟨⟨m - 2, by dsimp [SimpleDynkinType.rank]; omega⟩,
        ⟨m - 1, by dsimp [SimpleDynkinType.rank]; omega⟩,
        fun h => by have := congrArg Fin.val h; dsimp at this; omega, ?_⟩
      change CartanMatrix.B m ⟨m - 2, by omega⟩ ⟨m - 1, by omega⟩ = -2
      have h1 : ¬ ((⟨m - 2, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩) := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have h2 : m - 2 + 1 = m - 1 := by omega
      simp [CartanMatrix.B, Matrix.of_apply, h1, h2]
    · refine ⟨⟨m - 1, by dsimp [SimpleDynkinType.rank]; omega⟩,
        ⟨m - 2, by dsimp [SimpleDynkinType.rank]; omega⟩,
        fun h => by have := congrArg Fin.val h; dsimp at this; omega, ?_⟩
      change CartanMatrix.C m ⟨m - 1, by omega⟩ ⟨m - 2, by omega⟩ = -2
      have h1 : ¬ ((⟨m - 1, by omega⟩ : Fin m) = ⟨m - 2, by omega⟩) := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have h2 : ¬ (m - 1 + 1 = m - 2) := by omega
      have h3 : m - 2 + 1 = m - 1 := by omega
      simp [CartanMatrix.C, Matrix.of_apply, h1, h2, h3]
  have hwitness_D : ∀ m, 4 ≤ m → s = .D m → ∃ v : Fin s.rank, 3 ≤ cartanDeg s.cartanMatrix v := by
    rintro m hm rfl
    refine ⟨⟨m - 3, by dsimp [SimpleDynkinType.rank]; omega⟩, ?_⟩
    let u1 : Fin m := ⟨m - 4, by omega⟩
    let u2 : Fin m := ⟨m - 2, by omega⟩
    let u3 : Fin m := ⟨m - 1, by omega⟩
    let v0 : Fin m := ⟨m - 3, by omega⟩
    have h12 : u1 ≠ u2 := fun h => by have := congrArg Fin.val h; dsimp [u1, u2] at this; omega
    have h13 : u1 ≠ u3 := fun h => by have := congrArg Fin.val h; dsimp [u1, u3] at this; omega
    have h23 : u2 ≠ u3 := fun h => by have := congrArg Fin.val h; dsimp [u2, u3] at this; omega
    have hnot2 : ¬ m ≤ 2 := by omega
    have hsub : ({u1, u2, u3} : Finset (Fin m)) ⊆
        Finset.univ.filter fun u : Fin m =>
          u ≠ v0 ∧ CartanMatrix.DBourbaki m v0 u ≠ 0 := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        CartanMatrix.DBourbaki, Matrix.of_apply, hnot2, ↓reduceIte]
      rcases hu with rfl | rfl | rfl
      · refine ⟨fun h => by have := congrArg Fin.val h; dsimp [u1, v0] at this; omega, ?_⟩
        have ha : ¬ (v0 = u1) := fun h => by have := congrArg Fin.val h; dsimp [u1, v0] at this; omega
        have hb : ¬ (m - 3 + 1 = m - 4 ∧ m - 4 + 2 < m) := by omega
        have hc : m - 4 + 1 = m - 3 ∧ m - 3 + 2 < m := ⟨by omega, by omega⟩
        simp [u1, v0, ha, hb, hc]
      · refine ⟨fun h => by have := congrArg Fin.val h; dsimp [u2, v0] at this; omega, ?_⟩
        have ha : ¬ (v0 = u2) := fun h => by have := congrArg Fin.val h; dsimp [u2, v0] at this; omega
        have hb : ¬ (m - 3 + 1 = m - 2 ∧ m - 2 + 2 < m) := by omega
        have hc : ¬ (m - 2 + 1 = m - 3 ∧ m - 3 + 2 < m) := by omega
        have hd : m - 3 + 3 = m ∧ (m - 2 + 2 = m ∨ m - 2 + 1 = m) := ⟨by omega, Or.inl (by omega)⟩
        simp [u2, v0, ha, hb, hc, hd]
      · refine ⟨fun h => by have := congrArg Fin.val h; dsimp [u3, v0] at this; omega, ?_⟩
        have ha : ¬ (v0 = u3) := fun h => by have := congrArg Fin.val h; dsimp [u3, v0] at this; omega
        have hb : ¬ (m - 3 + 1 = m - 1 ∧ m - 1 + 2 < m) := by omega
        have hc : ¬ (m - 1 + 1 = m - 3 ∧ m - 3 + 2 < m) := by omega
        have hd : m - 3 + 3 = m ∧ (m - 1 + 2 = m ∨ m - 1 + 1 = m) := ⟨by omega, Or.inr (by omega)⟩
        simp [u3, v0, ha, hb, hc, hd]
    have hcard3 : ({u1, u2, u3} : Finset (Fin m)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
    calc 3 = ({u1, u2, u3} : Finset (Fin m)).card := hcard3.symm
      _ ≤ _ := Finset.card_le_card hsub
  have hwitness_E : s = .E6 ∨ s = .E7 ∨ s = .E8 →
      ∃ v w₁ w₂ : Fin s.rank, w₁ ≠ w₂ ∧ w₁ ≠ v ∧ w₂ ≠ v ∧
        s.cartanMatrix v w₁ ≠ 0 ∧ s.cartanMatrix v w₂ ≠ 0 ∧
        3 ≤ cartanDeg s.cartanMatrix v ∧
        2 ≤ cartanDeg s.cartanMatrix w₁ ∧ 2 ≤ cartanDeg s.cartanMatrix w₂ := by
    rintro (rfl | rfl | rfl)
    · exact ⟨⟨3, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩,
        by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨⟨3, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩,
        by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨⟨3, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩,
        by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  -- Universal prime bounds on any canonical `s`:
  have hall_bad_sub : ∀ p, s.IsBadPrime p → p = 2 ∨ p = 3 ∨ p = 5 :=
    SimpleDynkinType.isBadPrime_mem_235 s
  have hall_tor_sub : ∀ p, s.IsTorsionPrime p → p = 2 ∨ p = 3 ∨ p = 5 :=
    SimpleDynkinType.isTorsionPrime_mem_235 s
  have hneE8_sub : s ≠ .E8 →
      (∀ p, s.IsBadPrime p → p = 2 ∨ p = 3) ∧ (∀ p, s.IsTorsionPrime p → p = 2 ∨ p = 3) :=
    fun hne => ⟨SimpleDynkinType.isBadPrime_mem_23_of_ne_E8 s hne,
      SimpleDynkinType.isTorsionPrime_mem_23_of_ne_E8 s hne⟩
  -- Now case-split on `t`.
  cases t with
  | E8 =>
    exact ⟨fun p hp => by simp [SimpleDynkinType.IsBadPrime]; exact hall_bad_sub p hp,
      fun p hp => by simp [SimpleDynkinType.IsTorsionPrime]; exact hall_tor_sub p hp⟩
  | E7 =>
    have hne : s ≠ .E8 := fun h => by subst h; simp [SimpleDynkinType.rank] at hrank_le
    exact ⟨fun p hp => by simp [SimpleDynkinType.IsBadPrime]; exact (hneE8_sub hne).1 p hp,
      fun p hp => by simp [SimpleDynkinType.IsTorsionPrime]; exact (hneE8_sub hne).2 p hp⟩
  | E6 =>
    have hne : s ≠ .E8 := fun h => by subst h; simp [SimpleDynkinType.rank] at hrank_le
    exact ⟨fun p hp => by simp [SimpleDynkinType.IsBadPrime]; exact (hneE8_sub hne).1 p hp,
      fun p hp => by simp [SimpleDynkinType.IsTorsionPrime]; exact (hneE8_sub hne).2 p hp⟩
  | F4 =>
    have hne : s ≠ .E8 := fun h => by subst h; simp [SimpleDynkinType.rank] at hrank_le
    exact ⟨fun p hp => by simp [SimpleDynkinType.IsBadPrime]; exact (hneE8_sub hne).1 p hp,
      fun p hp => by simp [SimpleDynkinType.IsTorsionPrime]; exact (hneE8_sub hne).2 p hp⟩
  | G2 =>
    -- `s.rank ≤ 2` → `s ∈ {A 1, A 2, B 2, G2}` → bad ⊆ {2, 3}, torsion ⊆ {2}.
    cases s with
    | A m => exact ⟨fun _ h => by simp [SimpleDynkinType.IsBadPrime] at h,
        fun _ h => by simp [SimpleDynkinType.IsTorsionPrime] at h⟩
    | B m =>
      dsimp [SimpleDynkinType.rank, SimpleDynkinType.IsCanonical] at hrank_le hs
      have hm2 : m = 2 := by omega
      subst hm2
      exact ⟨fun p hp => by simp [SimpleDynkinType.IsBadPrime] at hp ⊢; exact Or.inl hp,
        fun p hp => by simp [SimpleDynkinType.IsTorsionPrime] at hp⟩
    | G2 => exact ⟨fun _ h => h, fun _ h => h⟩
    | C m | D m =>
      dsimp [SimpleDynkinType.rank, SimpleDynkinType.IsCanonical] at hrank_le hs; omega
    | F4 | E6 | E7 | E8 =>
      dsimp [SimpleDynkinType.rank] at hrank_le; omega
  | A n =>
    dsimp only [SimpleDynkinType.IsCanonical, SimpleDynkinType.rank] at ht hrank_le
    by_cases hn1 : n = 1
    · subst hn1
      cases s with
      | A m => exact ⟨fun _ h => h, fun _ h => h⟩
      | B m | C m | D m => dsimp [SimpleDynkinType.rank, SimpleDynkinType.IsCanonical] at hrank_le hs; omega
      | G2 | F4 | E6 | E7 | E8 => dsimp [SimpleDynkinType.rank] at hrank_le; omega
    · have hn2 : 2 ≤ n := by omega
      -- Every off-diagonal entry of `(A n).extCartanMatrix` is `∈ {0, -1}` and every vertex has deg `≤ 2`.
      have hext_off : ∀ u v : Option (Fin (SimpleDynkinType.A n).rank), u ≠ v →
          (SimpleDynkinType.A n).extCartanMatrix u v = 0 ∨
          (SimpleDynkinType.A n).extCartanMatrix u v = -1 := by
        intro u v huv
        cases u with
        | none =>
          cases v with
          | none => exact absurd rfl huv
          | some j =>
            rw [extCartanMatrix_A_none_some hn2 j]; split_ifs <;> simp
        | some i =>
          cases v with
          | none =>
            rw [extCartanMatrix_A_some_none hn2 i]; split_ifs <;> simp
          | some j =>
            have hij : i ≠ j := fun h => huv (congrArg some h)
            rw [extCartanMatrix_A_some_some n i j, ite_eq_right hij]; split_ifs <;> simp
      have hext_deg : ∀ u : Option (Fin (SimpleDynkinType.A n).rank),
          cartanDeg (SimpleDynkinType.A n).extCartanMatrix u ≤ 2 := by
        intro u
        cases u with
        | none =>
          refine (cartanDeg_le_card_of_subset _ none
            {some (⟨0, by dsimp [SimpleDynkinType.rank]; omega⟩),
             some (⟨n - 1, by dsimp [SimpleDynkinType.rank]; omega⟩)} ?_).trans Finset.card_le_two
          intro v hv hne
          cases v with
          | none => exact absurd rfl hv
          | some j =>
            rw [extCartanMatrix_A_none_some hn2 j] at hne
            simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq]
            by_cases h0 : j.val = 0 ∨ j.val = n - 1
            · rcases h0 with h | h
              · exact Or.inl (Fin.ext h)
              · exact Or.inr (Fin.ext h)
            · simp [h0] at hne
        | some i =>
          have hi : i.val < n := i.isLt
          by_cases hi0 : i.val = 0
          · refine (cartanDeg_le_card_of_subset _ (some i)
              {none, some (⟨1, by dsimp [SimpleDynkinType.rank]; omega⟩)} ?_).trans Finset.card_le_two
            intro v hv hne
            cases v with
            | none => simp
            | some j =>
              have hij : i ≠ j := fun h => hv (congrArg some h.symm)
              rw [extCartanMatrix_A_some_some n i j, ite_eq_right hij] at hne
              by_cases hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val
              · simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq]
                exact Or.inr (Fin.ext (by dsimp; omega))
              · simp [hadj] at hne
          · by_cases hin1 : i.val = n - 1
            · refine (cartanDeg_le_card_of_subset _ (some i)
                {none, some (⟨n - 2, by dsimp [SimpleDynkinType.rank]; omega⟩)} ?_).trans Finset.card_le_two
              intro v hv hne
              cases v with
              | none => simp
              | some j =>
                have hj : j.val < n := j.isLt
                have hij : i ≠ j := fun h => hv (congrArg some h.symm)
                rw [extCartanMatrix_A_some_some n i j, ite_eq_right hij] at hne
                by_cases hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val
                · simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq]
                  exact Or.inr (Fin.ext (by dsimp; omega))
                · simp [hadj] at hne
            · refine (cartanDeg_le_card_of_subset _ (some i)
                {some (⟨i.val - 1, by dsimp [SimpleDynkinType.rank]; omega⟩),
                 some (⟨i.val + 1, by dsimp [SimpleDynkinType.rank]; omega⟩)} ?_).trans Finset.card_le_two
              intro v hv hne
              cases v with
              | none =>
                rw [extCartanMatrix_A_some_none hn2 i] at hne
                simp [hi0, hin1] at hne
              | some j =>
                have hij : i ≠ j := fun h => hv (congrArg some h.symm)
                rw [extCartanMatrix_A_some_some n i j, ite_eq_right hij] at hne
                by_cases hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val
                · simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq]
                  rcases hadj with h | h
                  · exact Or.inr (Fin.ext (by dsimp; omega))
                  · exact Or.inl (Fin.ext (by dsimp; omega))
                · simp [hadj] at hne
      -- Only `s = A m` can satisfy `off ∈ {0, -1}` and `deg ≤ 2`.
      cases s with
      | A m => exact ⟨fun _ h => h, fun _ h => h⟩
      | B m =>
        obtain ⟨a, b, hab, h2⟩ := hwitness_BC m (Or.inl ⟨hs, rfl⟩)
        have h := hext_off (f a) (f b) (hf_inj.ne hab)
        rw [hentry a b, h2] at h; omega
      | C m =>
        obtain ⟨a, b, hab, h2⟩ := hwitness_BC m (Or.inr ⟨hs, rfl⟩)
        have h := hext_off (f a) (f b) (hf_inj.ne hab)
        rw [hentry a b, h2] at h; omega
      | G2 =>
        obtain ⟨a, b, hab, h3⟩ := hwitness_G2 rfl
        have h := hext_off (f a) (f b) (hf_inj.ne hab)
        rw [hentry a b, h3] at h; omega
      | F4 =>
        obtain ⟨a, b, hab, h2, _, _⟩ := hwitness_F4 rfl
        have h := hext_off (f a) (f b) (hf_inj.ne hab)
        rw [hentry a b, h2] at h; omega
      | D m =>
        obtain ⟨v, hv⟩ := hwitness_D m hs rfl
        have h := (hdeg_le v).trans (hext_deg (f v)); omega
      | E6 =>
        obtain ⟨v, _, _, _, _, _, _, _, hv, _, _⟩ := hwitness_E (Or.inl rfl)
        have h := (hdeg_le v).trans (hext_deg (f v)); omega
      | E7 =>
        obtain ⟨v, _, _, _, _, _, _, _, hv, _, _⟩ := hwitness_E (Or.inr (Or.inl rfl))
        have h := (hdeg_le v).trans (hext_deg (f v)); omega
      | E8 =>
        obtain ⟨v, _, _, _, _, _, _, _, hv, _, _⟩ := hwitness_E (Or.inr (Or.inr rfl))
        have h := (hdeg_le v).trans (hext_deg (f v)); omega
  | C n =>
    dsimp only [SimpleDynkinType.IsCanonical, SimpleDynkinType.rank] at ht hrank_le
    -- For `C n` (`n ≥ 3`):
    -- (1) No `-3` entry; (2) every vertex has `deg ≤ 2`; (3) every `u ≠ v` with `M u v = -2` has `deg u ≤ 1`.
    have hext_ne_neg3 : ∀ u v : Option (Fin (SimpleDynkinType.C n).rank), u ≠ v →
        (SimpleDynkinType.C n).extCartanMatrix u v ≠ -3 := by
      intro u v huv
      cases u with
      | none =>
        cases v with
        | none => exact absurd rfl huv
        | some j => rw [extCartanMatrix_C_none_some ht j]; split_ifs <;> norm_num
      | some i =>
        cases v with
        | none => rw [extCartanMatrix_C_some_none ht i]; split_ifs <;> norm_num
        | some j =>
          have hij : i ≠ j := fun h => huv (congrArg some h)
          rw [extCartanMatrix_C_some_some n i j, ite_eq_right hij]; split_ifs <;> norm_num
    have h0_lt : 0 < (SimpleDynkinType.C n).rank := by dsimp [SimpleDynkinType.rank]; omega
    have h1_lt : 1 < (SimpleDynkinType.C n).rank := by dsimp [SimpleDynkinType.rank]; omega
    have hn2_lt : n - 2 < (SimpleDynkinType.C n).rank := by dsimp [SimpleDynkinType.rank]; omega
    have hn1_lt : n - 1 < (SimpleDynkinType.C n).rank := by dsimp [SimpleDynkinType.rank]; omega
    have hext_deg_none : cartanDeg (SimpleDynkinType.C n).extCartanMatrix none ≤ 1 := by
      refine (cartanDeg_le_card_of_subset _ none {some ⟨0, h0_lt⟩} ?_).trans (by simp)
      intro v hv hne
      cases v with
      | none => exact absurd rfl hv
      | some j =>
        rw [extCartanMatrix_C_none_some ht j] at hne
        by_cases h0 : j.val = 0
        · simp only [Finset.mem_singleton, Option.some.injEq]; exact Fin.ext h0
        · simp [h0] at hne
    have hext_deg_last :
        cartanDeg (SimpleDynkinType.C n).extCartanMatrix (some ⟨n - 1, hn1_lt⟩) ≤ 1 := by
      refine (cartanDeg_le_card_of_subset (SimpleDynkinType.C n).extCartanMatrix
        (some ⟨n - 1, hn1_lt⟩) {some ⟨n - 2, hn2_lt⟩} ?_).trans (by simp)
      intro v hv hne
      cases v with
      | none =>
        rw [extCartanMatrix_C_some_none ht ⟨n - 1, hn1_lt⟩] at hne
        have h0 : n - 1 ≠ 0 := by omega
        simp [h0] at hne
      | some j =>
        have hij : (⟨n - 1, hn1_lt⟩ : Fin (SimpleDynkinType.C n).rank) ≠ j :=
          fun h => hv (congrArg some h.symm)
        rw [extCartanMatrix_C_some_some n ⟨n - 1, hn1_lt⟩ j, ite_eq_right hij] at hne
        have hj : j.val < n := j.isLt
        by_cases h1 : j.val = n - 2
        · simp only [Finset.mem_singleton, Option.some.injEq]; exact Fin.ext h1
        · have ha : ¬ (n - 1 + 1 = j.val) := by omega
          have hb : ¬ (j.val + 1 = n - 1) := by omega
          simp [ha, hb] at hne
    have hext_deg : ∀ u : Option (Fin (SimpleDynkinType.C n).rank),
        cartanDeg (SimpleDynkinType.C n).extCartanMatrix u ≤ 2 := by
      intro u
      cases u with
      | none => exact hext_deg_none.trans (by omega)
      | some i =>
        have hi : i.val < n := i.isLt
        by_cases hi0 : i.val = 0
        · refine (cartanDeg_le_card_of_subset _ (some i) {none, some ⟨1, h1_lt⟩} ?_).trans Finset.card_le_two
          intro v hv hne
          cases v with
          | none => simp
          | some j =>
            have hij : i ≠ j := fun h => hv (congrArg some h.symm)
            rw [extCartanMatrix_C_some_some n i j, ite_eq_right hij] at hne
            by_cases h1 : j.val = 1
            · simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq]
              exact Or.inr (Fin.ext h1)
            · have ha : ¬ (i.val + 1 = j.val) := by omega
              have hb : ¬ (j.val + 1 = i.val) := by omega
              simp [ha, hb] at hne
        · by_cases hin1 : i.val = n - 1
          · have : i = ⟨n - 1, hn1_lt⟩ := Fin.ext hin1
            rw [this]; exact hext_deg_last.trans (by omega)
          · refine (cartanDeg_le_card_of_subset _ (some i)
              {some ⟨i.val - 1, by dsimp [SimpleDynkinType.rank]; omega⟩,
               some ⟨i.val + 1, by dsimp [SimpleDynkinType.rank]; omega⟩} ?_).trans Finset.card_le_two
            intro v hv hne
            cases v with
            | none =>
              rw [extCartanMatrix_C_some_none ht i] at hne; simp [hi0] at hne
            | some j =>
              have hij : i ≠ j := fun h => hv (congrArg some h.symm)
              rw [extCartanMatrix_C_some_some n i j, ite_eq_right hij] at hne
              simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq]
              by_cases h1 : i.val + 1 = j.val
              · exact Or.inr (Fin.ext h1.symm)
              · by_cases h2 : j.val + 1 = i.val
                · exact Or.inl (Fin.ext (by dsimp; omega))
                · simp [h1, h2] at hne
    have hext_neg2_deg1 : ∀ u v : Option (Fin (SimpleDynkinType.C n).rank), u ≠ v →
        (SimpleDynkinType.C n).extCartanMatrix u v = -2 →
        cartanDeg (SimpleDynkinType.C n).extCartanMatrix u ≤ 1 := by
      intro u v huv h2
      cases u with
      | none => exact hext_deg_none
      | some i =>
        cases v with
        | none =>
          rw [extCartanMatrix_C_some_none ht i] at h2; split_ifs at h2 <;> norm_num at h2
        | some j =>
          have hij : i ≠ j := fun h => huv (congrArg some h)
          rw [extCartanMatrix_C_some_some n i j, ite_eq_right hij] at h2
          by_cases hin1 : i.val = n - 1
          · have : i = ⟨n - 1, hn1_lt⟩ := Fin.ext hin1
            rw [this]; exact hext_deg_last
          · split_ifs at h2 <;> norm_num at h2
    -- Only `A m`, `B 2`, `C m` survive.
    cases s with
    | A m => exact ⟨fun _ h => by simp [SimpleDynkinType.IsBadPrime] at h,
        fun _ h => by simp [SimpleDynkinType.IsTorsionPrime] at h⟩
    | C m => exact ⟨fun p h => by simp [SimpleDynkinType.IsBadPrime] at h ⊢; exact h,
        fun p h => by simp [SimpleDynkinType.IsTorsionPrime] at h⟩
    | B m =>
      by_cases hm2 : m = 2
      · subst hm2
        exact ⟨fun p h => by simp [SimpleDynkinType.IsBadPrime] at h ⊢; exact h,
          fun p h => by simp [SimpleDynkinType.IsTorsionPrime] at h⟩
      · have hm3 : 3 ≤ m := by dsimp [SimpleDynkinType.IsCanonical] at hs; omega
        obtain ⟨a, b, hab, h2, hdeg_a⟩ := hwitness_B_ge3 m hm3 rfl
        have h1 := (hdeg_le a).trans (hext_neg2_deg1 (f a) (f b) (hf_inj.ne hab) (by rw [hentry, h2]))
        omega
    | G2 =>
      obtain ⟨a, b, hab, h3⟩ := hwitness_G2 rfl
      exact absurd (hentry a b ▸ h3) (hext_ne_neg3 (f a) (f b) (hf_inj.ne hab))
    | F4 =>
      obtain ⟨a, b, hab, h2, hdeg_a, _⟩ := hwitness_F4 rfl
      have h1 := (hdeg_le a).trans (hext_neg2_deg1 (f a) (f b) (hf_inj.ne hab) (by rw [hentry, h2]))
      omega
    | D m =>
      obtain ⟨v, hv⟩ := hwitness_D m hs rfl
      have h := (hdeg_le v).trans (hext_deg (f v)); omega
    | E6 =>
      obtain ⟨v, _, _, _, _, _, _, _, hv, _, _⟩ := hwitness_E (Or.inl rfl)
      have h := (hdeg_le v).trans (hext_deg (f v)); omega
    | E7 =>
      obtain ⟨v, _, _, _, _, _, _, _, hv, _, _⟩ := hwitness_E (Or.inr (Or.inl rfl))
      have h := (hdeg_le v).trans (hext_deg (f v)); omega
    | E8 =>
      obtain ⟨v, _, _, _, _, _, _, _, hv, _, _⟩ := hwitness_E (Or.inr (Or.inr rfl))
      have h := (hdeg_le v).trans (hext_deg (f v)); omega
  | B n =>
    dsimp only [SimpleDynkinType.IsCanonical, SimpleDynkinType.rank] at ht hrank_le
    by_cases hn2 : n = 2
    · subst hn2
      -- `s.rank ≤ 2` and no `-3` entry → `s ∈ {A 1, A 2, B 2}`.
      cases s with
      | A m => exact ⟨fun _ h => by simp [SimpleDynkinType.IsBadPrime] at h,
          fun _ h => by simp [SimpleDynkinType.IsTorsionPrime] at h⟩
      | B m =>
        dsimp [SimpleDynkinType.rank, SimpleDynkinType.IsCanonical] at hrank_le hs
        have hm2 : m = 2 := by omega
        subst hm2; exact ⟨fun _ h => h, fun _ h => h⟩
      | G2 =>
        obtain ⟨a, b, hab, h3⟩ := hwitness_G2 rfl
        exact absurd (hentry a b ▸ h3) (extCartanMatrix_B2_ne_neg3 (f a) (f b) (hf_inj.ne hab))
      | C m | D m => dsimp [SimpleDynkinType.rank, SimpleDynkinType.IsCanonical] at hrank_le hs; omega
      | F4 | E6 | E7 | E8 => dsimp [SimpleDynkinType.rank] at hrank_le; omega
    · have hn3 : 3 ≤ n := by omega
      have h0_lt : 0 < (SimpleDynkinType.B n).rank := by dsimp [SimpleDynkinType.rank]; omega
      have h1_lt : 1 < (SimpleDynkinType.B n).rank := by dsimp [SimpleDynkinType.rank]; omega
      have h2_lt : 2 < (SimpleDynkinType.B n).rank := by dsimp [SimpleDynkinType.rank]; omega
      have hn2_lt : n - 2 < (SimpleDynkinType.B n).rank := by dsimp [SimpleDynkinType.rank]; omega
      have hn1_lt : n - 1 < (SimpleDynkinType.B n).rank := by dsimp [SimpleDynkinType.rank]; omega
      -- For `B n` (`n ≥ 3`): bad = `{2}`, torsion = `{2}`.
      -- We only need to rule out `G2`, `F4`, `E6`, `E7`, `E8`.
      have hext_ne_neg3 : ∀ u v : Option (Fin (SimpleDynkinType.B n).rank), u ≠ v →
          (SimpleDynkinType.B n).extCartanMatrix u v ≠ -3 := by
        intro u v huv
        cases u with
        | none =>
          cases v with
          | none => exact absurd rfl huv
          | some j => rw [extCartanMatrix_B_none_some hn3 j]; split_ifs <;> norm_num
        | some i =>
          cases v with
          | none => rw [extCartanMatrix_B_some_none hn3 i]; split_ifs <;> norm_num
          | some j =>
            have hij : i ≠ j := fun h => huv (congrArg some h)
            rw [extCartanMatrix_B_some_some n i j, ite_eq_right hij]; split_ifs <;> norm_num
      have hext_deg_none : cartanDeg (SimpleDynkinType.B n).extCartanMatrix none ≤ 1 := by
        refine (cartanDeg_le_card_of_subset _ none {some ⟨1, h1_lt⟩} ?_).trans (by simp)
        intro v hv hne
        cases v with
        | none => exact absurd rfl hv
        | some j =>
          rw [extCartanMatrix_B_none_some hn3 j] at hne
          by_cases h1 : j.val = 1
          · simp only [Finset.mem_singleton, Option.some.injEq]; exact Fin.ext h1
          · simp [h1] at hne
      have hext_deg_0 :
          cartanDeg (SimpleDynkinType.B n).extCartanMatrix (some ⟨0, h0_lt⟩) ≤ 1 := by
        refine (cartanDeg_le_card_of_subset (SimpleDynkinType.B n).extCartanMatrix
          (some ⟨0, h0_lt⟩) {some ⟨1, h1_lt⟩} ?_).trans (by simp)
        intro v hv hne
        cases v with
        | none =>
          rw [extCartanMatrix_B_some_none hn3 ⟨0, h0_lt⟩] at hne; norm_num at hne
        | some j =>
          have hij : (⟨0, h0_lt⟩ : Fin (SimpleDynkinType.B n).rank) ≠ j :=
            fun h => hv (congrArg some h.symm)
          rw [extCartanMatrix_B_some_some n ⟨0, h0_lt⟩ j, ite_eq_right hij] at hne
          by_cases h1 : j.val = 1
          · simp only [Finset.mem_singleton, Option.some.injEq]; exact Fin.ext h1
          · have ha : ¬ (0 + 1 = j.val) := by omega
            have hb : ¬ (j.val + 1 = 0) := by omega
            simp [ha] at hne
      have hext_deg_last :
          cartanDeg (SimpleDynkinType.B n).extCartanMatrix (some ⟨n - 1, hn1_lt⟩) ≤ 1 := by
        refine (cartanDeg_le_card_of_subset (SimpleDynkinType.B n).extCartanMatrix
          (some ⟨n - 1, hn1_lt⟩) {some ⟨n - 2, hn2_lt⟩} ?_).trans (by simp)
        intro v hv hne
        cases v with
        | none =>
          rw [extCartanMatrix_B_some_none hn3 ⟨n - 1, hn1_lt⟩] at hne
          have h1 : n - 1 ≠ 1 := by omega
          simp [h1] at hne
        | some j =>
          have hij : (⟨n - 1, hn1_lt⟩ : Fin (SimpleDynkinType.B n).rank) ≠ j :=
            fun h => hv (congrArg some h.symm)
          rw [extCartanMatrix_B_some_some n ⟨n - 1, hn1_lt⟩ j, ite_eq_right hij] at hne
          have hj : j.val < n := j.isLt
          by_cases h1 : j.val = n - 2
          · simp only [Finset.mem_singleton, Option.some.injEq]; exact Fin.ext h1
          · have ha : ¬ (n - 1 + 1 = j.val) := by omega
            have hb : ¬ (j.val + 1 = n - 1) := by omega
            simp [ha, hb] at hne
      -- Every `u ≠ v` with `extCartanMatrix u v = -2` has `deg v ≤ 1` (rules out `F4`):
      have hext_neg2_deg1_right : ∀ u v : Option (Fin (SimpleDynkinType.B n).rank), u ≠ v →
          (SimpleDynkinType.B n).extCartanMatrix u v = -2 →
          cartanDeg (SimpleDynkinType.B n).extCartanMatrix v ≤ 1 := by
        intro u v huv h2
        cases u with
        | none =>
          cases v with
          | none => exact absurd rfl huv
          | some j =>
            rw [extCartanMatrix_B_none_some hn3 j] at h2; split_ifs at h2 <;> norm_num at h2
        | some i =>
          cases v with
          | none =>
            rw [extCartanMatrix_B_some_none hn3 i] at h2; split_ifs at h2 <;> norm_num at h2
          | some j =>
            have hij : i ≠ j := fun h => huv (congrArg some h)
            rw [extCartanMatrix_B_some_some n i j, ite_eq_right hij] at h2
            by_cases hjn1 : j.val = n - 1
            · have : j = ⟨n - 1, hn1_lt⟩ := Fin.ext hjn1
              rw [this]; exact hext_deg_last
            · split_ifs at h2 <;> norm_num at h2
      -- No vertex of degree ≥ 3 has 2 distinct neighbours of degree ≥ 2 (rules out `E6, E7, E8`):
      have hext_no_E : ∀ v w₁ w₂ : Option (Fin (SimpleDynkinType.B n).rank),
          w₁ ≠ w₂ → w₁ ≠ v → w₂ ≠ v →
          (SimpleDynkinType.B n).extCartanMatrix v w₁ ≠ 0 →
          (SimpleDynkinType.B n).extCartanMatrix v w₂ ≠ 0 →
          3 ≤ cartanDeg (SimpleDynkinType.B n).extCartanMatrix v →
          2 ≤ cartanDeg (SimpleDynkinType.B n).extCartanMatrix w₁ →
          2 ≤ cartanDeg (SimpleDynkinType.B n).extCartanMatrix w₂ → False := by
        intro v w₁ w₂ hw12 hw1v hw2v hadj1 hadj2 hdegv hdeg1 hdeg2
        -- The only vertex of `B̃_n` with degree ≥ 3 is `some 1`.
        have hv1 : v = some ⟨1, h1_lt⟩ := by
          cases v with
          | none => omega
          | some i =>
            have hi : i.val < n := i.isLt
            by_cases hi1 : i.val = 1
            · exact congrArg some (Fin.ext hi1)
            · exfalso
              have hle2 : cartanDeg (SimpleDynkinType.B n).extCartanMatrix (some i) ≤ 2 := by
                by_cases hi0 : i.val = 0
                · have : i = ⟨0, h0_lt⟩ := Fin.ext hi0
                  rw [this]; exact hext_deg_0.trans (by omega)
                · by_cases hin1 : i.val = n - 1
                  · have : i = ⟨n - 1, hn1_lt⟩ := Fin.ext hin1
                    rw [this]; exact hext_deg_last.trans (by omega)
                  · refine (cartanDeg_le_card_of_subset _ (some i)
                      {some ⟨i.val - 1, by dsimp [SimpleDynkinType.rank]; omega⟩,
                       some ⟨i.val + 1, by dsimp [SimpleDynkinType.rank]; omega⟩} ?_).trans Finset.card_le_two
                    intro u hu hne
                    cases u with
                    | none =>
                      rw [extCartanMatrix_B_some_none hn3 i] at hne; simp [hi1] at hne
                    | some j =>
                      have hij : i ≠ j := fun h => hu (congrArg some h.symm)
                      rw [extCartanMatrix_B_some_some n i j, ite_eq_right hij] at hne
                      simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq]
                      by_cases h1 : i.val + 1 = j.val
                      · exact Or.inr (Fin.ext h1.symm)
                      · by_cases h2 : j.val + 1 = i.val
                        · exact Or.inl (Fin.ext (by dsimp; omega))
                        · simp [h1, h2] at hne
              omega
        rw [hv1] at hw1v hw2v hadj1 hadj2
        -- The neighbours of `some 1` are `{none, some 0, some 2}`, and `none`, `some 0` have degree ≤ 1.
        have hnbr : ∀ w : Option (Fin (SimpleDynkinType.B n).rank), w ≠ some ⟨1, h1_lt⟩ →
            (SimpleDynkinType.B n).extCartanMatrix (some ⟨1, h1_lt⟩) w ≠ 0 →
            2 ≤ cartanDeg (SimpleDynkinType.B n).extCartanMatrix w →
            w = some ⟨2, h2_lt⟩ := by
          intro w hwv hadj hdegw
          cases w with
          | none => omega
          | some j =>
            have h1j : (⟨1, h1_lt⟩ : Fin (SimpleDynkinType.B n).rank) ≠ j :=
              fun h => hwv (congrArg some h.symm)
            rw [extCartanMatrix_B_some_some n ⟨1, h1_lt⟩ j, ite_eq_right h1j] at hadj
            by_cases hj0 : j.val = 0
            · have : j = ⟨0, h0_lt⟩ := Fin.ext hj0
              rw [this] at hdegw; omega
            · by_cases hj2 : j.val = 2
              · exact congrArg some (Fin.ext hj2)
              · have ha : ¬ (1 + 1 = j.val) := by omega
                have hb : ¬ (j.val + 1 = 1) := by omega
                simp [ha, hj0] at hadj
        exact hw12 ((hnbr w₁ hw1v hadj1 hdeg1).trans (hnbr w₂ hw2v hadj2 hdeg2).symm)
      cases s with
      | A m => exact ⟨fun _ h => by simp [SimpleDynkinType.IsBadPrime] at h,
          fun _ h => by simp [SimpleDynkinType.IsTorsionPrime] at h⟩
      | B m =>
        exact ⟨fun p h => by simp [SimpleDynkinType.IsBadPrime] at h ⊢; exact h,
          fun p h => by simp [SimpleDynkinType.IsTorsionPrime] at h ⊢; exact ⟨hn3, h.2⟩⟩
      | C m =>
        exact ⟨fun p h => by simp [SimpleDynkinType.IsBadPrime] at h ⊢; exact h,
          fun p h => by simp [SimpleDynkinType.IsTorsionPrime] at h⟩
      | D m =>
        exact ⟨fun p h => by simp [SimpleDynkinType.IsBadPrime] at h ⊢; exact h,
          fun p h => by simp [SimpleDynkinType.IsTorsionPrime] at h ⊢; exact ⟨hn3, h.2⟩⟩
      | G2 =>
        obtain ⟨a, b, hab, h3⟩ := hwitness_G2 rfl
        exact absurd (hentry a b ▸ h3) (hext_ne_neg3 (f a) (f b) (hf_inj.ne hab))
      | F4 =>
        obtain ⟨a, b, hab, h2, _, hdeg_b⟩ := hwitness_F4 rfl
        have h1 := (hdeg_le b).trans (hext_neg2_deg1_right (f a) (f b) (hf_inj.ne hab) (by rw [hentry, h2]))
        omega
      | E6 =>
        obtain ⟨v, w₁, w₂, h12, h1v, h2v, ha1, ha2, hdv, hd1, hd2⟩ := hwitness_E (Or.inl rfl)
        exact False.elim (hext_no_E (f v) (f w₁) (f w₂) (hf_inj.ne h12) (hf_inj.ne h1v) (hf_inj.ne h2v)
          (by rw [hentry]; exact ha1) (by rw [hentry]; exact ha2)
          (hdv.trans (hdeg_le v)) (hd1.trans (hdeg_le w₁)) (hd2.trans (hdeg_le w₂)))
      | E7 =>
        obtain ⟨v, w₁, w₂, h12, h1v, h2v, ha1, ha2, hdv, hd1, hd2⟩ := hwitness_E (Or.inr (Or.inl rfl))
        exact False.elim (hext_no_E (f v) (f w₁) (f w₂) (hf_inj.ne h12) (hf_inj.ne h1v) (hf_inj.ne h2v)
          (by rw [hentry]; exact ha1) (by rw [hentry]; exact ha2)
          (hdv.trans (hdeg_le v)) (hd1.trans (hdeg_le w₁)) (hd2.trans (hdeg_le w₂)))
      | E8 =>
        obtain ⟨v, w₁, w₂, h12, h1v, h2v, ha1, ha2, hdv, hd1, hd2⟩ := hwitness_E (Or.inr (Or.inr rfl))
        exact False.elim (hext_no_E (f v) (f w₁) (f w₂) (hf_inj.ne h12) (hf_inj.ne h1v) (hf_inj.ne h2v)
          (by rw [hentry]; exact ha1) (by rw [hentry]; exact ha2)
          (hdv.trans (hdeg_le v)) (hd1.trans (hdeg_le w₁)) (hd2.trans (hdeg_le w₂)))
  | D n =>
    dsimp only [SimpleDynkinType.IsCanonical, SimpleDynkinType.rank] at ht hrank_le
    -- For `D n` (`n ≥ 4`): bad = `{2}`, torsion = `{2}`.
    -- Simply laced (rules out `B, C, G2, F4`) + no deg-≥3 vertex with 2 neighbours of deg ≥ 2 (rules out `E6, E7, E8`).
    have h0_lt : 0 < (SimpleDynkinType.D n).rank := by dsimp [SimpleDynkinType.rank]; omega
    have h1_lt : 1 < (SimpleDynkinType.D n).rank := by dsimp [SimpleDynkinType.rank]; omega
    have h2_lt : 2 < (SimpleDynkinType.D n).rank := by dsimp [SimpleDynkinType.rank]; omega
    have hn4_lt : n - 4 < (SimpleDynkinType.D n).rank := by dsimp [SimpleDynkinType.rank]; omega
    have hn3_lt : n - 3 < (SimpleDynkinType.D n).rank := by dsimp [SimpleDynkinType.rank]; omega
    have hn2_lt : n - 2 < (SimpleDynkinType.D n).rank := by dsimp [SimpleDynkinType.rank]; omega
    have hn1_lt : n - 1 < (SimpleDynkinType.D n).rank := by dsimp [SimpleDynkinType.rank]; omega
    have hext_off : ∀ u v : Option (Fin (SimpleDynkinType.D n).rank), u ≠ v →
        (SimpleDynkinType.D n).extCartanMatrix u v = 0 ∨
        (SimpleDynkinType.D n).extCartanMatrix u v = -1 := by
      intro u v huv
      cases u with
      | none =>
        cases v with
        | none => exact absurd rfl huv
        | some j => rw [extCartanMatrix_D_none_some ht j]; split_ifs <;> simp
      | some i =>
        cases v with
        | none => rw [extCartanMatrix_D_some_none ht i]; split_ifs <;> simp
        | some j =>
          have hij : i ≠ j := fun h => huv (congrArg some h)
          rw [extCartanMatrix_D_some_some ht i j, ite_eq_right hij]; split_ifs <;> simp
    have hext_deg_leaf : ∀ u : Option (Fin (SimpleDynkinType.D n).rank),
        (u = none ∨ u = some ⟨0, h0_lt⟩ ∨
          u = some ⟨n - 2, hn2_lt⟩ ∨ u = some ⟨n - 1, hn1_lt⟩) →
        cartanDeg (SimpleDynkinType.D n).extCartanMatrix u ≤ 1 := by
      rintro u (rfl | rfl | rfl | rfl)
      · refine (cartanDeg_le_card_of_subset _ none {some ⟨1, h1_lt⟩} ?_).trans (by simp)
        intro v hv hne
        cases v with
        | none => exact absurd rfl hv
        | some j =>
          rw [extCartanMatrix_D_none_some ht j] at hne
          by_cases h1 : j.val = 1
          · simp only [Finset.mem_singleton, Option.some.injEq]; exact Fin.ext h1
          · simp [h1] at hne
      · refine (cartanDeg_le_card_of_subset (SimpleDynkinType.D n).extCartanMatrix
          (some ⟨0, h0_lt⟩) {some ⟨1, h1_lt⟩} ?_).trans (by simp)
        intro v hv hne
        cases v with
        | none =>
          rw [extCartanMatrix_D_some_none ht ⟨0, h0_lt⟩] at hne; norm_num at hne
        | some j =>
          have hij : (⟨0, h0_lt⟩ : Fin (SimpleDynkinType.D n).rank) ≠ j :=
            fun h => hv (congrArg some h.symm)
          rw [extCartanMatrix_D_some_some ht ⟨0, h0_lt⟩ j, ite_eq_right hij] at hne
          by_cases h1 : j.val = 1
          · simp only [Finset.mem_singleton, Option.some.injEq]; exact Fin.ext h1
          · have ha : ¬ (0 + 1 = j.val ∧ j.val + 2 < n) := by omega
            have hb : ¬ (j.val + 1 = 0 ∧ 0 + 2 < n) := by omega
            have hc : ¬ (0 + 3 = n ∧ (j.val + 2 = n ∨ j.val + 1 = n)) := by omega
            have hd : ¬ (j.val + 3 = n ∧ (0 + 2 = n ∨ 0 + 1 = n)) := by omega
            simp [ha, hc, hd] at hne
      · refine (cartanDeg_le_card_of_subset (SimpleDynkinType.D n).extCartanMatrix
          (some ⟨n - 2, hn2_lt⟩) {some ⟨n - 3, hn3_lt⟩} ?_).trans (by simp)
        intro v hv hne
        cases v with
        | none =>
          rw [extCartanMatrix_D_some_none ht ⟨n - 2, hn2_lt⟩] at hne
          have h1 : n - 2 ≠ 1 := by omega
          simp [h1] at hne
        | some j =>
          have hij : (⟨n - 2, hn2_lt⟩ : Fin (SimpleDynkinType.D n).rank) ≠ j :=
            fun h => hv (congrArg some h.symm)
          rw [extCartanMatrix_D_some_some ht ⟨n - 2, hn2_lt⟩ j, ite_eq_right hij] at hne
          by_cases h1 : j.val = n - 3
          · simp only [Finset.mem_singleton, Option.some.injEq]; exact Fin.ext h1
          · have ha : ¬ (n - 2 + 1 = j.val ∧ j.val + 2 < n) := by omega
            have hb : ¬ (j.val + 1 = n - 2 ∧ n - 2 + 2 < n) := by omega
            have hc : ¬ (n - 2 + 3 = n ∧ (j.val + 2 = n ∨ j.val + 1 = n)) := by omega
            have hd : ¬ (j.val + 3 = n ∧ (n - 2 + 2 = n ∨ n - 2 + 1 = n)) := by omega
            simp [ha, hb, hc, hd] at hne
      · refine (cartanDeg_le_card_of_subset (SimpleDynkinType.D n).extCartanMatrix
          (some ⟨n - 1, hn1_lt⟩) {some ⟨n - 3, hn3_lt⟩} ?_).trans (by simp)
        intro v hv hne
        cases v with
        | none =>
          rw [extCartanMatrix_D_some_none ht ⟨n - 1, hn1_lt⟩] at hne
          have h1 : n - 1 ≠ 1 := by omega
          simp [h1] at hne
        | some j =>
          have hij : (⟨n - 1, hn1_lt⟩ : Fin (SimpleDynkinType.D n).rank) ≠ j :=
            fun h => hv (congrArg some h.symm)
          rw [extCartanMatrix_D_some_some ht ⟨n - 1, hn1_lt⟩ j, ite_eq_right hij] at hne
          by_cases h1 : j.val = n - 3
          · simp only [Finset.mem_singleton, Option.some.injEq]; exact Fin.ext h1
          · have ha : ¬ (n - 1 + 1 = j.val ∧ j.val + 2 < n) := by omega
            have hb : ¬ (j.val + 1 = n - 1 ∧ n - 1 + 2 < n) := by omega
            have hc : ¬ (n - 1 + 3 = n ∧ (j.val + 2 = n ∨ j.val + 1 = n)) := by omega
            have hd : ¬ (j.val + 3 = n ∧ (n - 1 + 2 = n ∨ n - 1 + 1 = n)) := by omega
            simp [ha, hb, hc, hd] at hne
    have hext_no_E : ∀ v w₁ w₂ : Option (Fin (SimpleDynkinType.D n).rank),
        w₁ ≠ w₂ → w₁ ≠ v → w₂ ≠ v →
        (SimpleDynkinType.D n).extCartanMatrix v w₁ ≠ 0 →
        (SimpleDynkinType.D n).extCartanMatrix v w₂ ≠ 0 →
        3 ≤ cartanDeg (SimpleDynkinType.D n).extCartanMatrix v →
        2 ≤ cartanDeg (SimpleDynkinType.D n).extCartanMatrix w₁ →
        2 ≤ cartanDeg (SimpleDynkinType.D n).extCartanMatrix w₂ → False := by
      intro v w₁ w₂ hw12 hw1v hw2v hadj1 hadj2 hdegv hdeg1 hdeg2
      -- The only vertices of `D̃_n` with degree ≥ 3 are `some 1` and `some (n - 3)`.
      have hv_branch : v = some ⟨1, h1_lt⟩ ∨ v = some ⟨n - 3, hn3_lt⟩ := by
        cases v with
        | none => have := hext_deg_leaf none (Or.inl rfl); omega
        | some i =>
          have hi : i.val < n := i.isLt
          by_cases hi1 : i.val = 1
          · exact Or.inl (congrArg some (Fin.ext hi1))
          · by_cases hin3 : i.val = n - 3
            · exact Or.inr (congrArg some (Fin.ext hin3))
            · exfalso
              have hle2 : cartanDeg (SimpleDynkinType.D n).extCartanMatrix (some i) ≤ 2 := by
                by_cases hi0 : i.val = 0
                · have : i = ⟨0, h0_lt⟩ := Fin.ext hi0
                  rw [this]; exact (hext_deg_leaf _ (Or.inr (Or.inl rfl))).trans (by omega)
                · by_cases hin2 : i.val = n - 2
                  · have : i = ⟨n - 2, hn2_lt⟩ := Fin.ext hin2
                    rw [this]; exact (hext_deg_leaf _ (Or.inr (Or.inr (Or.inl rfl)))).trans (by omega)
                  · by_cases hin1 : i.val = n - 1
                    · have : i = ⟨n - 1, hn1_lt⟩ := Fin.ext hin1
                      rw [this]; exact (hext_deg_leaf _ (Or.inr (Or.inr (Or.inr rfl)))).trans (by omega)
                    · refine (cartanDeg_le_card_of_subset _ (some i)
                        {some ⟨i.val - 1, by dsimp [SimpleDynkinType.rank]; omega⟩,
                         some ⟨i.val + 1, by dsimp [SimpleDynkinType.rank]; omega⟩} ?_).trans Finset.card_le_two
                      intro u hu hne
                      cases u with
                      | none =>
                        rw [extCartanMatrix_D_some_none ht i] at hne; simp [hi1] at hne
                      | some j =>
                        have hij : i ≠ j := fun h => hu (congrArg some h.symm)
                        rw [extCartanMatrix_D_some_some ht i j, ite_eq_right hij] at hne
                        simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq]
                        by_cases h1 : i.val + 1 = j.val ∧ j.val + 2 < n
                        · exact Or.inr (Fin.ext h1.1.symm)
                        · by_cases h2 : j.val + 1 = i.val ∧ i.val + 2 < n
                          · exact Or.inl (Fin.ext (by dsimp; omega))
                          · have hc : ¬ (i.val + 3 = n ∧ (j.val + 2 = n ∨ j.val + 1 = n)) := by omega
                            have hd : ¬ (j.val + 3 = n ∧ (i.val + 2 = n ∨ i.val + 1 = n)) := by omega
                            simp [h1, h2, hc, hd] at hne
              omega
      rcases hv_branch with hv1 | hvn3
      · rw [hv1] at hw1v hw2v hadj1 hadj2
        -- `v = some 1`: every neighbour of `deg ≥ 2` must be `some 2` (and if `n = 4`, `some 2` has deg 1 too).
        have hnbr : ∀ w : Option (Fin (SimpleDynkinType.D n).rank), w ≠ some ⟨1, h1_lt⟩ →
            (SimpleDynkinType.D n).extCartanMatrix (some ⟨1, h1_lt⟩) w ≠ 0 →
            2 ≤ cartanDeg (SimpleDynkinType.D n).extCartanMatrix w →
            w = some ⟨2, h2_lt⟩ := by
          intro w hwv hadj hdegw
          cases w with
          | none => have := hext_deg_leaf none (Or.inl rfl); omega
          | some j =>
            have h1j : (⟨1, h1_lt⟩ : Fin (SimpleDynkinType.D n).rank) ≠ j :=
              fun h => hwv (congrArg some h.symm)
            rw [extCartanMatrix_D_some_some ht ⟨1, h1_lt⟩ j, ite_eq_right h1j] at hadj
            by_cases hj0 : j.val = 0
            · have : j = ⟨0, h0_lt⟩ := Fin.ext hj0
              rw [this] at hdegw; have := hext_deg_leaf _ (Or.inr (Or.inl rfl)); omega
            · by_cases hjn2 : j.val = n - 2
              · have : j = ⟨n - 2, hn2_lt⟩ := Fin.ext hjn2
                rw [this] at hdegw; have := hext_deg_leaf _ (Or.inr (Or.inr (Or.inl rfl))); omega
              · by_cases hjn1 : j.val = n - 1
                · have : j = ⟨n - 1, hn1_lt⟩ := Fin.ext hjn1
                  rw [this] at hdegw; have := hext_deg_leaf _ (Or.inr (Or.inr (Or.inr rfl))); omega
                · by_cases hj2 : j.val = 2
                  · exact congrArg some (Fin.ext hj2)
                  · have ha : ¬ (1 + 1 = j.val ∧ j.val + 2 < n) := by omega
                    have hb : ¬ (j.val + 1 = 1 ∧ 1 + 2 < n) := by omega
                    have hc : ¬ (1 + 3 = n ∧ (j.val + 2 = n ∨ j.val + 1 = n)) := by omega
                    have hd : ¬ (j.val + 3 = n ∧ (1 + 2 = n ∨ 1 + 1 = n)) := by omega
                    simp [ha, hc, hd, hj0] at hadj
        exact hw12 ((hnbr w₁ hw1v hadj1 hdeg1).trans (hnbr w₂ hw2v hadj2 hdeg2).symm)
      · rw [hvn3] at hw1v hw2v hadj1 hadj2
        -- `v = some (n - 3)`: every neighbour of `deg ≥ 2` must be `some (n - 4)`.
        have hnbr : ∀ w : Option (Fin (SimpleDynkinType.D n).rank), w ≠ some ⟨n - 3, hn3_lt⟩ →
            (SimpleDynkinType.D n).extCartanMatrix (some ⟨n - 3, hn3_lt⟩) w ≠ 0 →
            2 ≤ cartanDeg (SimpleDynkinType.D n).extCartanMatrix w →
            w = some ⟨n - 4, hn4_lt⟩ := by
          intro w hwv hadj hdegw
          cases w with
          | none => have := hext_deg_leaf none (Or.inl rfl); omega
          | some j =>
            have h3j : (⟨n - 3, hn3_lt⟩ : Fin (SimpleDynkinType.D n).rank) ≠ j :=
              fun h => hwv (congrArg some h.symm)
            rw [extCartanMatrix_D_some_some ht ⟨n - 3, hn3_lt⟩ j, ite_eq_right h3j] at hadj
            by_cases hjn2 : j.val = n - 2
            · have : j = ⟨n - 2, hn2_lt⟩ := Fin.ext hjn2
              rw [this] at hdegw; have := hext_deg_leaf _ (Or.inr (Or.inr (Or.inl rfl))); omega
            · by_cases hjn1 : j.val = n - 1
              · have : j = ⟨n - 1, hn1_lt⟩ := Fin.ext hjn1
                rw [this] at hdegw; have := hext_deg_leaf _ (Or.inr (Or.inr (Or.inr rfl))); omega
              · by_cases hjn4 : j.val = n - 4
                · exact congrArg some (Fin.ext hjn4)
                · have ha : ¬ (n - 3 + 1 = j.val ∧ j.val + 2 < n) := by omega
                  have hb : ¬ (j.val + 1 = n - 3 ∧ n - 3 + 2 < n) := by omega
                  have hc : ¬ (n - 3 + 3 = n ∧ (j.val + 2 = n ∨ j.val + 1 = n)) := by omega
                  have hd : ¬ (j.val + 3 = n ∧ (n - 3 + 2 = n ∨ n - 3 + 1 = n)) := by omega
                  simp [ha, hb, hc, hd] at hadj
        exact hw12 ((hnbr w₁ hw1v hadj1 hdeg1).trans (hnbr w₂ hw2v hadj2 hdeg2).symm)
    cases s with
    | A m => exact ⟨fun _ h => by simp [SimpleDynkinType.IsBadPrime] at h,
        fun _ h => by simp [SimpleDynkinType.IsTorsionPrime] at h⟩
    | D m => exact ⟨fun p h => by simp [SimpleDynkinType.IsBadPrime] at h ⊢; exact h,
        fun p h => by simp [SimpleDynkinType.IsTorsionPrime] at h ⊢; exact ⟨ht, h.2⟩⟩
    | B m =>
      obtain ⟨a, b, hab, h2⟩ := hwitness_BC m (Or.inl ⟨hs, rfl⟩)
      have h := hext_off (f a) (f b) (hf_inj.ne hab)
      rw [hentry a b, h2] at h; omega
    | C m =>
      obtain ⟨a, b, hab, h2⟩ := hwitness_BC m (Or.inr ⟨hs, rfl⟩)
      have h := hext_off (f a) (f b) (hf_inj.ne hab)
      rw [hentry a b, h2] at h; omega
    | G2 =>
      obtain ⟨a, b, hab, h3⟩ := hwitness_G2 rfl
      have h := hext_off (f a) (f b) (hf_inj.ne hab)
      rw [hentry a b, h3] at h; omega
    | F4 =>
      obtain ⟨a, b, hab, h2, _, _⟩ := hwitness_F4 rfl
      have h := hext_off (f a) (f b) (hf_inj.ne hab)
      rw [hentry a b, h2] at h; omega
    | E6 =>
      obtain ⟨v, w₁, w₂, h12, h1v, h2v, ha1, ha2, hdv, hd1, hd2⟩ := hwitness_E (Or.inl rfl)
      exact False.elim (hext_no_E (f v) (f w₁) (f w₂) (hf_inj.ne h12) (hf_inj.ne h1v) (hf_inj.ne h2v)
        (by rw [hentry]; exact ha1) (by rw [hentry]; exact ha2)
        (hdv.trans (hdeg_le v)) (hd1.trans (hdeg_le w₁)) (hd2.trans (hdeg_le w₂)))
    | E7 =>
      obtain ⟨v, w₁, w₂, h12, h1v, h2v, ha1, ha2, hdv, hd1, hd2⟩ := hwitness_E (Or.inr (Or.inl rfl))
      exact False.elim (hext_no_E (f v) (f w₁) (f w₂) (hf_inj.ne h12) (hf_inj.ne h1v) (hf_inj.ne h2v)
        (by rw [hentry]; exact ha1) (by rw [hentry]; exact ha2)
        (hdv.trans (hdeg_le v)) (hd1.trans (hdeg_le w₁)) (hd2.trans (hdeg_le w₂)))
    | E8 =>
      obtain ⟨v, w₁, w₂, h12, h1v, h2v, ha1, ha2, hdv, hd1, hd2⟩ := hwitness_E (Or.inr (Or.inr rfl))
      exact False.elim (hext_no_E (f v) (f w₁) (f w₂) (hf_inj.ne h12) (hf_inj.ne h1v) (hf_inj.ne h2v)
        (by rw [hentry]; exact ha1) (by rw [hentry]; exact ha2)
        (hdv.trans (hdeg_le v)) (hd1.trans (hdeg_le w₁)) (hd2.trans (hdeg_le w₂)))

/-- Connect the Cartan matrix of every component of `leviBase b i` to `t.extCartanMatrix`. -/
lemma heredity_leviBase {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
    {P : RootDatum ι X Y} [P.IsReduced] (b : P.Base) [Subsingleton (Component b)]
    (C₀ : Component b) (i : b.support) (C' : Component (leviBase b i)) :
    (∀ p, (compDynkinType (leviBase b i) C').IsBadPrime p → (compDynkinType b C₀).IsBadPrime p) ∧
    (∀ p, (compDynkinType (leviBase b i) C').IsTorsionPrime p → (compDynkinType b C₀).IsTorsionPrime p) := by
  classical
  let t := compDynkinType b C₀
  let e := compEquiv b C₀
  let s := compDynkinType (leviBase b i) C'
  let e' := compEquiv (leviBase b i) C'
  have hmem_supp : ∀ a : Fin s.rank, (e' a).1.1.1 ∈ b.support := fun a => by
    have hu := (e' a).1.2
    simp only [leviBase, Finset.mem_image, Finset.mem_attach, true_and] at hu
    obtain ⟨⟨j, _⟩, hj⟩ := hu
    have : j.1 = (e' a).1.1.1 := congrArg Subtype.val hj
    rw [← this]; exact j.2
  let f : Fin s.rank → Option (Fin t.rank) := fun a =>
    some (e.symm ⟨⟨(e' a).1.1.1, hmem_supp a⟩, Subsingleton.elim _ _⟩)
  have hf_inj : Function.Injective f := fun a₁ a₂ h => by
    have h1 := e.symm.injective (Option.some.inj h)
    have h2 : (e' a₁).1.1.1 = (e' a₂).1.1.1 := congrArg (fun x : compSupport b C₀ => x.1.1) h1
    exact e'.injective (Subtype.ext (Subtype.ext (Subtype.ext h2)))
  have hf_proper : ∃ x : Option (Fin t.rank), x ∉ Set.range f := ⟨none, by rintro ⟨a, ha⟩; simp [f] at ha⟩
  have hmat : t.extCartanMatrix.submatrix f f = s.cartanMatrix := by
    ext a₁ a₂
    have h1 := congrFun (congrFun (compCartan_submatrix_compEquiv (leviBase b i) C') a₁) a₂
    have h2 := congrFun (congrFun (compCartan_submatrix_compEquiv b C₀)
      (e.symm ⟨⟨(e' a₁).1.1.1, hmem_supp a₁⟩, Subsingleton.elim _ _⟩))
      (e.symm ⟨⟨(e' a₂).1.1.1, hmem_supp a₂⟩, Subsingleton.elim _ _⟩)
    simp only [Matrix.submatrix_apply, f, SimpleDynkinType.extCartanMatrix, Matrix.of_apply]
    rw [← h2, ← h1]
    simp only [compCartan, Matrix.submatrix_apply, RootPairing.Base.cartanMatrix,
      RootPairing.Base.cartanMatrixIn_def]
    change P.pairingIn ℤ (e (e.symm _)).1.1 (e (e.symm _)).1.1 =
      (restrictSubsystem P (leviSubsystem b i) (isClosedSubsystem_leviSubsystem b i)).pairingIn ℤ
        (e' a₁).1.1 (e' a₂).1.1
    rw [e.apply_symm_apply, e.apply_symm_apply]
    have hp1 : P.pairingIn ℤ (e' a₁).1.1.1 (e' a₂).1.1.1 = P.pairing (e' a₁).1.1.1 (e' a₂).1.1.1 :=
      P.algebraMap_pairingIn ℤ _ _
    have hp2 : (restrictSubsystem P (leviSubsystem b i) (isClosedSubsystem_leviSubsystem b i)).pairingIn ℤ
          (e' a₁).1.1 (e' a₂).1.1 =
        (restrictSubsystem P (leviSubsystem b i) (isClosedSubsystem_leviSubsystem b i)).pairing
          (e' a₁).1.1 (e' a₂).1.1 :=
      (restrictSubsystem P (leviSubsystem b i) (isClosedSubsystem_leviSubsystem b i)).algebraMap_pairingIn ℤ _ _
    exact hp1.trans hp2.symm
  exact heredity_of_extCartan_submatrix (compDynkinType_isCanonical (leviBase b i) C')
    (compDynkinType_isCanonical b C₀) hf_inj hf_proper hmat

/-- Connect the Cartan matrix of every component of `extBase b C₀ i hci` to `t.extCartanMatrix`. -/
lemma heredity_extBase {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
    {P : RootDatum ι X Y} [P.IsReduced] (b : P.Base) [Subsingleton (Component b)]
    (C₀ : Component b) (i : b.support) (hci : 2 ≤ rootCoeff b (highestRootOfComp b C₀) i)
    (C' : Component (extBase b C₀ i hci)) :
    (∀ p, (compDynkinType (extBase b C₀ i hci) C').IsBadPrime p → (compDynkinType b C₀).IsBadPrime p) ∧
    (∀ p, (compDynkinType (extBase b C₀ i hci) C').IsTorsionPrime p → (compDynkinType b C₀).IsTorsionPrime p) := by
  classical
  let t := compDynkinType b C₀
  let e := compEquiv b C₀
  let ht := compDynkinType_isCanonical b C₀
  let θ := highestRootOfComp b C₀
  let negθ := P.reflectionPerm θ θ
  let s := compDynkinType (extBase b C₀ i hci) C'
  let e' := compEquiv (extBase b C₀ i hci) C'
  have hmem_case : ∀ a : Fin s.rank,
      (e' a).1.1.1 = negθ ∨ ((e' a).1.1.1 ∈ b.support ∧ (e' a).1.1.1 ≠ i.1) := fun a => by
    have hu := (e' a).1.2
    simp only [extBase, Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.ext_iff] at hu
    rcases hu with h | ⟨⟨j, hj_filt⟩, hj⟩
    · exact Or.inl h
    · have hne : j ≠ i := (Finset.mem_filter.mp hj_filt).2
      have hj' : j.1 = (e' a).1.1.1 := hj
      rw [← hj']; exact Or.inr ⟨j.2, fun h => hne (Subtype.ext h)⟩
  let f : Fin s.rank → Option (Fin t.rank) := fun a =>
    if h : (e' a).1.1.1 = negθ then none
    else some (e.symm ⟨⟨(e' a).1.1.1, ((hmem_case a).resolve_left h).1⟩, Subsingleton.elim _ _⟩)
  have hf_inj : Function.Injective f := fun a₁ a₂ h => by
    dsimp only [f] at h
    split_ifs at h with h1 h2
    · exact e'.injective (Subtype.ext (Subtype.ext (Subtype.ext (h1.trans h2.symm))))
    · have h3 := e.symm.injective (Option.some.inj h)
      have h4 : (e' a₁).1.1.1 = (e' a₂).1.1.1 := congrArg (fun x : compSupport b C₀ => x.1.1) h3
      exact e'.injective (Subtype.ext (Subtype.ext (Subtype.ext h4)))
  have hf_proper : ∃ x : Option (Fin t.rank), x ∉ Set.range f := by
    refine ⟨some (e.symm ⟨i, Subsingleton.elim _ _⟩), ?_⟩
    rintro ⟨a, ha⟩
    dsimp only [f] at ha
    split_ifs at ha with h1
    have h3 := e.symm.injective (Option.some.inj ha)
    have h4 : (e' a).1.1.1 = i.1 := congrArg (fun x : compSupport b C₀ => x.1.1) h3
    exact ((hmem_case a).resolve_left h1).2 h4
  -- Key pairing formulas for `θ` against simple roots `e k`:
  have hC_eq : ∀ k₁ k₂ : Fin t.rank, P.pairing (e k₁).1.1 (e k₂).1.1 = t.cartanMatrix k₁ k₂ := fun k₁ k₂ => by
    have h1 := congrFun (congrFun (compCartan_submatrix_compEquiv b C₀) k₁) k₂
    have hp : P.pairingIn ℤ (e k₁).1.1 (e k₂).1.1 = P.pairing (e k₁).1.1 (e k₂).1.1 :=
      P.algebraMap_pairingIn ℤ _ _
    rw [← hp]; exact h1
  have hsum_all : ∀ g : b.support → ℤ, ∑ l : b.support, g l = ∑ k : Fin t.rank, g (e k).1 := fun g => by
    symm
    exact Finset.sum_bij (fun k _ => (e k).1) (fun _ _ => Finset.mem_univ _)
      (fun k₁ _ k₂ _ h => e.injective (Subtype.ext h))
      (fun l _ => ⟨e.symm ⟨l, Subsingleton.elim _ _⟩, Finset.mem_univ _, by simp⟩)
      (fun _ _ => rfl)
  have hpair_k_θ : ∀ k : Fin t.rank,
      P.pairing (e k).1.1 θ = (t.cartanMatrix *ᵥ fun m => (t.highestCorootCoeff m : ℤ)) k := fun k => by
    rw [← RootPairing.root_coroot_eq_pairing, coroot_eq_sum_corootCoeff b θ, map_sum]
    simp only [map_zsmul, smul_eq_mul, RootPairing.root_coroot_eq_pairing]
    rw [hsum_all (fun l => corootCoeff b θ l * P.pairing (e k).1.1 l.1)]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [(highestRootOfComp_coeffs_eq b C₀).1 m, hC_eq k m, mul_comm]
  have hpair_θ_k : ∀ k : Fin t.rank,
      P.pairing θ (e k).1.1 = (t.dualSymmetriser k : ℤ) *
        (t.cartanMatrix *ᵥ fun m => (t.highestCorootCoeff m : ℤ)) k := fun k => by
    rw [← RootPairing.root_coroot_eq_pairing, root_eq_sum_rootCoeff b θ, map_sum, LinearMap.sum_apply]
    simp only [map_zsmul, LinearMap.smul_apply, smul_eq_mul, RootPairing.root_coroot_eq_pairing]
    rw [hsum_all (fun l => rootCoeff b θ l * P.pairing l.1 (e k).1.1)]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [(highestRootOfComp_coeffs_eq b C₀).2 m, hC_eq m k,
      ← SimpleDynkinType.dualSymmetriser_mul_highestCorootCoeff ht m, Nat.cast_mul]
    have hsym := SimpleDynkinType.dualSymmetriser_mul_cartanMatrix_symm ht m k
    calc ((t.dualSymmetriser m : ℤ) * (t.highestCorootCoeff m : ℤ)) * t.cartanMatrix m k
        = ((t.dualSymmetriser m : ℤ) * t.cartanMatrix m k) * (t.highestCorootCoeff m : ℤ) := by ring
      _ = ((t.dualSymmetriser k : ℤ) * t.cartanMatrix k m) * (t.highestCorootCoeff m : ℤ) := by rw [hsym]
      _ = (t.dualSymmetriser k : ℤ) * (t.cartanMatrix k m * (t.highestCorootCoeff m : ℤ)) := by ring
  have hmat : t.extCartanMatrix.submatrix f f = s.cartanMatrix := by
    ext a₁ a₂
    have h1 := congrFun (congrFun (compCartan_submatrix_compEquiv (extBase b C₀ i hci) C') a₁) a₂
    rw [← h1]
    simp only [Matrix.submatrix_apply, compCartan, RootPairing.Base.cartanMatrix,
      RootPairing.Base.cartanMatrixIn_def]
    have hp_rhs : (restrictSubsystem P (extSubsystem b C₀ i) (isClosedSubsystem_extSubsystem b C₀ i)).pairingIn ℤ
          (e' a₁).1.1 (e' a₂).1.1 = P.pairing (e' a₁).1.1.1 (e' a₂).1.1.1 :=
      (restrictSubsystem P (extSubsystem b C₀ i) (isClosedSubsystem_extSubsystem b C₀ i)).algebraMap_pairingIn ℤ _ _
    rw [hp_rhs]
    dsimp only [f]
    split_ifs with h₁ h₂ h₂
    · simp only [SimpleDynkinType.extCartanMatrix, Matrix.of_apply]
      rw [h₁, h₂, P.pairing_same]
    · simp only [SimpleDynkinType.extCartanMatrix, Matrix.of_apply]
      rw [h₁]
      have hroot_neg : P.pairing negθ (e' a₂).1.1.1 = -P.pairing θ (e' a₂).1.1.1 := by
        rw [← RootPairing.root_coroot_eq_pairing, ← RootPairing.root_coroot_eq_pairing]
        change P.toLinearMap (P.root (P.reflectionPerm θ θ)) _ = _
        rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, map_neg,
          LinearMap.neg_apply]
      rw [hroot_neg]
      let k₂ := e.symm ⟨⟨(e' a₂).1.1.1, ((hmem_case a₂).resolve_left h₂).1⟩, Subsingleton.elim _ _⟩
      have hk₂ : (e k₂).1.1 = (e' a₂).1.1.1 := by simp [k₂]
      change -(t.dualSymmetriser k₂ : ℤ) * (t.cartanMatrix *ᵥ fun k => (t.highestCorootCoeff k : ℤ)) k₂ =
        -P.pairing θ (e' a₂).1.1.1
      rw [← hk₂, hpair_θ_k k₂]; ring
    · simp only [SimpleDynkinType.extCartanMatrix, Matrix.of_apply]
      rw [h₂]
      have hcoroot_neg : P.pairing (e' a₁).1.1.1 negθ = -P.pairing (e' a₁).1.1.1 θ := by
        rw [← RootPairing.root_coroot_eq_pairing, ← RootPairing.root_coroot_eq_pairing]
        change P.toLinearMap _ (P.coroot (P.reflectionPerm θ θ)) = _
        rw [coroot_reflectionPerm_self, map_neg]
      rw [hcoroot_neg]
      let k₁ := e.symm ⟨⟨(e' a₁).1.1.1, ((hmem_case a₁).resolve_left h₁).1⟩, Subsingleton.elim _ _⟩
      have hk₁ : (e k₁).1.1 = (e' a₁).1.1.1 := by simp [k₁]
      change -(t.cartanMatrix *ᵥ fun k => (t.highestCorootCoeff k : ℤ)) k₁ = -P.pairing (e' a₁).1.1.1 θ
      rw [← hk₁, hpair_k_θ k₁]
    · simp only [SimpleDynkinType.extCartanMatrix, Matrix.of_apply]
      let k₁ := e.symm ⟨⟨(e' a₁).1.1.1, ((hmem_case a₁).resolve_left h₁).1⟩, Subsingleton.elim _ _⟩
      let k₂ := e.symm ⟨⟨(e' a₂).1.1.1, ((hmem_case a₂).resolve_left h₂).1⟩, Subsingleton.elim _ _⟩
      have hk₁ : (e k₁).1.1 = (e' a₁).1.1.1 := by simp [k₁]
      have hk₂ : (e k₂).1.1 = (e' a₂).1.1.1 := by simp [k₂]
      rw [← hC_eq k₁ k₂, hk₁, hk₂]
  exact heredity_of_extCartan_submatrix (compDynkinType_isCanonical (extBase b C₀ i hci) C')
    ht hf_inj hf_proper hmat

end ExtendedDynkinHeredity

end GroupScheme

end AlgebraicGeometry
