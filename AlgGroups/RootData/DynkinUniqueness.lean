/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.RootData.DynkinTheorem

/-!
# Uniqueness of the canonical Dynkin type

Canonical Dynkin types whose Cartan matrices agree up to a permutation are equal (`SimpleDynkinType.eq_of_cartanMatrix_submatrix_eq`).
-/

open Matrix Function Relation

namespace AlgebraicGeometry

namespace GroupScheme

section GraphStructure

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ}

/-! ### Uniqueness of the canonical Dynkin type, Root-System Corollary, and Prime Tables -/

/-- Degree of a vertex `i` in the Dynkin graph of `M` is invariant under simultaneous permutation. -/
private lemma card_cartanNhd_submatrix {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (M : Matrix ι₂ ι₂ ℤ) (e : ι₁ ≃ ι₂) (i : ι₁) :
    (cartanNhd (M.submatrix e e) i).card = (cartanNhd M (e i)).card := by
  refine Finset.card_bij (fun x _ => e x) (fun x hx => ?_) (fun x _ y _ h => e.injective h)
    (fun y hy => ?_)
  · rw [mem_cartanNhd_iff] at hx ⊢
    exact ⟨fun h => hx.1 (e.injective h), hx.2⟩
  · refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rw [mem_cartanNhd_iff] at hy ⊢
    refine ⟨fun h => hy.1 (by rw [h, e.apply_symm_apply]), ?_⟩
    simpa [Matrix.submatrix_apply] using hy.2

/-- A canonical Cartan matrix has an entry `-3` only in type `G₂`. -/
lemma SimpleDynkinType.exists_entry_eq_neg_three_iff_of_isCanonical {t : SimpleDynkinType} (ht : t.IsCanonical) :
    (∃ i j, t.cartanMatrix i j = -3) ↔ t = G2 := by
  cases t with
  | G2 => exact ⟨fun _ => rfl, fun _ => ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩⟩
  | F4 =>
    refine ⟨fun ⟨i, j, h⟩ => ?_, fun h => by cases h⟩
    exfalso; fin_cases i <;> fin_cases j <;> revert h <;> decide
  | E6 =>
    refine ⟨fun ⟨i, j, h⟩ => ?_, fun h => by cases h⟩
    exfalso; fin_cases i <;> fin_cases j <;> revert h <;> decide
  | E7 =>
    refine ⟨fun ⟨i, j, h⟩ => ?_, fun h => by cases h⟩
    exfalso; fin_cases i <;> fin_cases j <;> revert h <;> decide
  | E8 =>
    refine ⟨fun ⟨i, j, h⟩ => ?_, fun h => by cases h⟩
    exfalso; fin_cases i <;> fin_cases j <;> revert h <;> decide
  | A n =>
    have hA : ∀ i j : Fin n, CartanMatrix.A n i j ≠ -3 := fun i j => by
      simp only [CartanMatrix.A, Matrix.of_apply]; split_ifs <;> omega
    exact ⟨fun ⟨i, j, h⟩ => absurd h (hA i j), fun h => by cases h⟩
  | B n =>
    have hB : ∀ i j : Fin n, CartanMatrix.B n i j ≠ -3 := fun i j => by
      simp only [CartanMatrix.B, Matrix.of_apply]; split_ifs <;> omega
    exact ⟨fun ⟨i, j, h⟩ => absurd h (hB i j), fun h => by cases h⟩
  | C n =>
    have hC : ∀ i j : Fin n, CartanMatrix.C n i j ≠ -3 := fun i j => by
      simp only [CartanMatrix.C, Matrix.of_apply]; split_ifs <;> omega
    exact ⟨fun ⟨i, j, h⟩ => absurd h (hC i j), fun h => by cases h⟩
  | D n =>
    have hD : ∀ i j : Fin n, CartanMatrix.DBourbaki n i j ≠ -3 := fun i j => by
      simp only [CartanMatrix.DBourbaki, Matrix.of_apply]; split_ifs <;> omega
    exact ⟨fun ⟨i, j, h⟩ => absurd h (hD i j), fun h => by cases h⟩

/-- A canonical Cartan matrix has an entry `-2` only in types `B_n`, `C_n` and `F₄`. -/
lemma SimpleDynkinType.exists_entry_eq_neg_two_iff_of_isCanonical {t : SimpleDynkinType} (ht : t.IsCanonical) :
    (∃ i j, t.cartanMatrix i j = -2) ↔ (∃ n, t = B n) ∨ (∃ n, t = C n) ∨ t = F4 := by
  cases t with
  | A n =>
    have hA : ∀ i j : Fin n, CartanMatrix.A n i j ≠ -2 := fun i j => by
      simp only [CartanMatrix.A, Matrix.of_apply]; split_ifs <;> omega
    exact ⟨fun ⟨i, j, h⟩ => absurd h (hA i j),
      fun h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ | h <;> cases h⟩
  | D n =>
    have hD : ∀ i j : Fin n, CartanMatrix.DBourbaki n i j ≠ -2 := fun i j => by
      simp only [CartanMatrix.DBourbaki, Matrix.of_apply]; split_ifs <;> omega
    exact ⟨fun ⟨i, j, h⟩ => absurd h (hD i j),
      fun h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ | h <;> cases h⟩
  | G2 =>
    refine ⟨fun ⟨i, j, h⟩ => ?_, fun h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ | h <;> cases h⟩
    exfalso; fin_cases i <;> fin_cases j <;> revert h <;> decide
  | E6 =>
    refine ⟨fun ⟨i, j, h⟩ => ?_, fun h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ | h <;> cases h⟩
    exfalso; fin_cases i <;> fin_cases j <;> revert h <;> decide
  | E7 =>
    refine ⟨fun ⟨i, j, h⟩ => ?_, fun h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ | h <;> cases h⟩
    exfalso; fin_cases i <;> fin_cases j <;> revert h <;> decide
  | E8 =>
    refine ⟨fun ⟨i, j, h⟩ => ?_, fun h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ | h <;> cases h⟩
    exfalso; fin_cases i <;> fin_cases j <;> revert h <;> decide
  | F4 => exact ⟨fun _ => Or.inr (Or.inr rfl), fun _ => ⟨⟨1, by decide⟩, ⟨2, by decide⟩, by decide⟩⟩
  | B n =>
    dsimp [IsCanonical] at ht
    refine ⟨fun _ => Or.inl ⟨n, rfl⟩, fun _ => ?_⟩
    change ∃ i j : Fin n, CartanMatrix.B n i j = -2
    refine ⟨⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩, ?_⟩
    simp only [CartanMatrix.B, Matrix.of_apply]
    have hne : (⟨n - 2, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    simp only [hne, ↓reduceIte]; split_ifs <;> omega
  | C n =>
    dsimp [IsCanonical] at ht
    refine ⟨fun _ => Or.inr (Or.inl ⟨n, rfl⟩), fun _ => ?_⟩
    change ∃ i j : Fin n, CartanMatrix.C n i j = -2
    refine ⟨⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩, ?_⟩
    simp only [CartanMatrix.C, Matrix.of_apply]
    have hne : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨n - 2, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    simp only [hne, ↓reduceIte]; split_ifs <;> omega

/-- **Uniqueness of the canonical Dynkin type**: if two canonical simple Dynkin types have
permutation-equivalent Cartan matrices, they are equal. -/
theorem SimpleDynkinType.eq_of_cartanMatrix_submatrix_eq {t₁ t₂ : SimpleDynkinType}
    (ht₁ : t₁.IsCanonical) (ht₂ : t₂.IsCanonical)
    (e : Fin t₁.rank ≃ Fin t₂.rank)
    (he : t₂.cartanMatrix.submatrix e e = t₁.cartanMatrix) : t₁ = t₂ := by
  have hrank : t₁.rank = t₂.rank := by
    have := Fintype.card_congr e; simpa using this
  -- Invariant 1: determinant.
  have hdet : t₁.cartanMatrix.det = t₂.cartanMatrix.det := by
    rw [← he]
    exact Matrix.det_reindex_self e.symm t₂.cartanMatrix
  -- Invariant 2: existence of an entry `-3`.
  have hneg3 : (∃ i j, t₁.cartanMatrix i j = -3) ↔ (∃ i j, t₂.cartanMatrix i j = -3) := by
    constructor
    · rintro ⟨i, j, hij⟩; exact ⟨e i, e j, by rw [← he] at hij; exact hij⟩
    · rintro ⟨i, j, hij⟩; exact ⟨e.symm i, e.symm j, by
        rw [← he]; simpa [Matrix.submatrix_apply] using hij⟩
  -- Invariant 3: existence of an entry `-2` with endpoint degrees `(d₁, d₂)`.
  have hneg2 : ∀ d₁ d₂ : ℕ,
      (∃ i j, t₁.cartanMatrix i j = -2 ∧
        (cartanNhd t₁.cartanMatrix i).card = d₁ ∧ (cartanNhd t₁.cartanMatrix j).card = d₂) ↔
      (∃ i j, t₂.cartanMatrix i j = -2 ∧
        (cartanNhd t₂.cartanMatrix i).card = d₁ ∧ (cartanNhd t₂.cartanMatrix j).card = d₂) := by
    intro d₁ d₂
    constructor
    · rintro ⟨i, j, hij, hd₁, hd₂⟩
      refine ⟨e i, e j, by rw [← he] at hij; exact hij, ?_, ?_⟩
      · rw [← card_cartanNhd_submatrix _ e i, he]; exact hd₁
      · rw [← card_cartanNhd_submatrix _ e j, he]; exact hd₂
    · rintro ⟨i, j, hij, hd₁, hd₂⟩
      refine ⟨e.symm i, e.symm j, by rw [← he]; simpa [Matrix.submatrix_apply] using hij, ?_, ?_⟩
      · rw [← he, card_cartanNhd_submatrix, Equiv.apply_symm_apply]; exact hd₁
      · rw [← he, card_cartanNhd_submatrix, Equiv.apply_symm_apply]; exact hd₂
  -- Helper lemmas classifying the invariants for each canonical type:
  have hhas3 : ∀ {t : SimpleDynkinType}, t.IsCanonical →
      ((∃ i j, t.cartanMatrix i j = -3) ↔ t = G2) :=
    fun ht => SimpleDynkinType.exists_entry_eq_neg_three_iff_of_isCanonical ht
  have hhas2 : ∀ {t : SimpleDynkinType}, t.IsCanonical →
      ((∃ i j, t.cartanMatrix i j = -2) ↔ (∃ n, t = B n) ∨ (∃ n, t = C n) ∨ t = F4) :=
    fun ht => SimpleDynkinType.exists_entry_eq_neg_two_iff_of_isCanonical ht
  -- Helper: distinguish `B n` from `C n` for `n ≥ 3` using the degree of the `-2` row vertex.
  have hB_deg : ∀ {n : ℕ}, 3 ≤ n → ∀ i j : Fin n, CartanMatrix.B n i j = -2 →
      (cartanNhd (CartanMatrix.B n) i).card = 2 := by
    intro n hn i j hij
    have hi_val : i.val = n - 2 := by
      simp only [CartanMatrix.B, Matrix.of_apply] at hij
      split_ifs at hij <;> omega
    have hnhd : cartanNhd (CartanMatrix.B n) i = {⟨n - 3, by omega⟩, ⟨n - 1, by omega⟩} := by
      ext u
      simp only [mem_cartanNhd_iff, cartanAdj, Finset.mem_insert, Finset.mem_singleton,
        CartanMatrix.B, Matrix.of_apply]
      constructor
      · rintro ⟨hne, hnz⟩
        simp only [hne, ↓reduceIte] at hnz
        split_ifs at hnz
        · right; exact Fin.ext (by dsimp; omega)
        · right; exact Fin.ext (by dsimp; omega)
        · left; exact Fin.ext (by dsimp; omega)
        · exact absurd rfl hnz
      · rintro (rfl | rfl)
        · refine ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, ?_⟩
          have hne : i ≠ ⟨n - 3, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          simp only [hne, ↓reduceIte]; split_ifs <;> omega
        · refine ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, ?_⟩
          have hne : i ≠ ⟨n - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          simp only [hne, ↓reduceIte]; split_ifs <;> omega
    rw [hnhd, Finset.card_pair (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
  have hC_deg : ∀ {n : ℕ}, 3 ≤ n → ∀ i j : Fin n, CartanMatrix.C n i j = -2 →
      (cartanNhd (CartanMatrix.C n) i).card = 1 := by
    intro n hn i j hij
    have hi_val : i.val = n - 1 := by
      simp only [CartanMatrix.C, Matrix.of_apply] at hij
      split_ifs at hij <;> omega
    have hnhd : cartanNhd (CartanMatrix.C n) i = {⟨n - 2, by omega⟩} := by
      ext u
      simp only [mem_cartanNhd_iff, cartanAdj, Finset.mem_singleton, CartanMatrix.C, Matrix.of_apply]
      constructor
      · rintro ⟨hne, hnz⟩
        simp only [hne, ↓reduceIte] at hnz
        split_ifs at hnz <;> exact Fin.ext (by dsimp; omega)
      · rintro rfl
        have hne : i ≠ ⟨n - 2, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        refine ⟨hne, ?_⟩
        simp only [hne, ↓reduceIte]; split_ifs <;> omega
    rw [hnhd, Finset.card_singleton]
  -- Now compare all pairs using `hrank`, `hdet`, `hhas3`, `hhas2`, `hB_deg`, `hC_deg`.
  rw [det_cartanMatrix ht₁, det_cartanMatrix ht₂] at hdet
  have hhas2_iff : ((∃ n, t₁ = B n) ∨ (∃ n, t₁ = C n) ∨ t₁ = F4) ↔
      ((∃ n, t₂ = B n) ∨ (∃ n, t₂ = C n) ∨ t₂ = F4) := by
    rw [← hhas2 ht₁, ← hhas2 ht₂]
    constructor
    · rintro ⟨i, j, hij⟩; exact ⟨e i, e j, by rw [← he] at hij; exact hij⟩
    · rintro ⟨i, j, hij⟩; exact ⟨e.symm i, e.symm j, by rw [← he]; simpa [Matrix.submatrix_apply] using hij⟩
  have hhas3_iff : (t₁ = G2) ↔ (t₂ = G2) := by rw [← hhas3 ht₁, ← hhas3 ht₂, hneg3]
  cases t₁ <;> cases t₂
  all_goals dsimp [IsCanonical, rank] at ht₁ ht₂ hrank hdet
  all_goals try rfl
  all_goals try (rw [hrank]; done)
  all_goals try (exfalso; omega)
  all_goals try (exfalso; simp at hhas3_iff; done)
  all_goals try (exfalso; simp at hhas2_iff; done)
  -- Only remaining non-trivial pairs with same rank, same det, same `-2`/`-3` status: `(B n, C m)` (`n = m ≥ 3`).
  · -- `B n` vs `C m` (`n = m ≥ 3`):
    rename_i n m
    exfalso
    subst hrank
    have h2B : ∃ i j, (B n).cartanMatrix i j = -2 :=
      (hhas2 (t := B n) ht₁).mpr (Or.inl ⟨n, rfl⟩)
    obtain ⟨i, j, hij⟩ := h2B
    have hd1 : (cartanNhd (B n).cartanMatrix i).card = 2 := hB_deg ht₂ i j hij
    have ⟨i', j', hij', hd1', _⟩ := (hneg2 2 (cartanNhd (B n).cartanMatrix j).card).mp ⟨i, j, hij, hd1, rfl⟩
    exact absurd (hd1'.symm.trans (hC_deg ht₂ i' j' hij')) (by decide)
  · -- `C n` vs `B m` (`n = m ≥ 3`):
    rename_i n m
    exfalso
    subst hrank
    have h2C : ∃ i j, (C n).cartanMatrix i j = -2 :=
      (hhas2 (t := C n) ht₁).mpr (Or.inr (Or.inl ⟨n, rfl⟩))
    obtain ⟨i, j, hij⟩ := h2C
    have hd1 : (cartanNhd (C n).cartanMatrix i).card = 1 := hC_deg ht₁ i j hij
    have ⟨i', j', hij', hd1', _⟩ := (hneg2 1 (cartanNhd (C n).cartanMatrix j).card).mp ⟨i, j, hij, hd1, rfl⟩
    exact absurd (hd1'.symm.trans (hB_deg ht₁ i' j' hij')) (by decide)

/-- **Dynkin Classification Theorem (Existence and Uniqueness)**: every nonempty indecomposable
finite-type Cartan matrix is permutation-equivalent to the Cartan matrix of a unique canonical
simple Dynkin type. -/
theorem _root_.Matrix.IsFiniteCartan.existsUnique_canonical_type [Nonempty ι]
    (hM : M.IsFiniteCartan) (hI : M.IsIndecomposable) :
    ∃! t : SimpleDynkinType, t.IsCanonical ∧
      ∃ e : Fin t.rank ≃ ι, M.submatrix e e = t.cartanMatrix := by
  obtain ⟨t, ht, e, he⟩ := hM.exists_canonical_type hI
  refine ⟨t, ⟨ht, e, he⟩, ?_⟩
  rintro t' ⟨ht', e', he'⟩
  refine SimpleDynkinType.eq_of_cartanMatrix_submatrix_eq ht' ht (e'.trans e.symm) ?_
  rw [← he, Matrix.submatrix_submatrix]
  convert he' using 2 <;> ext i <;> simp

end GraphStructure

end GroupScheme

end AlgebraicGeometry
