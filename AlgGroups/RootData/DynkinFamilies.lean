/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import Mathlib.LinearAlgebra.Matrix.Cartan.Bonds
import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
import AlgGroups.RootData.PrimeTables

/-!
# The Cartan matrices of the standard Dynkin types

The Cartan matrices of the nine families of Dynkin types are of finite type (`Matrix.IsFiniteCartan`) and indecomposable, and their determinants.
-/

open Matrix Function Relation

/-! ### The Cartan matrix of type `D_n` in Bourbaki's ordering

Up to Mathlib `v4.37.0-rc1`, `CartanMatrix.D n` listed the nodes in Bourbaki's order (a path
`0 — 1 — ⋯ — (n-3)` with the two leaves `n-2`, `n-1` attached to `n-3`). Since `v4.37.1` Mathlib
uses the reverse order (`CartanMatrix.D_eq_submatrix_rev`). This library keeps Bourbaki's order,
which matches the tables it formalises. -/

namespace CartanMatrix

/-- The Cartan matrix of type `D_n` with the nodes in Bourbaki's order (Bourbaki, *Lie Groups and
Lie Algebras, Chapters 4–6*, plate IV): the branch node is `n-3`, the two short leaves `n-2`, `n-1`. -/
def DBourbaki (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    if i = j then 2
    else if n ≤ 2 then 0
    else if i.val + 1 = j.val ∧ j.val + 2 < n then -1
    else if j.val + 1 = i.val ∧ i.val + 2 < n then -1
    else if i.val + 3 = n ∧ (j.val + 2 = n ∨ j.val + 1 = n) then -1
    else if j.val + 3 = n ∧ (i.val + 2 = n ∨ i.val + 1 = n) then -1
    else 0

variable (n : ℕ)

@[simp] theorem DBourbaki_diag (i : Fin n) : DBourbaki n i i = 2 := by
  simp [DBourbaki, Matrix.of_apply]

theorem DBourbaki_off_diag_nonpos (i j : Fin n) (h : i ≠ j) : DBourbaki n i j ≤ 0 := by
  simp only [DBourbaki, Matrix.of_apply]; split_ifs <;> lia

@[simp] theorem DBourbaki_transpose : (DBourbaki n).transpose = DBourbaki n := by
  ext; simp only [DBourbaki, Matrix.transpose_apply, Matrix.of_apply]; grind

theorem DBourbaki_isSymm : (DBourbaki n).IsSymm := DBourbaki_transpose n

theorem DBourbaki_one : DBourbaki 1 = A 1 := by decide

theorem DBourbaki_two : DBourbaki 2 = !![2, 0;
                                         0, 2] := by decide

theorem DBourbaki_three : DBourbaki 3 = !![ 2, -1, -1;
                                           -1,  2,  0;
                                           -1,  0,  2] := by decide

/-- Mathlib's `D_n` is Bourbaki's with the order of the nodes reversed. -/
theorem D_eq_submatrix_rev : D n = (DBourbaki n).submatrix Fin.rev Fin.rev := by
  ext i j
  simp only [D, DBourbaki, Matrix.submatrix_apply, Matrix.of_apply, Fin.ext_iff, Fin.val_rev]
  have := i.isLt; have := j.isLt
  split_ifs <;> omega

end CartanMatrix

namespace AlgebraicGeometry
namespace GroupScheme

namespace SimpleDynkinType

/-- Predicate selecting the canonical non-degenerate simple Dynkin types:
`A_n` (`n ≥ 1`), `B_n` (`n ≥ 2`), `C_n` (`n ≥ 3`), `D_n` (`n ≥ 4`), `G₂`, `F₄`, `E₆`, `E₇`, `E₈`.
Every nonempty indecomposable finite-type Cartan matrix corresponds to a unique canonical type. -/
def IsCanonical : SimpleDynkinType → Prop
  | A n => 1 ≤ n
  | B n => 2 ≤ n
  | C n => 3 ≤ n
  | D n => 4 ≤ n
  | G2 | F4 | E6 | E7 | E8 => True

lemma rank_pos_of_isCanonical {t : SimpleDynkinType} (ht : t.IsCanonical) : 0 < t.rank := by
  cases t with
  | A n | B n | C n | D n => simp [IsCanonical, rank] at ht ⊢; omega
  | G2 | F4 | E6 | E7 | E8 => simp [rank]

/-- The Cartan matrix associated to a simple Dynkin type `t`, as a `t.rank × t.rank` integer matrix
matching Mathlib's `CartanMatrix` definitions. -/
def cartanMatrix : (t : SimpleDynkinType) → Matrix (Fin t.rank) (Fin t.rank) ℤ
  | A n => CartanMatrix.A n
  | B n => CartanMatrix.B n
  | C n => CartanMatrix.C n
  | D n => CartanMatrix.DBourbaki n
  | G2 => CartanMatrix.G₂
  | F4 => CartanMatrix.F₄
  | E6 => CartanMatrix.E 6
  | E7 => CartanMatrix.E 7
  | E8 => CartanMatrix.E 8

end SimpleDynkinType

/-! ### Finite-type, indecomposability, and determinants of the 9 standard families -/

section StandardFamilies

private lemma eq_zero_of_mul_sq_nonpos {a b : ℤ} (ha : 0 < a) (h : a * b ^ 2 ≤ 0) : b = 0 := by
  have h1 : b ^ 2 ≤ 0 := by nlinarith [sq_nonneg b]
  exact sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg b))

/-- Explicit sum-of-squares formula for the quadratic form of `CartanMatrix.A n` (`n ≥ 1`). -/
lemma dotProduct_A_mulVec {n : ℕ} (hn : 0 < n) (x : Fin n → ℤ) :
    x ⬝ᵥ CartanMatrix.A n *ᵥ x =
      x ⟨0, hn⟩ ^ 2 + x ⟨n - 1, by omega⟩ ^ 2 +
        ∑ i : Fin (n - 1), (x ⟨i.val, by omega⟩ - x ⟨i.val + 1, by omega⟩) ^ 2 := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · change x ⬝ᵥ CartanMatrix.A 1 *ᵥ x = _
      simp [CartanMatrix.A_one, dotProduct, mulVec]; ring
    · let y : Fin (m + 1) → ℤ := fun i => x i.castSucc
      have hsub : ∀ i j : Fin (m + 1),
          CartanMatrix.A (m + 2) i.castSucc j.castSucc = CartanMatrix.A (m + 1) i j := fun i j => by
        simp [CartanMatrix.A]
      have hlast_col : ∀ i : Fin (m + 1),
          CartanMatrix.A (m + 2) i.castSucc (Fin.last (m + 1)) =
            if i.val = m then -1 else 0 := by
        intro i
        simp only [CartanMatrix.A, Matrix.of_apply, Fin.castSucc_ne_last, ↓reduceIte,
          Fin.val_castSucc, Fin.val_last]
        by_cases h : i.val = m
        · simp [h]
        · have h2 : ¬ m + 1 + 1 = i.val := by omega
          simp [h, h2]
      have hlast_row : ∀ j : Fin (m + 1),
          CartanMatrix.A (m + 2) (Fin.last (m + 1)) j.castSucc =
            if j.val = m then -1 else 0 := by
        intro j
        have hsym := (CartanMatrix.A_isSymm (m + 2)).apply j.castSucc (Fin.last (m + 1))
        simpa [Matrix.transpose_apply, hlast_col j] using hsym
      have hsplit : x ⬝ᵥ CartanMatrix.A (m + 2) *ᵥ x =
          y ⬝ᵥ CartanMatrix.A (m + 1) *ᵥ y - 2 * x ⟨m, by omega⟩ * x ⟨m + 1, by omega⟩ +
            2 * x ⟨m + 1, by omega⟩ ^ 2 := by
        simp only [dotProduct, mulVec]
        rw [Fin.sum_univ_castSucc (n := m + 1)]
        have hrow_split : ∀ i : Fin (m + 1),
            (∑ j : Fin (m + 2), CartanMatrix.A (m + 2) i.castSucc j * x j) =
              (∑ j : Fin (m + 1), CartanMatrix.A (m + 1) i j * y j) +
                (if i.val = m then (-1 : ℤ) else 0) * x (Fin.last (m + 1)) := by
          intro i
          rw [Fin.sum_univ_castSucc (n := m + 1)]
          congr 1
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [hsub i j]
          · rw [hlast_col i]
        have hlast_split : (∑ j : Fin (m + 2), CartanMatrix.A (m + 2) (Fin.last (m + 1)) j * x j) =
            -x ⟨m, by omega⟩ + 2 * x (Fin.last (m + 1)) := by
          rw [Fin.sum_univ_castSucc (n := m + 1)]
          congr 1
          · simp_rw [hlast_row]
            rw [Finset.sum_eq_single (⟨m, by omega⟩ : Fin (m + 1))]
            · simp [Fin.castSucc]
            · intro j _ hj
              have : j.val ≠ m := fun h => hj (Fin.ext h)
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp [CartanMatrix.A]
        simp_rw [hrow_split, mul_add]
        rw [Finset.sum_add_distrib, hlast_split]
        have hcross : ∑ i : Fin (m + 1),
            x i.castSucc * ((if i.val = m then (-1 : ℤ) else 0) * x (Fin.last (m + 1))) =
            -(x ⟨m, by omega⟩ * x (Fin.last (m + 1))) := by
          rw [Finset.sum_eq_single (⟨m, by omega⟩ : Fin (m + 1))]
          · simp [Fin.castSucc]
          · intro i _ hi
            have : i.val ≠ m := fun h => hi (Fin.ext h)
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hcross]
        have hlast_eq : Fin.last (m + 1) = (⟨m + 1, by omega⟩ : Fin (m + 2)) := rfl
        rw [hlast_eq]; ring
      change x ⬝ᵥ CartanMatrix.A (m + 2) *ᵥ x = _
      rw [hsplit, ih (Nat.succ_pos m) y]
      have hsum_succ : ∑ i : Fin (m + 1),
            (x ⟨i.val, by omega⟩ - x ⟨i.val + 1, by omega⟩) ^ 2 =
          (∑ i : Fin m, (y ⟨i.val, by omega⟩ - y ⟨i.val + 1, by omega⟩) ^ 2) +
            (x ⟨m, by omega⟩ - x ⟨m + 1, by omega⟩) ^ 2 := by
        rw [Fin.sum_univ_castSucc (n := m)]; rfl
      change y ⟨0, Nat.succ_pos m⟩ ^ 2 + y ⟨m, by omega⟩ ^ 2 +
          (∑ i : Fin m, (y ⟨i.val, by omega⟩ - y ⟨i.val + 1, by omega⟩) ^ 2) -
          2 * x ⟨m, by omega⟩ * x ⟨m + 1, by omega⟩ + 2 * x ⟨m + 1, by omega⟩ ^ 2 =
          x ⟨0, by omega⟩ ^ 2 + x ⟨m + 1, by omega⟩ ^ 2 +
          ∑ i : Fin (m + 1), (x ⟨i.val, by omega⟩ - x ⟨i.val + 1, by omega⟩) ^ 2
      rw [hsum_succ]
      have hy0 : y ⟨0, Nat.succ_pos m⟩ = x ⟨0, by omega⟩ := rfl
      have hym : y ⟨m, by omega⟩ = x ⟨m, by omega⟩ := rfl
      rw [hy0, hym]; ring

/-- `CartanMatrix.A n` is a finite-type Cartan matrix for every `n`. -/
theorem isFiniteCartan_A (n : ℕ) : (CartanMatrix.A n).IsFiniteCartan where
  diag i := by simp [CartanMatrix.A]
  offDiag_nonpos i j h := CartanMatrix.A_apply_le_zero_of_ne n i j h
  zero_comm i j := by rw [← (CartanMatrix.A_isSymm n).apply j i]
  exists_posDef' := by
    refine ⟨fun _ => 1, fun _ => zero_lt_one, fun x hx => ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact absurd (Subsingleton.elim x 0) hx
    rw [diagonal_one, Matrix.one_mul, dotProduct_A_mulVec hn x]
    have hsum_nn : 0 ≤ ∑ i : Fin (n - 1),
        (x ⟨i.val, by omega⟩ - x ⟨i.val + 1, by omega⟩) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn : 0 ≤ x ⟨0, hn⟩ ^ 2 + x ⟨n - 1, by omega⟩ ^ 2 +
        ∑ i : Fin (n - 1), (x ⟨i.val, by omega⟩ - x ⟨i.val + 1, by omega⟩) ^ 2 := by
      nlinarith [sq_nonneg (x ⟨0, hn⟩), sq_nonneg (x ⟨n - 1, by omega⟩)]
    refine lt_of_le_of_ne hnn (Ne.symm fun h0 => hx ?_)
    have hzero0 : x ⟨0, hn⟩ = 0 := by nlinarith [sq_nonneg (x ⟨n - 1, by omega⟩)]
    have hsum0 : ∑ i : Fin (n - 1), (x ⟨i.val, by omega⟩ - x ⟨i.val + 1, by omega⟩) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x ⟨0, hn⟩), sq_nonneg (x ⟨n - 1, by omega⟩)]
    have hdiff0 : ∀ i : Fin (n - 1), x ⟨i.val, by omega⟩ = x ⟨i.val + 1, by omega⟩ := fun i =>
      sub_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 i (Finset.mem_univ i)))
    funext ⟨k, hk⟩
    induction k with
    | zero => exact hzero0
    | succ k ih =>
      rw [← hdiff0 ⟨k, by omega⟩]
      exact ih (by omega)

/-- `CartanMatrix.B n` is a finite-type Cartan matrix for every `n`. -/
theorem isFiniteCartan_B (n : ℕ) : (CartanMatrix.B n).IsFiniteCartan where
  diag i := CartanMatrix.B_diag n i
  offDiag_nonpos i j h := CartanMatrix.B_off_diag_nonpos n i j h
  zero_comm i j := by
    simp only [CartanMatrix.B, Matrix.of_apply]
    by_cases hij : i = j
    · simp [hij]
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte]
      split_ifs <;> simp
  exists_posDef' := by
    rcases n with _ | _ | m
    · exact ⟨fun _ => 1, fun _ => zero_lt_one, fun x hx => absurd (Subsingleton.elim x 0) hx⟩
    · change ∃ d : Fin 1 → ℤ, (∀ i, 0 < d i) ∧ ∀ x ≠ 0, 0 < x ⬝ᵥ (diagonal d * CartanMatrix.B 1) *ᵥ x
      rw [CartanMatrix.B_one]; exact (isFiniteCartan_A 1).exists_posDef'
    · change ∃ d : Fin (m + 2) → ℤ, (∀ i, 0 < d i) ∧
        ∀ x ≠ 0, 0 < x ⬝ᵥ (diagonal d * CartanMatrix.B (m + 2)) *ᵥ x
      let d : Fin (m + 2) → ℤ := fun i => if i.val = m + 1 then 2 else 1
      refine ⟨d, fun i => by dsimp [d]; split_ifs <;> omega, fun x hx => ?_⟩
      let y : Fin (m + 1) → ℤ := fun i => x i.castSucc
      have hd_cast : ∀ i : Fin (m + 1), d i.castSucc = 1 := fun i => by
        dsimp [d]; exact ite_eq_right_iff.mpr fun h => absurd h (by omega)
      have hd_last : d (Fin.last (m + 1)) = 2 := by dsimp [d]; simp
      have hsub : ∀ i j : Fin (m + 1),
          CartanMatrix.B (m + 2) i.castSucc j.castSucc = CartanMatrix.A (m + 1) i j := by
        intro i j
        simp only [CartanMatrix.B, CartanMatrix.A, Matrix.of_apply, Fin.castSucc_inj,
          Fin.val_castSucc]
        by_cases hij : i = j
        · simp [hij]
        · simp only [hij, ↓reduceIte]
          by_cases h1 : i.val + 1 = j.val
          · have hne : j.val ≠ m + 1 := by omega
            simp [h1, hne]
          · by_cases h2 : j.val + 1 = i.val <;> simp [h1, h2]
      have hcol : ∀ i : Fin (m + 1),
          CartanMatrix.B (m + 2) i.castSucc (Fin.last (m + 1)) =
            if i.val = m then -2 else 0 := by
        intro i
        simp only [CartanMatrix.B, Matrix.of_apply, Fin.castSucc_ne_last, ↓reduceIte,
          Fin.val_castSucc, Fin.val_last]
        by_cases h : i.val = m
        · simp [h]
        · have h2 : ¬ m + 1 + 1 = i.val := by omega
          simp [h, h2]
      have hrow : ∀ j : Fin (m + 1),
          CartanMatrix.B (m + 2) (Fin.last (m + 1)) j.castSucc =
            if j.val = m then -1 else 0 := by
        intro j
        have hne : Fin.last (m + 1) ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
        simp only [CartanMatrix.B, Matrix.of_apply, hne, ↓reduceIte,
          Fin.val_castSucc, Fin.val_last]
        have h1 : ¬ m + 1 + 1 = j.val := by omega
        by_cases h : j.val = m
        · simp [h]
        · simp [h, h1]
      have hquad : x ⬝ᵥ (diagonal d * CartanMatrix.B (m + 2)) *ᵥ x =
          y ⬝ᵥ CartanMatrix.A (m + 1) *ᵥ y - y ⟨m, by omega⟩ ^ 2 +
            (y ⟨m, by omega⟩ - 2 * x (Fin.last (m + 1))) ^ 2 := by
        simp only [dotProduct, mulVec, diagonal_mul]
        rw [Fin.sum_univ_castSucc (n := m + 1)]
        have htop_row : ∀ i : Fin (m + 1),
            (∑ j : Fin (m + 2), d i.castSucc * CartanMatrix.B (m + 2) i.castSucc j * x j) =
              (∑ j : Fin (m + 1), CartanMatrix.A (m + 1) i j * y j) +
                (if i.val = m then (-2 : ℤ) else 0) * x (Fin.last (m + 1)) := by
          intro i
          rw [Fin.sum_univ_castSucc (n := m + 1)]
          simp_rw [hd_cast i, one_mul]
          congr 1
          · refine Finset.sum_congr rfl fun j _ => ?_; rw [hsub i j]
          · rw [hcol i]
        have hbot_row : (∑ j : Fin (m + 2), d (Fin.last (m + 1)) *
            CartanMatrix.B (m + 2) (Fin.last (m + 1)) j * x j) =
            -2 * y ⟨m, by omega⟩ + 4 * x (Fin.last (m + 1)) := by
          rw [Fin.sum_univ_castSucc (n := m + 1)]
          simp_rw [hd_last]
          congr 1
          · simp_rw [hrow]
            rw [Finset.sum_eq_single (⟨m, by omega⟩ : Fin (m + 1))]
            · simp [y]
            · intro j _ hj
              have : j.val ≠ m := fun h => hj (Fin.ext h)
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [CartanMatrix.B_diag]; ring
        simp_rw [htop_row, mul_add]
        rw [Finset.sum_add_distrib, hbot_row]
        have hcross : ∑ i : Fin (m + 1),
            x i.castSucc * ((if i.val = m then (-2 : ℤ) else 0) * x (Fin.last (m + 1))) =
            -2 * y ⟨m, by omega⟩ * x (Fin.last (m + 1)) := by
          rw [Finset.sum_eq_single (⟨m, by omega⟩ : Fin (m + 1))]
          · simp [y]; ring
          · intro i _ hi
            have : i.val ≠ m := fun h => hi (Fin.ext h)
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hcross]; ring
      rw [hquad, dotProduct_A_mulVec (Nat.succ_pos m) y]
      have hsimp : y ⟨0, Nat.succ_pos m⟩ ^ 2 + y ⟨m + 1 - 1, by omega⟩ ^ 2 +
          (∑ i : Fin (m + 1 - 1), (y ⟨i.val, by omega⟩ - y ⟨i.val + 1, by omega⟩) ^ 2) -
          y ⟨m, by omega⟩ ^ 2 + (y ⟨m, by omega⟩ - 2 * x (Fin.last (m + 1))) ^ 2 =
          y ⟨0, Nat.succ_pos m⟩ ^ 2 +
          (∑ i : Fin m, (y ⟨i.val, by omega⟩ - y ⟨i.val + 1, by omega⟩) ^ 2) +
          (y ⟨m, by omega⟩ - 2 * x (Fin.last (m + 1))) ^ 2 := by
        have hm : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ := Fin.ext rfl
        have hsum_eq : (∑ i : Fin (m + 1 - 1), (y ⟨i.val, by omega⟩ - y ⟨i.val + 1, by omega⟩) ^ 2) =
            ∑ i : Fin m, (y ⟨i.val, by omega⟩ - y ⟨i.val + 1, by omega⟩) ^ 2 := rfl
        rw [hm, hsum_eq]; ring
      rw [hsimp]
      have hsum_nn : 0 ≤ ∑ i : Fin m, (y ⟨i.val, by omega⟩ - y ⟨i.val + 1, by omega⟩) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hnn : 0 ≤ y ⟨0, Nat.succ_pos m⟩ ^ 2 +
          (∑ i : Fin m, (y ⟨i.val, by omega⟩ - y ⟨i.val + 1, by omega⟩) ^ 2) +
          (y ⟨m, by omega⟩ - 2 * x (Fin.last (m + 1))) ^ 2 := by
        nlinarith [sq_nonneg (y ⟨0, Nat.succ_pos m⟩),
          sq_nonneg (y ⟨m, by omega⟩ - 2 * x (Fin.last (m + 1)))]
      refine lt_of_le_of_ne hnn (Ne.symm fun h0 => hx ?_)
      have hy0 : y ⟨0, Nat.succ_pos m⟩ = 0 := by
        nlinarith [sq_nonneg (y ⟨m, by omega⟩ - 2 * x (Fin.last (m + 1)))]
      have hsum0 : ∑ i : Fin m, (y ⟨i.val, by omega⟩ - y ⟨i.val + 1, by omega⟩) ^ 2 = 0 := by
        nlinarith [sq_nonneg (y ⟨0, Nat.succ_pos m⟩),
          sq_nonneg (y ⟨m, by omega⟩ - 2 * x (Fin.last (m + 1)))]
      have hlast0 : y ⟨m, by omega⟩ = 2 * x (Fin.last (m + 1)) := by
        have hsq : (y ⟨m, by omega⟩ - 2 * x (Fin.last (m + 1))) ^ 2 = 0 := by
          nlinarith [sq_nonneg (y ⟨0, Nat.succ_pos m⟩)]
        linarith [sq_eq_zero_iff.mp hsq]
      have hdiff0 : ∀ i : Fin m, y ⟨i.val, by omega⟩ = y ⟨i.val + 1, by omega⟩ := fun i =>
        sub_eq_zero.mp (sq_eq_zero_iff.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 i (Finset.mem_univ i)))
      have hy_zero : ∀ k (hk : k < m + 1), y ⟨k, hk⟩ = 0 := by
        intro k hk
        induction k with
        | zero => exact hy0
        | succ k ih => rw [← hdiff0 ⟨k, by omega⟩]; exact ih (by omega)
      funext i
      refine Fin.lastCases ?_ (fun j => hy_zero j.val j.isLt) i
      have hzm := hy_zero m (by omega)
      change x (Fin.last (m + 1)) = 0
      omega

/-- `CartanMatrix.C n` is a finite-type Cartan matrix for every `n`. -/
theorem isFiniteCartan_C (n : ℕ) : (CartanMatrix.C n).IsFiniteCartan := by
  rw [← CartanMatrix.B_transpose]
  exact (isFiniteCartan_B n).transpose

/-- `CartanMatrix.DBourbaki n` is a finite-type Cartan matrix for every `n`. -/
theorem isFiniteCartan_D (n : ℕ) : (CartanMatrix.DBourbaki n).IsFiniteCartan where
  diag i := CartanMatrix.DBourbaki_diag n i
  offDiag_nonpos i j h := CartanMatrix.DBourbaki_off_diag_nonpos n i j h
  zero_comm i j := by rw [← (CartanMatrix.DBourbaki_isSymm n).apply j i]
  exists_posDef' := by
    rcases n with _ | _ | _ | _ | m
    · exact ⟨fun _ => 1, fun _ => zero_lt_one, fun x hx => absurd (Subsingleton.elim x 0) hx⟩
    · change ∃ d : Fin 1 → ℤ, (∀ i, 0 < d i) ∧ ∀ x ≠ 0, 0 < x ⬝ᵥ (diagonal d * CartanMatrix.DBourbaki 1) *ᵥ x
      rw [CartanMatrix.DBourbaki_one]; exact (isFiniteCartan_A 1).exists_posDef'
    · change ∃ d : Fin 2 → ℤ, (∀ i, 0 < d i) ∧ ∀ x ≠ 0, 0 < x ⬝ᵥ (diagonal d * CartanMatrix.DBourbaki 2) *ᵥ x
      refine ⟨fun _ => 1, fun _ => zero_lt_one, fun x hx => ?_⟩
      rw [CartanMatrix.DBourbaki_two, diagonal_one, Matrix.one_mul]
      have hid : x ⬝ᵥ !![(2 : ℤ), 0; 0, 2] *ᵥ x = 2 * x 0 ^ 2 + 2 * x 1 ^ 2 := by
        simp [dotProduct, mulVec, Fin.sum_univ_two]; ring
      rw [hid]
      have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h; push Not at h
        exact hx (funext fun i => by fin_cases i <;> [exact h.1; exact h.2])
      rcases hne with h | h
      · linarith [sq_pos_of_ne_zero h, sq_nonneg (x 1)]
      · linarith [sq_pos_of_ne_zero h, sq_nonneg (x 0)]
    · change ∃ d : Fin 3 → ℤ, (∀ i, 0 < d i) ∧ ∀ x ≠ 0, 0 < x ⬝ᵥ (diagonal d * CartanMatrix.DBourbaki 3) *ᵥ x
      refine ⟨fun _ => 1, fun _ => zero_lt_one, fun x hx => ?_⟩
      rw [CartanMatrix.DBourbaki_three, diagonal_one, Matrix.one_mul]
      have hid : x ⬝ᵥ !![(2 : ℤ), -1, -1; -1, 2, 0; -1, 0, 2] *ᵥ x =
          (x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
        simp [dotProduct, mulVec, Fin.sum_univ_three]; ring
      rw [hid]
      have hnn : 0 ≤ (x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by positivity
      refine lt_of_le_of_ne hnn (Ne.symm fun h0 => hx ?_)
      have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0 - x 2), sq_nonneg (x 2)]
      have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0 - x 2), sq_nonneg (x 1)]
      have h0' : x 0 = 0 := by nlinarith [sq_nonneg (x 0 - x 2)]
      funext i; fin_cases i <;> assumption
    · change ∃ d : Fin (m + 4) → ℤ, (∀ i, 0 < d i) ∧
        ∀ x ≠ 0, 0 < x ⬝ᵥ (diagonal d * CartanMatrix.DBourbaki (m + 4)) *ᵥ x
      refine ⟨fun _ => 1, fun _ => zero_lt_one, fun x hx => ?_⟩
      rw [diagonal_one, Matrix.one_mul]
      let y : Fin (m + 2) → ℤ := fun i => x ⟨i.val, by omega⟩
      have hsum4 : ∀ f : Fin (m + 4) → ℤ,
          ∑ i : Fin (m + 4), f i =
            (∑ i : Fin (m + 2), f ⟨i.val, by omega⟩) +
              f ⟨m + 2, by omega⟩ + f ⟨m + 3, by omega⟩ := fun f => by
        rw [Fin.sum_univ_castSucc (n := m + 3), Fin.sum_univ_castSucc (n := m + 2)]
        rfl
      have hDD : ∀ i j : Fin (m + 2),
          CartanMatrix.DBourbaki (m + 4) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ =
            CartanMatrix.A (m + 2) i j := by
        intro i j
        simp only [CartanMatrix.DBourbaki, CartanMatrix.A, Matrix.of_apply, Fin.mk.injEq]
        by_cases hij : i.val = j.val
        · have : i = j := Fin.ext hij; simp [this]
        · have hne : i ≠ j := fun h => hij (congrArg Fin.val h)
          simp only [hij, hne, ↓reduceIte]
          split_ifs <;> omega
      have hD_col2 : ∀ i : Fin (m + 2),
          CartanMatrix.DBourbaki (m + 4) ⟨i.val, by omega⟩ ⟨m + 2, by omega⟩ =
            if i.val = m + 1 then -1 else 0 := by
        intro i
        simp only [CartanMatrix.DBourbaki, Matrix.of_apply, Fin.mk.injEq]
        have hne : i.val ≠ m + 2 := by omega
        have hle : ¬ (m + 4 ≤ 2) := by omega
        have h1 : ¬ (i.val + 1 = m + 2 ∧ m + 2 + 2 < m + 4) := by omega
        have h2 : ¬ (m + 2 + 1 = i.val ∧ i.val + 2 < m + 4) := by omega
        have h4 : ¬ (m + 2 + 3 = m + 4 ∧ (i.val + 2 = m + 4 ∨ i.val + 1 = m + 4)) := by omega
        simp only [hne, hle, h1, h2, h4, ↓reduceIte]
        by_cases h : i.val = m + 1
        · simp [h]
        · simp [h]
      have hD_col3 : ∀ i : Fin (m + 2),
          CartanMatrix.DBourbaki (m + 4) ⟨i.val, by omega⟩ ⟨m + 3, by omega⟩ =
            if i.val = m + 1 then -1 else 0 := by
        intro i
        simp only [CartanMatrix.DBourbaki, Matrix.of_apply, Fin.mk.injEq]
        have hne : i.val ≠ m + 3 := by omega
        have hle : ¬ (m + 4 ≤ 2) := by omega
        have h1 : ¬ (i.val + 1 = m + 3 ∧ m + 3 + 2 < m + 4) := by omega
        have h2 : ¬ (m + 3 + 1 = i.val ∧ i.val + 2 < m + 4) := by omega
        have h4 : ¬ (m + 3 + 3 = m + 4 ∧ (i.val + 2 = m + 4 ∨ i.val + 1 = m + 4)) := by omega
        simp only [hne, hle, h1, h2, h4, ↓reduceIte]
        by_cases h : i.val = m + 1
        · simp [h]
        · simp [h]
      have hD_row2 : ∀ j : Fin (m + 2),
          CartanMatrix.DBourbaki (m + 4) ⟨m + 2, by omega⟩ ⟨j.val, by omega⟩ =
            if j.val = m + 1 then -1 else 0 := fun j => by
        have hsym := (CartanMatrix.DBourbaki_isSymm (m + 4)).apply ⟨j.val, by omega⟩ ⟨m + 2, by omega⟩
        simpa [Matrix.transpose_apply, hD_col2 j] using hsym
      have hD_row3 : ∀ j : Fin (m + 2),
          CartanMatrix.DBourbaki (m + 4) ⟨m + 3, by omega⟩ ⟨j.val, by omega⟩ =
            if j.val = m + 1 then -1 else 0 := fun j => by
        have hsym := (CartanMatrix.DBourbaki_isSymm (m + 4)).apply ⟨j.val, by omega⟩ ⟨m + 3, by omega⟩
        simpa [Matrix.transpose_apply, hD_col3 j] using hsym
      have hD22 : CartanMatrix.DBourbaki (m + 4) ⟨m + 2, by omega⟩ ⟨m + 2, by omega⟩ = 2 :=
        CartanMatrix.DBourbaki_diag (m + 4) _
      have hD33 : CartanMatrix.DBourbaki (m + 4) ⟨m + 3, by omega⟩ ⟨m + 3, by omega⟩ = 2 :=
        CartanMatrix.DBourbaki_diag (m + 4) _
      have hD23 : CartanMatrix.DBourbaki (m + 4) ⟨m + 2, by omega⟩ ⟨m + 3, by omega⟩ = 0 := by
        simp only [CartanMatrix.DBourbaki, Matrix.of_apply, Fin.mk.injEq]
        split_ifs <;> omega
      have hD32 : CartanMatrix.DBourbaki (m + 4) ⟨m + 3, by omega⟩ ⟨m + 2, by omega⟩ = 0 := by
        have hsym := (CartanMatrix.DBourbaki_isSymm (m + 4)).apply ⟨m + 2, by omega⟩ ⟨m + 3, by omega⟩
        simpa [Matrix.transpose_apply, hD23] using hsym
      have hquad : x ⬝ᵥ CartanMatrix.DBourbaki (m + 4) *ᵥ x =
          y ⬝ᵥ CartanMatrix.A (m + 2) *ᵥ y -
            2 * y ⟨m + 1, by omega⟩ * x ⟨m + 2, by omega⟩ -
            2 * y ⟨m + 1, by omega⟩ * x ⟨m + 3, by omega⟩ +
            2 * x ⟨m + 2, by omega⟩ ^ 2 + 2 * x ⟨m + 3, by omega⟩ ^ 2 := by
        simp only [dotProduct, mulVec]
        rw [hsum4]
        simp_rw [hsum4, hDD, hD_col2, hD_col3, hD_row2, hD_row3, hD22, hD33, hD23, hD32]
        have hsum_top : ∑ i : Fin (m + 2), x ⟨i.val, by omega⟩ *
            ((∑ j : Fin (m + 2), CartanMatrix.A (m + 2) i j * x ⟨j.val, by omega⟩) +
              (if i.val = m + 1 then (-1 : ℤ) else 0) * x ⟨m + 2, by omega⟩ +
              (if i.val = m + 1 then (-1 : ℤ) else 0) * x ⟨m + 3, by omega⟩) =
            (∑ i : Fin (m + 2), y i * ∑ j : Fin (m + 2), CartanMatrix.A (m + 2) i j * y j) -
              y ⟨m + 1, by omega⟩ * x ⟨m + 2, by omega⟩ -
              y ⟨m + 1, by omega⟩ * x ⟨m + 3, by omega⟩ := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          have hs1 : ∑ i : Fin (m + 2), x ⟨i.val, by omega⟩ *
              ((if i.val = m + 1 then (-1 : ℤ) else 0) * x ⟨m + 2, by omega⟩) =
              -(y ⟨m + 1, by omega⟩ * x ⟨m + 2, by omega⟩) := by
            rw [Finset.sum_eq_single (⟨m + 1, by omega⟩ : Fin (m + 2))]
            · simp [y]
            · intro i _ hi
              have : i.val ≠ m + 1 := fun h => hi (Fin.ext h)
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hs2 : ∑ i : Fin (m + 2), x ⟨i.val, by omega⟩ *
              ((if i.val = m + 1 then (-1 : ℤ) else 0) * x ⟨m + 3, by omega⟩) =
              -(y ⟨m + 1, by omega⟩ * x ⟨m + 3, by omega⟩) := by
            rw [Finset.sum_eq_single (⟨m + 1, by omega⟩ : Fin (m + 2))]
            · simp [y]
            · intro i _ hi
              have : i.val ≠ m + 1 := fun h => hi (Fin.ext h)
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hs1, hs2]; rfl
        have hs_r2 : ∑ j : Fin (m + 2), (if j.val = m + 1 then (-1 : ℤ) else 0) *
            x ⟨j.val, by omega⟩ = -y ⟨m + 1, by omega⟩ := by
          rw [Finset.sum_eq_single (⟨m + 1, by omega⟩ : Fin (m + 2))]
          · simp [y]
          · intro j _ hj
            have : j.val ≠ m + 1 := fun h => hj (Fin.ext h)
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum_top, hs_r2]; ring
      have h2q : 2 * (x ⬝ᵥ CartanMatrix.DBourbaki (m + 4) *ᵥ x) =
          2 * y ⟨0, by omega⟩ ^ 2 +
          2 * (∑ i : Fin (m + 1), (y ⟨i.val, by omega⟩ - y ⟨i.val + 1, by omega⟩) ^ 2) +
          (y ⟨m + 1, by omega⟩ - 2 * x ⟨m + 2, by omega⟩) ^ 2 +
          (y ⟨m + 1, by omega⟩ - 2 * x ⟨m + 3, by omega⟩) ^ 2 := by
        rw [hquad, dotProduct_A_mulVec (by omega : 0 < m + 2) y]
        have hm1 : (⟨m + 2 - 1, by omega⟩ : Fin (m + 2)) = ⟨m + 1, by omega⟩ := Fin.ext rfl
        have hsum_eq : (∑ i : Fin (m + 2 - 1), (y ⟨i.val, by omega⟩ - y ⟨i.val + 1, by omega⟩) ^ 2) =
            ∑ i : Fin (m + 1), (y ⟨i.val, by omega⟩ - y ⟨i.val + 1, by omega⟩) ^ 2 := rfl
        rw [hm1, hsum_eq]; ring
      have hsum_nn : 0 ≤ ∑ i : Fin (m + 1),
          (y ⟨i.val, by omega⟩ - y ⟨i.val + 1, by omega⟩) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h2nn : 0 ≤ 2 * (x ⬝ᵥ CartanMatrix.DBourbaki (m + 4) *ᵥ x) := by
        rw [h2q]
        nlinarith [sq_nonneg (y ⟨0, by omega⟩),
          sq_nonneg (y ⟨m + 1, by omega⟩ - 2 * x ⟨m + 2, by omega⟩),
          sq_nonneg (y ⟨m + 1, by omega⟩ - 2 * x ⟨m + 3, by omega⟩)]
      by_contra hle
      have h2zero : 2 * (x ⬝ᵥ CartanMatrix.DBourbaki (m + 4) *ᵥ x) = 0 := by omega
      rw [h2q] at h2zero
      have hy0 : y ⟨0, by omega⟩ = 0 := eq_zero_of_mul_sq_nonpos two_pos (by
        linarith [sq_nonneg (y ⟨m + 1, by omega⟩ - 2 * x ⟨m + 2, by omega⟩),
          sq_nonneg (y ⟨m + 1, by omega⟩ - 2 * x ⟨m + 3, by omega⟩)])
      have hsum0 : ∑ i : Fin (m + 1),
          (y ⟨i.val, by omega⟩ - y ⟨i.val + 1, by omega⟩) ^ 2 = 0 := by
        linarith [sq_nonneg (y ⟨0, by omega⟩),
          sq_nonneg (y ⟨m + 1, by omega⟩ - 2 * x ⟨m + 2, by omega⟩),
          sq_nonneg (y ⟨m + 1, by omega⟩ - 2 * x ⟨m + 3, by omega⟩)]
      have hsq2 : y ⟨m + 1, by omega⟩ - 2 * x ⟨m + 2, by omega⟩ = 0 :=
        eq_zero_of_mul_sq_nonpos one_pos (by
          linarith [sq_nonneg (y ⟨0, by omega⟩),
            sq_nonneg (y ⟨m + 1, by omega⟩ - 2 * x ⟨m + 3, by omega⟩)])
      have hsq3 : y ⟨m + 1, by omega⟩ - 2 * x ⟨m + 3, by omega⟩ = 0 :=
        eq_zero_of_mul_sq_nonpos one_pos (by
          linarith [sq_nonneg (y ⟨0, by omega⟩),
            sq_nonneg (y ⟨m + 1, by omega⟩ - 2 * x ⟨m + 2, by omega⟩)])
      have hdiff0 : ∀ i : Fin (m + 1), y ⟨i.val, by omega⟩ = y ⟨i.val + 1, by omega⟩ := fun i =>
        sub_eq_zero.mp (sq_eq_zero_iff.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 i (Finset.mem_univ i)))
      have hy_zero : ∀ k (hk : k < m + 2), y ⟨k, hk⟩ = 0 := by
        intro k hk
        induction k with
        | zero => exact hy0
        | succ k ih => rw [← hdiff0 ⟨k, by omega⟩]; exact ih (by omega)
      have hx2 : x ⟨m + 2, by omega⟩ = 0 := by have := hy_zero (m + 1) (by omega); omega
      have hx3 : x ⟨m + 3, by omega⟩ = 0 := by have := hy_zero (m + 1) (by omega); omega
      apply hx
      funext ⟨k, hk⟩
      by_cases hk2 : k < m + 2
      · exact hy_zero k hk2
      · by_cases hk3 : k = m + 2
        · subst hk3; exact hx2
        · have : k = m + 3 := by omega
          subst this; exact hx3

/-- `CartanMatrix.G₂` is a finite-type Cartan matrix. -/
theorem isFiniteCartan_G₂ : CartanMatrix.G₂.IsFiniteCartan where
  diag := CartanMatrix.G₂_diag
  offDiag_nonpos := CartanMatrix.G₂_off_diag_nonpos
  zero_comm i j := by fin_cases i <;> fin_cases j <;> decide
  exists_posDef' := by
    refine ⟨![1, 3], fun i => by fin_cases i <;> decide, fun x hx => ?_⟩
    simp only [CartanMatrix.G₂, dotProduct, mulVec, diagonal_mul, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have h2 : 2 * (x 0 * (1 * 2 * x 0 + 1 * -3 * x 1) +
        x 1 * (3 * -1 * x 0 + 3 * 2 * x 1)) = (2 * x 0 - 3 * x 1) ^ 2 + 3 * x 1 ^ 2 := by ring
    by_contra hle
    have hle' : (2 * x 0 - 3 * x 1) ^ 2 + 3 * x 1 ^ 2 ≤ 0 := by linarith
    have h1 : x 1 = 0 := eq_zero_of_mul_sq_nonpos (by omega : (0 : ℤ) < 3)
      (by linarith [sq_nonneg (2 * x 0 - 3 * x 1)])
    have h01 : 2 * x 0 - 3 * x 1 = 0 := eq_zero_of_mul_sq_nonpos one_pos
      (by linarith [sq_nonneg (x 1)])
    have h0 : x 0 = 0 := by omega
    exact hx (funext fun i => by fin_cases i <;> assumption)

/-- `CartanMatrix.F₄` is a finite-type Cartan matrix. -/
theorem isFiniteCartan_F₄ : CartanMatrix.F₄.IsFiniteCartan where
  diag := CartanMatrix.F₄_diag
  offDiag_nonpos := CartanMatrix.F₄_off_diag_nonpos
  zero_comm i j := by fin_cases i <;> fin_cases j <;> decide
  exists_posDef' := by
    refine ⟨![1, 1, 2, 2], fun i => by fin_cases i <;> decide, fun x hx => ?_⟩
    have h6 : 6 * (x ⬝ᵥ (diagonal ![1, 1, 2, 2] * CartanMatrix.F₄) *ᵥ x) =
        3 * (2 * x 0 - x 1) ^ 2 + (3 * x 1 - 4 * x 2) ^ 2 +
          2 * (2 * x 2 - 3 * x 3) ^ 2 + 6 * x 3 ^ 2 := by
      simp [CartanMatrix.F₄, dotProduct, mulVec, diagonal_mul, Fin.sum_univ_four]; ring
    by_contra hle
    have h6_le : 3 * (2 * x 0 - x 1) ^ 2 + (3 * x 1 - 4 * x 2) ^ 2 +
        2 * (2 * x 2 - 3 * x 3) ^ 2 + 6 * x 3 ^ 2 ≤ 0 := by linarith
    have hs0 := sq_nonneg (2 * x 0 - x 1)
    have hs1 := sq_nonneg (3 * x 1 - 4 * x 2)
    have hs2 := sq_nonneg (2 * x 2 - 3 * x 3)
    have hs3 := sq_nonneg (x 3)
    have h3 : x 3 = 0 := eq_zero_of_mul_sq_nonpos (by omega : (0 : ℤ) < 6) (by linarith)
    have h23 : 2 * x 2 - 3 * x 3 = 0 := eq_zero_of_mul_sq_nonpos two_pos (by linarith)
    have h12 : 3 * x 1 - 4 * x 2 = 0 := eq_zero_of_mul_sq_nonpos one_pos (by linarith)
    have h01 : 2 * x 0 - x 1 = 0 := eq_zero_of_mul_sq_nonpos (by omega : (0 : ℤ) < 3) (by linarith)
    have h2 : x 2 = 0 := by omega
    have h1 : x 1 = 0 := by omega
    have h0 : x 0 = 0 := by omega
    exact hx (funext fun i => by fin_cases i <;> assumption)

/-- `CartanMatrix.E 8` is a finite-type Cartan matrix. -/
theorem isFiniteCartan_E8 : (CartanMatrix.E 8).IsFiniteCartan where
  diag := CartanMatrix.E_diag 8
  offDiag_nonpos := CartanMatrix.E_off_diag_nonpos 8
  zero_comm i j := by rw [← (CartanMatrix.E_isSymm 8).apply j i]
  exists_posDef' := by
    refine ⟨fun _ => 1, fun _ => zero_lt_one, fun x hx => ?_⟩
    rw [diagonal_one, Matrix.one_mul]
    simpa using (CartanMatrix.posDef_E_iff.2 le_rfl).dotProduct_mulVec_pos hx

/-- `CartanMatrix.E 7` is a finite-type Cartan matrix (principal submatrix of `E 8`). -/
theorem isFiniteCartan_E7 : (CartanMatrix.E 7).IsFiniteCartan := by
  have hsub : (CartanMatrix.E 8).submatrix Fin.castSucc Fin.castSucc = CartanMatrix.E 7 := by
    ext i j; simp [CartanMatrix.E]
  rw [← hsub]
  exact isFiniteCartan_E8.submatrix (Fin.castSucc_injective 7)

/-- `CartanMatrix.E 6` is a finite-type Cartan matrix (principal submatrix of `E 7`). -/
theorem isFiniteCartan_E6 : (CartanMatrix.E 6).IsFiniteCartan := by
  have hsub : (CartanMatrix.E 7).submatrix Fin.castSucc Fin.castSucc = CartanMatrix.E 6 := by
    ext i j; simp [CartanMatrix.E]
  rw [← hsub]
  exact isFiniteCartan_E7.submatrix (Fin.castSucc_injective 6)

theorem SimpleDynkinType.isFiniteCartan_cartanMatrix (t : SimpleDynkinType) :
    t.cartanMatrix.IsFiniteCartan := by
  cases t with
  | A n => exact isFiniteCartan_A n
  | B n => exact isFiniteCartan_B n
  | C n => exact isFiniteCartan_C n
  | D n => exact isFiniteCartan_D n
  | G2 => exact isFiniteCartan_G₂
  | F4 => exact isFiniteCartan_F₄
  | E6 => exact isFiniteCartan_E6
  | E7 => exact isFiniteCartan_E7
  | E8 => exact isFiniteCartan_E8

/-! #### Indecomposability of the 9 standard families -/

private lemma reflTransGen_fin_step {n : ℕ} {R : Fin n → Fin n → Prop}
    (hstep : ∀ i : Fin n, ∀ h : i.val + 1 < n, R i ⟨i.val + 1, h⟩ ∧ R ⟨i.val + 1, h⟩ i) :
    ∀ i j : Fin n, ReflTransGen R i j := by
  have hup : ∀ a b : ℕ, ∀ (ha : a < n) (hb : b < n), a ≤ b →
      ReflTransGen R ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b ha hb hab
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; exact ReflTransGen.refl
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact ReflTransGen.refl
      · exact (ih (by omega) (by omega)).tail (hstep ⟨b, by omega⟩ hb).1
  have hdn : ∀ a b : ℕ, ∀ (ha : a < n) (hb : b < n), b ≤ a →
      ReflTransGen R ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b ha hb hba
    induction a with
    | zero =>
      have : b = 0 := by omega
      subst this; exact ReflTransGen.refl
    | succ a ih =>
      rcases eq_or_lt_of_le hba with rfl | hlt
      · exact ReflTransGen.refl
      · exact ReflTransGen.head (hstep ⟨a, by omega⟩ ha).2 (ih (by omega) (by omega))
  intro ⟨a, ha⟩ ⟨b, hb⟩
  rcases le_total a b with h | h
  · exact hup a b ha hb h
  · exact hdn a b ha hb h

theorem isIndecomposable_A (n : ℕ) : (CartanMatrix.A n).IsIndecomposable := by
  rw [isIndecomposable_iff_reflTransGen]
  refine reflTransGen_fin_step fun i hi => ?_
  have hne : i ≠ ⟨i.val + 1, hi⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
  constructor <;> simp [CartanMatrix.A, hne, hne.symm]

theorem isIndecomposable_B (n : ℕ) : (CartanMatrix.B n).IsIndecomposable := by
  rw [isIndecomposable_iff_reflTransGen]
  refine reflTransGen_fin_step fun i hi => ?_
  have hne : i ≠ ⟨i.val + 1, hi⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
  constructor
  · simp only [CartanMatrix.B, Matrix.of_apply, hne, ↓reduceIte]
    split_ifs <;> decide
  · simp only [CartanMatrix.B, Matrix.of_apply, hne.symm, ↓reduceIte]
    have h1 : ¬ (i.val + 1 + 1 = i.val) := by omega
    simp [h1]

theorem isIndecomposable_C (n : ℕ) : (CartanMatrix.C n).IsIndecomposable := by
  rw [isIndecomposable_iff_reflTransGen]
  refine reflTransGen_fin_step fun i hi => ?_
  have hne : i ≠ ⟨i.val + 1, hi⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
  constructor
  · simp [CartanMatrix.C, hne]
  · simp only [CartanMatrix.C, Matrix.of_apply, hne.symm, ↓reduceIte]
    have h1 : ¬ (i.val + 1 + 1 = i.val) := by omega
    simp only [h1, ↓reduceIte]
    split_ifs <;> decide

lemma reflTransGen_symm {α : Type*} {R : α → α → Prop}
    (hsymm : ∀ a b, R a b → R b a) {a b : α} (h : ReflTransGen R a b) :
    ReflTransGen R b a := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hbc ih => exact ReflTransGen.head (hsymm _ _ hbc) ih

theorem isIndecomposable_D {n : ℕ} (hn : 4 ≤ n) : (CartanMatrix.DBourbaki n).IsIndecomposable := by
  rw [isIndecomposable_iff_reflTransGen]
  have hsymm : ∀ a b : Fin n, CartanMatrix.DBourbaki n a b ≠ 0 → CartanMatrix.DBourbaki n b a ≠ 0 := fun a b h => by
    rwa [← (CartanMatrix.DBourbaki_isSymm n).apply b a]
  have hadj_chain : ∀ k (hk : k + 3 < n),
      CartanMatrix.DBourbaki n ⟨k, by omega⟩ ⟨k + 1, by omega⟩ ≠ 0 := by
    intro k hk
    have hne : (⟨k, by omega⟩ : Fin n) ≠ ⟨k + 1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    have h2 : ¬ n ≤ 2 := by omega
    have h3 : k + 1 + 2 < n := by omega
    simp [CartanMatrix.DBourbaki, hne, h2, h3]
  have hadj_leaf1 : CartanMatrix.DBourbaki n ⟨n - 3, by omega⟩ ⟨n - 2, by omega⟩ ≠ 0 := by
    have hne : (⟨n - 3, by omega⟩ : Fin n) ≠ ⟨n - 2, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    simp only [CartanMatrix.DBourbaki, Matrix.of_apply, hne, ↓reduceIte]
    split_ifs <;> omega
  have hadj_leaf2 : CartanMatrix.DBourbaki n ⟨n - 3, by omega⟩ ⟨n - 1, by omega⟩ ≠ 0 := by
    have hne : (⟨n - 3, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    simp only [CartanMatrix.DBourbaki, Matrix.of_apply, hne, ↓reduceIte]
    split_ifs <;> omega
  have hto : ∀ i : Fin n, ReflTransGen (fun a b => CartanMatrix.DBourbaki n a b ≠ 0) i ⟨n - 3, by omega⟩ := by
    intro ⟨k, hk⟩
    by_cases hk2 : k = n - 2
    · subst hk2; exact ReflTransGen.single (hsymm _ _ hadj_leaf1)
    · by_cases hk1 : k = n - 1
      · subst hk1; exact ReflTransGen.single (hsymm _ _ hadj_leaf2)
      · have hle : k ≤ n - 3 := by omega
        have hwalk : ∀ d : ℕ, ∀ j (hj : j ≤ n - 3), n - 3 - j = d →
            ReflTransGen (fun a b => CartanMatrix.DBourbaki n a b ≠ 0) ⟨j, by omega⟩ ⟨n - 3, by omega⟩ := by
          intro d
          induction d with
          | zero =>
            intro j hj hd
            have : j = n - 3 := by omega
            subst this; exact ReflTransGen.refl
          | succ d ih =>
            intro j hj hd
            exact ReflTransGen.head (hadj_chain j (by omega)) (ih (j + 1) (by omega) (by omega))
        exact hwalk (n - 3 - k) k hle rfl
  intro i j
  exact (hto i).trans (reflTransGen_symm hsymm (hto j))

theorem SimpleDynkinType.isIndecomposable_cartanMatrix {t : SimpleDynkinType}
    (ht : t.IsCanonical) : t.cartanMatrix.IsIndecomposable := by
  cases t with
  | A n => exact isIndecomposable_A n
  | B n => exact isIndecomposable_B n
  | C n => exact isIndecomposable_C n
  | D n => exact isIndecomposable_D ht
  | G2 => exact CartanMatrix.isIndecomposable_G₂
  | F4 => exact CartanMatrix.isIndecomposable_F₄
  | E6 => exact CartanMatrix.isIndecomposable_E_six
  | E7 => exact CartanMatrix.isIndecomposable_E_seven
  | E8 => exact CartanMatrix.isIndecomposable_E_eight

/-! #### Determinants of the classical Cartan matrices -/

/-- Determinant recursion for tridiagonal `A n`: `det (A (n + 2)) = 2 * det (A (n + 1)) - det (A n)`. -/
private lemma det_A_add_two (n : ℕ) :
    (CartanMatrix.A (n + 2)).det =
      2 * (CartanMatrix.A (n + 1)).det - (CartanMatrix.A n).det := by
  rw [Matrix.det_succ_row (CartanMatrix.A (n + 2)) (Fin.last (n + 1)), Fin.sum_univ_castSucc]
  have hdiag : CartanMatrix.A (n + 2) (Fin.last (n + 1)) (Fin.last (n + 1)) = 2 := by
    simp [CartanMatrix.A]
  have hsub_last : (CartanMatrix.A (n + 2)).submatrix (Fin.last (n + 1)).succAbove
      (Fin.last (n + 1)).succAbove = CartanMatrix.A (n + 1) := by
    ext i j; simp [CartanMatrix.A, Fin.succAbove_last]
  have hrow : ∀ j : Fin (n + 1),
      CartanMatrix.A (n + 2) (Fin.last (n + 1)) j.castSucc =
        if j = Fin.last n then -1 else 0 := by
    intro j
    have hne : Fin.last (n + 1) ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
    simp only [CartanMatrix.A, Matrix.of_apply, hne, ↓reduceIte, Fin.val_last, Fin.val_castSucc]
    by_cases hj : j = Fin.last n
    · subst hj; simp
    · have hval : j.val ≠ n := fun h => hj (Fin.ext h)
      simp only [hj, ↓reduceIte]
      split_ifs <;> omega
  rw [Finset.sum_eq_single_of_mem (Fin.last n) (Finset.mem_univ _)]
  · rw [hrow (Fin.last n), ite_eq_left_iff.mpr (fun h => absurd rfl h), hdiag, hsub_last]
    set M := (CartanMatrix.A (n + 2)).submatrix (Fin.last (n + 1)).succAbove
      (Fin.last n).castSucc.succAbove
    have hM_det : M.det = -(CartanMatrix.A n).det := by
      rw [Matrix.det_succ_column M (Fin.last n)]
      have hM_col : ∀ i : Fin (n + 1),
          M i (Fin.last n) = if i = Fin.last n then -1 else 0 := by
        intro i
        dsimp only [M]
        rw [Matrix.submatrix_apply, Fin.succAbove_last]
        have hs : (Fin.last n).castSucc.succAbove (Fin.last n) = Fin.last (n + 1) := by
          ext; simp [Fin.succAbove]
        rw [hs]
        simp only [CartanMatrix.A, Matrix.of_apply, Fin.castSucc_ne_last, ↓reduceIte,
          Fin.val_castSucc, Fin.val_last]
        by_cases hi : i = Fin.last n
        · subst hi; simp
        · have hval : i.val ≠ n := fun h => hi (Fin.ext h)
          simp only [hi, ↓reduceIte]
          split_ifs <;> omega
      rw [Finset.sum_eq_single_of_mem (Fin.last n) (Finset.mem_univ _)]
      · rw [hM_col (Fin.last n), ite_eq_left_iff.mpr (fun h => absurd rfl h)]
        have hM_sub : M.submatrix (Fin.last n).succAbove (Fin.last n).succAbove =
            CartanMatrix.A n := by
          ext i j
          dsimp only [M]
          simp only [Matrix.submatrix_apply, Fin.succAbove_last]
          have hs : (Fin.last n).castSucc.succAbove j.castSucc = j.castSucc.castSucc := by
            ext; simp [Fin.succAbove, Fin.lt_def]
          rw [hs]
          simp [CartanMatrix.A]
        rw [hM_sub, Fin.val_last, show n + n = 2 * n by omega, Even.neg_one_pow ⟨n, by ring⟩]
        ring
      · intro i _ hi
        rw [hM_col i, ite_eq_right_iff.mpr (fun h => absurd h hi)]; ring
    rw [hM_det]
    simp only [Fin.val_last, Fin.val_castSucc]
    rw [show n + 1 + n = 2 * n + 1 by omega, show n + 1 + (n + 1) = 2 * (n + 1) by omega,
      Odd.neg_one_pow ⟨n, by ring⟩, Even.neg_one_pow ⟨n + 1, by ring⟩]
    ring
  · intro j _ hj
    rw [hrow j, ite_eq_right_iff.mpr (fun h => absurd h hj)]; ring

theorem det_A (n : ℕ) : (CartanMatrix.A n).det = n + 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Matrix.det_isEmpty]
  | one => rw [CartanMatrix.A_one]; decide
  | more n ih0 ih1 =>
    rw [det_A_add_two n, ih1, ih0]
    push_cast; ring

theorem det_B {n : ℕ} (hn : 1 ≤ n) : (CartanMatrix.B n).det = 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rcases m with _ | m
  · change (CartanMatrix.B 1).det = 2
    rw [CartanMatrix.B_one, CartanMatrix.A_one]; decide
  · change (CartanMatrix.B (m + 2)).det = 2
    rw [Matrix.det_succ_row (CartanMatrix.B (m + 2)) (Fin.last (m + 1)), Fin.sum_univ_castSucc]
    have hdiag : CartanMatrix.B (m + 2) (Fin.last (m + 1)) (Fin.last (m + 1)) = 2 :=
      CartanMatrix.B_diag _ _
    have hsub_last : (CartanMatrix.B (m + 2)).submatrix (Fin.last (m + 1)).succAbove
        (Fin.last (m + 1)).succAbove = CartanMatrix.A (m + 1) := by
      ext i j
      simp only [Matrix.submatrix_apply, Fin.succAbove_last, CartanMatrix.B, CartanMatrix.A,
        Matrix.of_apply, Fin.castSucc_inj, Fin.val_castSucc]
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ↓reduceIte]
        by_cases h1 : i.val + 1 = j.val
        · have hne : j.val ≠ m + 1 := by omega
          simp [h1, hne]
        · by_cases h2 : j.val + 1 = i.val <;> simp [h1, h2]
    have hrow : ∀ j : Fin (m + 1),
        CartanMatrix.B (m + 2) (Fin.last (m + 1)) j.castSucc =
          if j = Fin.last m then -1 else 0 := by
      intro j
      have hne : Fin.last (m + 1) ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
      simp only [CartanMatrix.B, Matrix.of_apply, hne, ↓reduceIte, Fin.val_last, Fin.val_castSucc]
      by_cases hj : j = Fin.last m
      · subst hj; simp only [↓reduceIte, Fin.val_last]; split_ifs <;> omega
      · have hval : j.val ≠ m := fun h => hj (Fin.ext h)
        simp only [hj, ↓reduceIte]; split_ifs <;> omega
    rw [Finset.sum_eq_single_of_mem (Fin.last m) (Finset.mem_univ _)]
    · rw [hrow (Fin.last m), ite_eq_left_iff.mpr (fun h => absurd rfl h), hdiag, hsub_last]
      set M := (CartanMatrix.B (m + 2)).submatrix (Fin.last (m + 1)).succAbove
        (Fin.last m).castSucc.succAbove
      have hM_det : M.det = -2 * (CartanMatrix.A m).det := by
        rw [Matrix.det_succ_column M (Fin.last m)]
        have hM_col : ∀ i : Fin (m + 1),
            M i (Fin.last m) = if i = Fin.last m then -2 else 0 := by
          intro i
          dsimp only [M]
          rw [Matrix.submatrix_apply, Fin.succAbove_last]
          have hs : (Fin.last m).castSucc.succAbove (Fin.last m) = Fin.last (m + 1) := by
            ext; simp [Fin.succAbove]
          rw [hs]
          simp only [CartanMatrix.B, Matrix.of_apply, Fin.castSucc_ne_last, ↓reduceIte,
            Fin.val_castSucc, Fin.val_last]
          by_cases hi : i = Fin.last m
          · subst hi; simp
          · have hval : i.val ≠ m := fun h => hi (Fin.ext h)
            simp only [hi, ↓reduceIte]; split_ifs <;> omega
        rw [Finset.sum_eq_single_of_mem (Fin.last m) (Finset.mem_univ _)]
        · rw [hM_col (Fin.last m), ite_eq_left_iff.mpr (fun h => absurd rfl h)]
          have hM_sub : M.submatrix (Fin.last m).succAbove (Fin.last m).succAbove =
              CartanMatrix.A m := by
            ext i j
            dsimp only [M]
            simp only [Matrix.submatrix_apply, Fin.succAbove_last]
            have hs : (Fin.last m).castSucc.succAbove j.castSucc = j.castSucc.castSucc := by
              ext; simp [Fin.succAbove, Fin.lt_def]
            rw [hs]
            simp only [CartanMatrix.B, CartanMatrix.A, Matrix.of_apply, Fin.castSucc_inj,
              Fin.val_castSucc]
            by_cases hij : i = j
            · simp [hij]
            · simp only [hij, ↓reduceIte]
              by_cases h1 : i.val + 1 = j.val
              · have hne : j.val ≠ m + 1 := by omega
                simp [h1, hne]
              · by_cases h2 : j.val + 1 = i.val <;> simp [h1, h2]
          rw [hM_sub, Fin.val_last, show m + m = 2 * m by omega, Even.neg_one_pow ⟨m, by ring⟩]
          ring
        · intro i _ hi; rw [hM_col i, ite_eq_right_iff.mpr (fun h => absurd h hi)]; ring
      rw [hM_det, det_A (m + 1), det_A m]
      simp only [Fin.val_last, Fin.val_castSucc]
      rw [show m + 1 + m = 2 * m + 1 by omega, show m + 1 + (m + 1) = 2 * (m + 1) by omega,
        Odd.neg_one_pow ⟨m, by ring⟩, Even.neg_one_pow ⟨m + 1, by ring⟩]
      push_cast; ring
    · intro j _ hj; rw [hrow j, ite_eq_right_iff.mpr (fun h => absurd h hj)]; ring

theorem det_C {n : ℕ} (hn : 1 ≤ n) : (CartanMatrix.C n).det = 2 := by
  rw [← CartanMatrix.B_transpose, Matrix.det_transpose]
  exact det_B hn

theorem det_D {n : ℕ} (hn : 4 ≤ n) : (CartanMatrix.DBourbaki n).det = 4 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Matrix.det_succ_row (CartanMatrix.DBourbaki (m + 4)) (Fin.last (m + 3)), Fin.sum_univ_castSucc]
  have hdiag : CartanMatrix.DBourbaki (m + 4) (Fin.last (m + 3)) (Fin.last (m + 3)) = 2 :=
    CartanMatrix.DBourbaki_diag _ _
  have hrow : ∀ j : Fin (m + 3),
      CartanMatrix.DBourbaki (m + 4) (Fin.last (m + 3)) j.castSucc =
        if j = (⟨m + 1, by omega⟩ : Fin (m + 3)) then -1 else 0 := by
    intro j
    have hne : Fin.last (m + 3) ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
    simp only [CartanMatrix.DBourbaki, Matrix.of_apply, hne, ↓reduceIte, Fin.val_last, Fin.val_castSucc]
    by_cases hj : j = ⟨m + 1, by omega⟩
    · simp only [hj, ↓reduceIte]; split_ifs <;> simp_all [Fin.ext_iff]
    · simp only [hj, ↓reduceIte]; (split_ifs <;> simp_all [Fin.ext_iff]); omega
  have hsub_last : (CartanMatrix.DBourbaki (m + 4)).submatrix (Fin.last (m + 3)).succAbove
      (Fin.last (m + 3)).succAbove = CartanMatrix.A (m + 3) := by
    ext i j
    simp only [Matrix.submatrix_apply, Fin.succAbove_last, CartanMatrix.DBourbaki, CartanMatrix.A,
      Matrix.of_apply, Fin.castSucc_inj, Fin.val_castSucc]
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte]; split_ifs <;> omega
  rw [Finset.sum_eq_single_of_mem (⟨m + 1, by omega⟩ : Fin (m + 3)) (Finset.mem_univ _)]
  · rw [hrow ⟨m + 1, by omega⟩, ite_eq_left_iff.mpr (fun h => absurd rfl h), hdiag, hsub_last]
    set j₀ : Fin (m + 3) := ⟨m + 1, by omega⟩
    set M := (CartanMatrix.DBourbaki (m + 4)).submatrix (Fin.last (m + 3)).succAbove j₀.castSucc.succAbove
    have hM_det : M.det = 2 * (CartanMatrix.A (m + 1)).det := by
      rw [Matrix.det_succ_column M (Fin.last (m + 2))]
      have hM_col : ∀ i : Fin (m + 3),
          M i (Fin.last (m + 2)) = if i = j₀ then -1 else 0 := by
        intro i
        dsimp only [M]
        rw [Matrix.submatrix_apply, Fin.succAbove_last]
        have hs : j₀.castSucc.succAbove (Fin.last (m + 2)) = Fin.last (m + 3) := by
          ext; simp [Fin.succAbove, Fin.lt_def, j₀]
        rw [hs]
        have hsym := (CartanMatrix.DBourbaki_isSymm (m + 4)).apply i.castSucc (Fin.last (m + 3))
        exact hsym.symm.trans (hrow i)
      rw [Finset.sum_eq_single_of_mem j₀ (Finset.mem_univ _)]
      · rw [hM_col j₀, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
        set N := M.submatrix j₀.succAbove (Fin.last (m + 2)).succAbove
        have hN_det : N.det = 2 * (CartanMatrix.A (m + 1)).det := by
          rw [Matrix.det_succ_row N (Fin.last (m + 1))]
          have hN_row : ∀ j : Fin (m + 2),
              N (Fin.last (m + 1)) j = if j = Fin.last (m + 1) then 2 else 0 := by
            intro j
            dsimp only [N, M]
            rw [Matrix.submatrix_apply, Matrix.submatrix_apply, Fin.succAbove_last,
              Fin.succAbove_last]
            have hr : j₀.succAbove (Fin.last (m + 1)) = Fin.last (m + 2) := by
              ext; simp [Fin.succAbove, Fin.lt_def, j₀]
            rw [hr]
            by_cases hj : j = Fin.last (m + 1)
            · subst hj
              have hc : j₀.castSucc.succAbove (Fin.last (m + 1)).castSucc =
                  (Fin.last (m + 2)).castSucc := by
                ext; simp [Fin.succAbove, Fin.lt_def, j₀]
              rw [hc, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
              exact CartanMatrix.DBourbaki_diag _ _
            · rw [ite_eq_right_iff.mpr (fun h => absurd h hj)]
              have hjlt : j.val < m + 1 := by
                have := j.isLt
                have : j.val ≠ m + 1 := fun h => hj (Fin.ext h)
                omega
              have hc : j₀.castSucc.succAbove j.castSucc = j.castSucc.castSucc := by
                ext; simp [Fin.succAbove, Fin.lt_def, j₀, hjlt]
              rw [hc]
              have hne : (Fin.last (m + 2)).castSucc ≠ j.castSucc.castSucc := fun h => by
                have := congrArg Fin.val h; simp at this; omega
              simp only [CartanMatrix.DBourbaki, Matrix.of_apply, hne, ↓reduceIte,
                Fin.val_castSucc, Fin.val_last]
              split_ifs <;> omega
          rw [Finset.sum_eq_single_of_mem (Fin.last (m + 1)) (Finset.mem_univ _)]
          · rw [hN_row (Fin.last (m + 1)), ite_eq_left_iff.mpr (fun h => absurd rfl h)]
            have hN_sub : N.submatrix (Fin.last (m + 1)).succAbove (Fin.last (m + 1)).succAbove =
                CartanMatrix.A (m + 1) := by
              ext i j
              dsimp only [N, M]
              simp only [Matrix.submatrix_apply, Fin.succAbove_last]
              have hi_lt : i.val < m + 1 := i.isLt
              have hj_lt : j.val < m + 1 := j.isLt
              have hr : j₀.succAbove i.castSucc = i.castSucc.castSucc := by
                ext; simp [Fin.succAbove, Fin.lt_def, j₀, hi_lt]
              have hc : j₀.castSucc.succAbove j.castSucc.castSucc =
                  j.castSucc.castSucc.castSucc := by
                ext; simp [Fin.succAbove, Fin.lt_def, j₀, hj_lt]
              rw [hr, hc]
              simp only [CartanMatrix.DBourbaki, CartanMatrix.A, Matrix.of_apply, Fin.castSucc_inj,
                Fin.val_castSucc]
              by_cases hij : i = j
              · simp [hij]
              · simp only [hij, ↓reduceIte]; split_ifs <;> omega
            rw [hN_sub, Fin.val_last, show m + 1 + (m + 1) = 2 * (m + 1) by omega,
              Even.neg_one_pow ⟨m + 1, by ring⟩]
            ring
          · intro j _ hj; rw [hN_row j, ite_eq_right_iff.mpr (fun h => absurd h hj)]; ring
        rw [hN_det]
        simp only [j₀, Fin.val_last]
        rw [show m + 1 + (m + 2) = 2 * m + 3 by omega, Odd.neg_one_pow ⟨m + 1, by ring⟩]
        ring
      · intro i _ hi; rw [hM_col i, ite_eq_right_iff.mpr (fun h => absurd h hi)]; ring
    rw [hM_det, det_A (m + 3), det_A (m + 1)]
    simp only [j₀, Fin.val_last, Fin.val_castSucc]
    rw [show m + 3 + (m + 1) = 2 * (m + 2) by omega,
      show m + 3 + (m + 3) = 2 * (m + 3) by omega,
      Even.neg_one_pow ⟨m + 2, by ring⟩, Even.neg_one_pow ⟨m + 3, by ring⟩]
    push_cast; ring
  · intro j _ hj; rw [hrow j, ite_eq_right_iff.mpr (fun h => absurd h hj)]; ring

theorem SimpleDynkinType.det_cartanMatrix {t : SimpleDynkinType} (ht : t.IsCanonical) :
    t.cartanMatrix.det = match t with
      | A n => (n : ℤ) + 1
      | B _ => 2
      | C _ => 2
      | D _ => 4
      | G2 => 1
      | F4 => 1
      | E6 => 3
      | E7 => 2
      | E8 => 1 := by
  cases t with
  | A n => exact det_A n
  | B n => exact det_B (by dsimp [IsCanonical] at ht; omega)
  | C n => exact det_C (by dsimp [IsCanonical] at ht; omega)
  | D n => exact det_D ht
  | G2 => exact CartanMatrix.G₂_det
  | F4 => exact CartanMatrix.F₄_det
  | E6 => exact CartanMatrix.E₆_det
  | E7 => exact CartanMatrix.E₇_det
  | E8 => exact CartanMatrix.E₈_det

end StandardFamilies

end GroupScheme

end AlgebraicGeometry
