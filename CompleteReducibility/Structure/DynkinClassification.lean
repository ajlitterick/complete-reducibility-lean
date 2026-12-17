import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
import CompleteReducibility.Reductive

/-!
# Classification of Indecomposable Finite-Type Cartan Matrices (Dynkin Classification)

We classify all nonempty indecomposable finite-type Cartan matrices `M : Matrix ι ι ℤ`
(`M.IsFiniteCartan` and `M.IsIndecomposable`) up to simultaneous permutation of rows and columns
(`Matrix.submatrix e e` / `Matrix.reindex e e`): every such matrix is equivalent to the Cartan
matrix of a unique canonical simple Dynkin type (`A_n` for `n ≥ 1`, `B_n` for `n ≥ 2`, `C_n` for
`n ≥ 3`, `D_n` for `n ≥ 4`, `G₂`, `F₄`, `E₆`, `E₇`, `E₈`).
-/

open Matrix Function Relation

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
  | D n => CartanMatrix.D n
  | G2 => CartanMatrix.G₂
  | F4 => CartanMatrix.F₄
  | E6 => CartanMatrix.E 6
  | E7 => CartanMatrix.E 7
  | E8 => CartanMatrix.E 8

end SimpleDynkinType

/-! ### Part 1: Finite-type, indecomposability, and determinants of the 9 standard families -/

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

/-- `CartanMatrix.D n` is a finite-type Cartan matrix for every `n`. -/
theorem isFiniteCartan_D (n : ℕ) : (CartanMatrix.D n).IsFiniteCartan where
  diag i := CartanMatrix.D_diag n i
  offDiag_nonpos i j h := CartanMatrix.D_off_diag_nonpos n i j h
  zero_comm i j := by rw [← (CartanMatrix.D_isSymm n).apply j i]
  exists_posDef' := by
    rcases n with _ | _ | _ | _ | m
    · exact ⟨fun _ => 1, fun _ => zero_lt_one, fun x hx => absurd (Subsingleton.elim x 0) hx⟩
    · change ∃ d : Fin 1 → ℤ, (∀ i, 0 < d i) ∧ ∀ x ≠ 0, 0 < x ⬝ᵥ (diagonal d * CartanMatrix.D 1) *ᵥ x
      rw [CartanMatrix.D_one]; exact (isFiniteCartan_A 1).exists_posDef'
    · change ∃ d : Fin 2 → ℤ, (∀ i, 0 < d i) ∧ ∀ x ≠ 0, 0 < x ⬝ᵥ (diagonal d * CartanMatrix.D 2) *ᵥ x
      refine ⟨fun _ => 1, fun _ => zero_lt_one, fun x hx => ?_⟩
      rw [CartanMatrix.D_two, diagonal_one, Matrix.one_mul]
      have hid : x ⬝ᵥ !![(2 : ℤ), 0; 0, 2] *ᵥ x = 2 * x 0 ^ 2 + 2 * x 1 ^ 2 := by
        simp [dotProduct, mulVec, Fin.sum_univ_two]; ring
      rw [hid]
      have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h; push Not at h
        exact hx (funext fun i => by fin_cases i <;> [exact h.1; exact h.2])
      rcases hne with h | h
      · linarith [sq_pos_of_ne_zero h, sq_nonneg (x 1)]
      · linarith [sq_pos_of_ne_zero h, sq_nonneg (x 0)]
    · change ∃ d : Fin 3 → ℤ, (∀ i, 0 < d i) ∧ ∀ x ≠ 0, 0 < x ⬝ᵥ (diagonal d * CartanMatrix.D 3) *ᵥ x
      refine ⟨fun _ => 1, fun _ => zero_lt_one, fun x hx => ?_⟩
      rw [CartanMatrix.D_three, diagonal_one, Matrix.one_mul]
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
        ∀ x ≠ 0, 0 < x ⬝ᵥ (diagonal d * CartanMatrix.D (m + 4)) *ᵥ x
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
          CartanMatrix.D (m + 4) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ =
            CartanMatrix.A (m + 2) i j := by
        intro i j
        simp only [CartanMatrix.D, CartanMatrix.A, Matrix.of_apply, Fin.mk.injEq]
        by_cases hij : i.val = j.val
        · have : i = j := Fin.ext hij; simp [this]
        · have hne : i ≠ j := fun h => hij (congrArg Fin.val h)
          simp only [hij, hne, ↓reduceIte]
          split_ifs <;> omega
      have hD_col2 : ∀ i : Fin (m + 2),
          CartanMatrix.D (m + 4) ⟨i.val, by omega⟩ ⟨m + 2, by omega⟩ =
            if i.val = m + 1 then -1 else 0 := by
        intro i
        simp only [CartanMatrix.D, Matrix.of_apply, Fin.mk.injEq]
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
          CartanMatrix.D (m + 4) ⟨i.val, by omega⟩ ⟨m + 3, by omega⟩ =
            if i.val = m + 1 then -1 else 0 := by
        intro i
        simp only [CartanMatrix.D, Matrix.of_apply, Fin.mk.injEq]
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
          CartanMatrix.D (m + 4) ⟨m + 2, by omega⟩ ⟨j.val, by omega⟩ =
            if j.val = m + 1 then -1 else 0 := fun j => by
        have hsym := (CartanMatrix.D_isSymm (m + 4)).apply ⟨j.val, by omega⟩ ⟨m + 2, by omega⟩
        simpa [Matrix.transpose_apply, hD_col2 j] using hsym
      have hD_row3 : ∀ j : Fin (m + 2),
          CartanMatrix.D (m + 4) ⟨m + 3, by omega⟩ ⟨j.val, by omega⟩ =
            if j.val = m + 1 then -1 else 0 := fun j => by
        have hsym := (CartanMatrix.D_isSymm (m + 4)).apply ⟨j.val, by omega⟩ ⟨m + 3, by omega⟩
        simpa [Matrix.transpose_apply, hD_col3 j] using hsym
      have hD22 : CartanMatrix.D (m + 4) ⟨m + 2, by omega⟩ ⟨m + 2, by omega⟩ = 2 :=
        CartanMatrix.D_diag (m + 4) _
      have hD33 : CartanMatrix.D (m + 4) ⟨m + 3, by omega⟩ ⟨m + 3, by omega⟩ = 2 :=
        CartanMatrix.D_diag (m + 4) _
      have hD23 : CartanMatrix.D (m + 4) ⟨m + 2, by omega⟩ ⟨m + 3, by omega⟩ = 0 := by
        simp only [CartanMatrix.D, Matrix.of_apply, Fin.mk.injEq]
        split_ifs <;> omega
      have hD32 : CartanMatrix.D (m + 4) ⟨m + 3, by omega⟩ ⟨m + 2, by omega⟩ = 0 := by
        have hsym := (CartanMatrix.D_isSymm (m + 4)).apply ⟨m + 2, by omega⟩ ⟨m + 3, by omega⟩
        simpa [Matrix.transpose_apply, hD23] using hsym
      have hquad : x ⬝ᵥ CartanMatrix.D (m + 4) *ᵥ x =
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
      have h2q : 2 * (x ⬝ᵥ CartanMatrix.D (m + 4) *ᵥ x) =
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
      have h2nn : 0 ≤ 2 * (x ⬝ᵥ CartanMatrix.D (m + 4) *ᵥ x) := by
        rw [h2q]
        nlinarith [sq_nonneg (y ⟨0, by omega⟩),
          sq_nonneg (y ⟨m + 1, by omega⟩ - 2 * x ⟨m + 2, by omega⟩),
          sq_nonneg (y ⟨m + 1, by omega⟩ - 2 * x ⟨m + 3, by omega⟩)]
      by_contra hle
      have h2zero : 2 * (x ⬝ᵥ CartanMatrix.D (m + 4) *ᵥ x) = 0 := by omega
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
    rw [diagonal_one, Matrix.one_mul, CartanMatrix.E_eight_eq]
    have h60 : 60 * (x ⬝ᵥ (!![ 2,  0, -1,  0,  0,  0,  0,  0;
                                0,  2,  0, -1,  0,  0,  0,  0;
                               -1,  0,  2, -1,  0,  0,  0,  0;
                                0, -1, -1,  2, -1,  0,  0,  0;
                                0,  0,  0, -1,  2, -1,  0,  0;
                                0,  0,  0,  0, -1,  2, -1,  0;
                                0,  0,  0,  0,  0, -1,  2, -1;
                                0,  0,  0,  0,  0,  0, -1,  2] : Matrix (Fin 8) (Fin 8) ℤ) *ᵥ x) =
        30 * (2 * x 0 - x 2) ^ 2 + 10 * (3 * x 2 - 2 * x 3) ^ 2 +
        30 * (2 * x 1 - x 3) ^ 2 + 30 * (2 * x 7 - x 6) ^ 2 +
        10 * (3 * x 6 - 2 * x 5) ^ 2 + 5 * (4 * x 5 - 3 * x 4) ^ 2 +
        3 * (5 * x 4 - 4 * x 3) ^ 2 + 2 * x 3 ^ 2 := by
      simp [dotProduct, mulVec, Fin.sum_univ_eight]; ring
    by_contra hle
    have h60_le : 30 * (2 * x 0 - x 2) ^ 2 + 10 * (3 * x 2 - 2 * x 3) ^ 2 +
        30 * (2 * x 1 - x 3) ^ 2 + 30 * (2 * x 7 - x 6) ^ 2 +
        10 * (3 * x 6 - 2 * x 5) ^ 2 + 5 * (4 * x 5 - 3 * x 4) ^ 2 +
        3 * (5 * x 4 - 4 * x 3) ^ 2 + 2 * x 3 ^ 2 ≤ 0 := by linarith
    have s0 := sq_nonneg (2 * x 0 - x 2)
    have s1 := sq_nonneg (3 * x 2 - 2 * x 3)
    have s2 := sq_nonneg (2 * x 1 - x 3)
    have s3 := sq_nonneg (2 * x 7 - x 6)
    have s4 := sq_nonneg (3 * x 6 - 2 * x 5)
    have s5 := sq_nonneg (4 * x 5 - 3 * x 4)
    have s6 := sq_nonneg (5 * x 4 - 4 * x 3)
    have s7 := sq_nonneg (x 3)
    have e7 : x 3 = 0 := eq_zero_of_mul_sq_nonpos two_pos (by linarith)
    have e6 : 5 * x 4 - 4 * x 3 = 0 := eq_zero_of_mul_sq_nonpos (by omega : (0 : ℤ) < 3) (by linarith)
    have e5 : 4 * x 5 - 3 * x 4 = 0 := eq_zero_of_mul_sq_nonpos (by omega : (0 : ℤ) < 5) (by linarith)
    have e4 : 3 * x 6 - 2 * x 5 = 0 := eq_zero_of_mul_sq_nonpos (by omega : (0 : ℤ) < 10) (by linarith)
    have e3 : 2 * x 7 - x 6 = 0 := eq_zero_of_mul_sq_nonpos (by omega : (0 : ℤ) < 30) (by linarith)
    have e2 : 2 * x 1 - x 3 = 0 := eq_zero_of_mul_sq_nonpos (by omega : (0 : ℤ) < 30) (by linarith)
    have e1 : 3 * x 2 - 2 * x 3 = 0 := eq_zero_of_mul_sq_nonpos (by omega : (0 : ℤ) < 10) (by linarith)
    have e0 : 2 * x 0 - x 2 = 0 := eq_zero_of_mul_sq_nonpos (by omega : (0 : ℤ) < 30) (by linarith)
    have h0 : x 0 = 0 := by omega
    have h1 : x 1 = 0 := by omega
    have h2 : x 2 = 0 := by omega
    have h4 : x 4 = 0 := by omega
    have h5 : x 5 = 0 := by omega
    have h6 : x 6 = 0 := by omega
    have h7 : x 7 = 0 := by omega
    exact hx (funext fun i => by fin_cases i <;> assumption)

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

private lemma reflTransGen_symm {α : Type*} {R : α → α → Prop}
    (hsymm : ∀ a b, R a b → R b a) {a b : α} (h : ReflTransGen R a b) :
    ReflTransGen R b a := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hbc ih => exact ReflTransGen.head (hsymm _ _ hbc) ih

theorem isIndecomposable_D {n : ℕ} (hn : 4 ≤ n) : (CartanMatrix.D n).IsIndecomposable := by
  rw [isIndecomposable_iff_reflTransGen]
  have hsymm : ∀ a b : Fin n, CartanMatrix.D n a b ≠ 0 → CartanMatrix.D n b a ≠ 0 := fun a b h => by
    rwa [← (CartanMatrix.D_isSymm n).apply b a]
  have hadj_chain : ∀ k (hk : k + 3 < n),
      CartanMatrix.D n ⟨k, by omega⟩ ⟨k + 1, by omega⟩ ≠ 0 := by
    intro k hk
    have hne : (⟨k, by omega⟩ : Fin n) ≠ ⟨k + 1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    have h2 : ¬ n ≤ 2 := by omega
    have h3 : k + 1 + 2 < n := by omega
    simp [CartanMatrix.D, hne, h2, h3]
  have hadj_leaf1 : CartanMatrix.D n ⟨n - 3, by omega⟩ ⟨n - 2, by omega⟩ ≠ 0 := by
    have hne : (⟨n - 3, by omega⟩ : Fin n) ≠ ⟨n - 2, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    simp only [CartanMatrix.D, Matrix.of_apply, hne, ↓reduceIte]
    split_ifs <;> omega
  have hadj_leaf2 : CartanMatrix.D n ⟨n - 3, by omega⟩ ⟨n - 1, by omega⟩ ≠ 0 := by
    have hne : (⟨n - 3, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    simp only [CartanMatrix.D, Matrix.of_apply, hne, ↓reduceIte]
    split_ifs <;> omega
  have hto : ∀ i : Fin n, ReflTransGen (fun a b => CartanMatrix.D n a b ≠ 0) i ⟨n - 3, by omega⟩ := by
    intro ⟨k, hk⟩
    by_cases hk2 : k = n - 2
    · subst hk2; exact ReflTransGen.single (hsymm _ _ hadj_leaf1)
    · by_cases hk1 : k = n - 1
      · subst hk1; exact ReflTransGen.single (hsymm _ _ hadj_leaf2)
      · have hle : k ≤ n - 3 := by omega
        have hwalk : ∀ d : ℕ, ∀ j (hj : j ≤ n - 3), n - 3 - j = d →
            ReflTransGen (fun a b => CartanMatrix.D n a b ≠ 0) ⟨j, by omega⟩ ⟨n - 3, by omega⟩ := by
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

theorem det_D {n : ℕ} (hn : 4 ≤ n) : (CartanMatrix.D n).det = 4 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Matrix.det_succ_row (CartanMatrix.D (m + 4)) (Fin.last (m + 3)), Fin.sum_univ_castSucc]
  have hdiag : CartanMatrix.D (m + 4) (Fin.last (m + 3)) (Fin.last (m + 3)) = 2 :=
    CartanMatrix.D_diag _ _
  have hrow : ∀ j : Fin (m + 3),
      CartanMatrix.D (m + 4) (Fin.last (m + 3)) j.castSucc =
        if j = (⟨m + 1, by omega⟩ : Fin (m + 3)) then -1 else 0 := by
    intro j
    have hne : Fin.last (m + 3) ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
    simp only [CartanMatrix.D, Matrix.of_apply, hne, ↓reduceIte, Fin.val_last, Fin.val_castSucc]
    by_cases hj : j = ⟨m + 1, by omega⟩
    · simp only [hj, ↓reduceIte]; split_ifs <;> simp_all [Fin.ext_iff]
    · simp only [hj, ↓reduceIte]; (split_ifs <;> simp_all [Fin.ext_iff]); omega
  have hsub_last : (CartanMatrix.D (m + 4)).submatrix (Fin.last (m + 3)).succAbove
      (Fin.last (m + 3)).succAbove = CartanMatrix.A (m + 3) := by
    ext i j
    simp only [Matrix.submatrix_apply, Fin.succAbove_last, CartanMatrix.D, CartanMatrix.A,
      Matrix.of_apply, Fin.castSucc_inj, Fin.val_castSucc]
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte]; split_ifs <;> omega
  rw [Finset.sum_eq_single_of_mem (⟨m + 1, by omega⟩ : Fin (m + 3)) (Finset.mem_univ _)]
  · rw [hrow ⟨m + 1, by omega⟩, ite_eq_left_iff.mpr (fun h => absurd rfl h), hdiag, hsub_last]
    set j₀ : Fin (m + 3) := ⟨m + 1, by omega⟩
    set M := (CartanMatrix.D (m + 4)).submatrix (Fin.last (m + 3)).succAbove j₀.castSucc.succAbove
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
        have hsym := (CartanMatrix.D_isSymm (m + 4)).apply i.castSucc (Fin.last (m + 3))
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
              exact CartanMatrix.D_diag _ _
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
              simp only [CartanMatrix.D, Matrix.of_apply, hne, ↓reduceIte,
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
              simp only [CartanMatrix.D, CartanMatrix.A, Matrix.of_apply, Fin.castSucc_inj,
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

/-! ### Part 2: Graph-theoretic structure of indecomposable finite-type Cartan matrices -/

section GraphStructure

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ}

/-- **Master forbidden-subdiagram criterion**: a finite-type Cartan matrix admits no nonzero
non-negative vector `v` with `(M *ᵥ v) i ≤ 0` on the support of `v`. -/
lemma _root_.Matrix.IsFiniteCartan.not_exists_nonneg_mulVec_nonpos (hM : M.IsFiniteCartan)
    (v : ι → ℤ) (hv0 : v ≠ 0) (hv_nn : ∀ i, 0 ≤ v i) (hMv : ∀ i, v i ≠ 0 → (M *ᵥ v) i ≤ 0) :
    False :=
  hv0 (hM.eq_zero_iff_forall.mpr fun i => by
    by_cases h : v i = 0
    · simp [h]
    · exact mul_nonpos_of_nonneg_of_nonpos (hv_nn i) (hMv i h))

/-- For a non-negative vector `v` and any subset `T` containing `k`, `(M *ᵥ v) k` is bounded above
by the partial sum over `T` (all terms outside `T` have `x ≠ k`, hence `M k x ≤ 0`). -/
lemma _root_.Matrix.IsFiniteCartan.mulVec_le_sum (hM : M.IsFiniteCartan) {v : ι → ℤ}
    (hv_nn : ∀ x, 0 ≤ v x) (k : ι) (T : Finset ι) (hk : k ∈ T) :
    (M *ᵥ v) k ≤ ∑ x ∈ T, M k x * v x :=
  Finset.sum_le_sum_of_subset_of_nonpos (Finset.subset_univ T) fun x _ hxT =>
    mul_nonpos_of_nonpos_of_nonneg (hM.offDiag_nonpos k x fun h => hxT (h ▸ hk)) (hv_nn x)

/-- For any two distinct vertices `i ≠ j` of a finite-type Cartan matrix, `M i j * M j i ≤ 3`. -/
lemma _root_.Matrix.IsFiniteCartan.mul_comm_le_three (hM : M.IsFiniteCartan) {i j : ι}
    (hij : i ≠ j) : M i j * M j i ≤ 3 := by
  by_contra hgt
  have hge : 4 ≤ M i j * M j i := by omega
  have hji_neg : M j i < 0 := by
    have h1 := hM.offDiag_nonpos i j hij
    have h2 := hM.offDiag_nonpos j i hij.symm
    nlinarith
  let v : ι → ℤ := fun k => if k = i then 2 else if k = j then -M j i else 0
  apply hM.not_exists_nonneg_mulVec_nonpos v
  · intro hv; have := congrFun hv i; simp [v] at this
  · intro k; dsimp [v]; split_ifs <;> omega
  · intro k hk
    have hmul : (M *ᵥ v) k = M k i * 2 + M k j * (-M j i) := by
      simp only [mulVec, dotProduct, v]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      have hrest : ∑ x ∈ (Finset.univ.erase i).erase j,
          M k x * (if x = i then (2 : ℤ) else if x = j then -M j i else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxj : x ≠ j := (Finset.mem_erase.mp hx).1
        have hxi : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp [hxi, hxj]
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h),
        ite_eq_right_iff.mpr (fun h => absurd h hij.symm),
        ite_eq_left_iff.mpr (fun h => absurd rfl h), hrest, add_zero]
    rw [hmul]
    by_cases hki : k = i
    · rw [hki, hM.diag i]; nlinarith
    · by_cases hkj : k = j
      · rw [hkj, hM.diag j]; ring_nf; exact le_rfl
      · exfalso; apply hk; simp [v, hki, hkj]

/-- **Star inequality**: at every vertex `c`, the sum of edge weights `M c u * M u c` over all
other vertices `u ≠ c` is at most `3`. -/
lemma _root_.Matrix.IsFiniteCartan.sum_edgeWeight_le_three (hM : M.IsFiniteCartan) (c : ι) :
    ∑ u ∈ Finset.univ.erase c, M c u * M u c ≤ 3 := by
  by_contra hgt
  have hge : 4 ≤ ∑ u ∈ Finset.univ.erase c, M c u * M u c := by omega
  let v : ι → ℤ := fun k => if k = c then 2 else -M k c
  have hv_nn : ∀ k, 0 ≤ v k := fun k => by
    dsimp [v]
    by_cases hk : k = c
    · simp [hk]
    · simp only [hk, ↓reduceIte]; linarith [hM.offDiag_nonpos k c hk]
  apply hM.not_exists_nonneg_mulVec_nonpos v
  · intro hv; have := congrFun hv c; simp [v] at this
  · exact hv_nn
  · intro k _
    by_cases hkc : k = c
    · subst hkc
      simp only [mulVec, dotProduct]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hM.diag k]
      have h1 : v k = 2 := by simp [v]
      rw [h1]
      have h2 : ∑ x ∈ Finset.univ.erase k, M k x * v x =
          -(∑ x ∈ Finset.univ.erase k, M k x * M x k) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxk : x ≠ k := (Finset.mem_erase.mp hx).1
        simp [v, hxk]
      rw [h2]; omega
    · have hle := hM.mulVec_le_sum hv_nn k {k, c} (by simp)
      rw [Finset.sum_pair hkc, hM.diag k] at hle
      have hvk : v k = -M k c := by simp [v, hkc]
      have hvc : v c = 2 := by simp [v]
      rw [hvk, hvc] at hle; linarith

/-- Adjacency relation of the Dynkin graph of `M`: distinct vertices with nonzero entry. -/
def cartanAdj (M : Matrix ι ι ℤ) (i j : ι) : Prop := i ≠ j ∧ M i j ≠ 0

lemma cartanAdj_symm (hM : M.IsFiniteCartan) {i j : ι} :
    cartanAdj M i j ↔ cartanAdj M j i :=
  and_congr ne_comm (not_iff_not.mpr (hM.zero_comm i j))

omit [Fintype ι] [DecidableEq ι] in
lemma cartanAdj_irrefl {i : ι} : ¬ cartanAdj M i i := fun h => h.1 rfl

lemma cartanAdj_entry_le_neg_one (hM : M.IsFiniteCartan) {i j : ι} (h : cartanAdj M i j) :
    M i j ≤ -1 := by
  have hle := hM.offDiag_nonpos i j h.1
  have hne := h.2
  omega

lemma cartanAdj_weight_pos (hM : M.IsFiniteCartan) {i j : ι} (h : cartanAdj M i j) :
    1 ≤ M i j * M j i := by
  have h1 := cartanAdj_entry_le_neg_one hM h
  have h2 := cartanAdj_entry_le_neg_one hM ((cartanAdj_symm hM).mp h)
  nlinarith

/-- Indecomposability of `M` means connectedness of `cartanAdj M`. -/
lemma reflTransGen_cartanAdj_of_isIndecomposable (hI : M.IsIndecomposable) (i j : ι) :
    ReflTransGen (cartanAdj M) i j := by
  have h := (isIndecomposable_iff_reflTransGen M).mp hI i j
  induction h with
  | refl => exact ReflTransGen.refl
  | @tail b c _ hbc ih =>
    by_cases heq : b = c
    · subst heq; exact ih
    · exact ih.tail ⟨heq, hbc⟩

/-- Neighborhood finset of a vertex `c` in the Dynkin graph. -/
def cartanNhd (M : Matrix ι ι ℤ) (c : ι) : Finset ι :=
  Finset.univ.filter fun u => u ≠ c ∧ M c u ≠ 0

lemma mem_cartanNhd_iff {c u : ι} : u ∈ cartanNhd M c ↔ cartanAdj M c u := by
  simp [cartanNhd, cartanAdj, ne_comm]

lemma card_cartanNhd_le_sum_weight (hM : M.IsFiniteCartan) (c : ι) :
    (cartanNhd M c).card ≤ ∑ u ∈ Finset.univ.erase c, M c u * M u c := by
  have hsub : cartanNhd M c ⊆ Finset.univ.erase c := fun u hu =>
    Finset.mem_erase.mpr ⟨((mem_cartanNhd_iff.mp hu).1).symm, Finset.mem_univ u⟩
  calc ((cartanNhd M c).card : ℤ)
      = ∑ _u ∈ cartanNhd M c, (1 : ℤ) := by simp
    _ ≤ ∑ u ∈ cartanNhd M c, M c u * M u c :=
        Finset.sum_le_sum fun u hu => cartanAdj_weight_pos hM (mem_cartanNhd_iff.mp hu)
    _ ≤ ∑ u ∈ Finset.univ.erase c, M c u * M u c :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun u hu _ => by
          have hne : c ≠ u := (Finset.mem_erase.mp hu).1.symm
          exact mul_nonneg_of_nonpos_of_nonpos
            (hM.offDiag_nonpos c u hne) (hM.offDiag_nonpos u c hne.symm)

/-- Every vertex of a finite-type Cartan matrix has degree at most `3`. -/
lemma card_cartanNhd_le_three (hM : M.IsFiniteCartan) (c : ι) :
    (cartanNhd M c).card ≤ 3 := by
  have h1 := card_cartanNhd_le_sum_weight hM c
  have h2 := hM.sum_edgeWeight_le_three c
  omega

/-- **No cycles (`Ã_k`)**: a finite-type Cartan matrix has no simple cycle of length `k ≥ 3`. -/
lemma _root_.Matrix.IsFiniteCartan.no_cycle (hM : M.IsFiniteCartan) {k : ℕ} (hk : 3 ≤ k)
    (f : Fin k → ι) (hf : Injective f)
    (hadj : ∀ t : Fin k, cartanAdj M (f t) (f ⟨(t.val + 1) % k, Nat.mod_lt _ (by omega)⟩)) :
    False := by
  let S : Finset ι := Finset.univ.image f
  let v : ι → ℤ := fun x => if x ∈ S then 1 else 0
  have hv_nn : ∀ x, 0 ≤ v x := fun x => by dsimp [v]; split_ifs <;> omega
  apply hM.not_exists_nonneg_mulVec_nonpos v
  · intro hv
    have := congrFun hv (f ⟨0, by omega⟩)
    have hmem : f ⟨0, by omega⟩ ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ _)
    simp [v, hmem] at this
  · exact hv_nn
  · intro x hx
    have hxS : x ∈ S := by by_contra h; exact hx (by simp [v, h])
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hxS
    let tNext : Fin k := ⟨(t.val + 1) % k, Nat.mod_lt _ (by omega)⟩
    let tPrev : Fin k := ⟨(t.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
    have hnext_val : tNext.val = if t.val + 1 < k then t.val + 1 else 0 := by
      dsimp [tNext]; split_ifs with h1
      · exact Nat.mod_eq_of_lt h1
      · have : t.val + 1 = k := by omega
        rw [this, Nat.mod_self]
    have hprev_val : tPrev.val = if t.val = 0 then k - 1 else t.val - 1 := by
      dsimp [tPrev]; split_ifs with h0
      · rw [h0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
      · rw [show t.val + k - 1 = (t.val - 1) + k by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
    have hnext_ne : tNext ≠ t := fun h => by
      have := congrArg Fin.val h; rw [hnext_val] at this; split_ifs at this <;> omega
    have hprev_ne : tPrev ≠ t := fun h => by
      have := congrArg Fin.val h; rw [hprev_val] at this; split_ifs at this <;> omega
    have hnext_ne_prev : tNext ≠ tPrev := fun h => by
      have := congrArg Fin.val h; rw [hnext_val, hprev_val] at this; split_ifs at this <;> omega
    have hprev_next : ⟨(tPrev.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = t := by
      ext; dsimp; rw [hprev_val]; split_ifs with h0
      · rw [show k - 1 + 1 = k by omega, Nat.mod_self]; omega
      · rw [show t.val - 1 + 1 = t.val by omega, Nat.mod_eq_of_lt t.isLt]
    have hadj1 : cartanAdj M (f t) (f tNext) := hadj t
    have hadj2 : cartanAdj M (f t) (f tPrev) := by
      have h := hadj tPrev; rw [hprev_next] at h; exact (cartanAdj_symm hM).mp h
    have hft_next : f t ≠ f tNext := fun h => hnext_ne (hf h.symm)
    have hft_prev : f t ≠ f tPrev := fun h => hprev_ne (hf h.symm)
    have hfn_fp : f tNext ≠ f tPrev := fun h => hnext_ne_prev (hf h)
    have hle := hM.mulVec_le_sum hv_nn (f t) {f t, f tNext, f tPrev} (by simp)
    rw [Finset.sum_insert (by simp [hft_next, hft_prev]), Finset.sum_pair hfn_fp, hM.diag (f t)] at hle
    have hv0 : v (f t) = 1 := ite_eq_left_iff.mpr fun h => absurd (Finset.mem_image_of_mem f (Finset.mem_univ _)) h
    have hv1 : v (f tNext) = 1 := ite_eq_left_iff.mpr fun h => absurd (Finset.mem_image_of_mem f (Finset.mem_univ _)) h
    have hv2 : v (f tPrev) = 1 := ite_eq_left_iff.mpr fun h => absurd (Finset.mem_image_of_mem f (Finset.mem_univ _)) h
    rw [hv0, hv1, hv2] at hle
    have hm1 := cartanAdj_entry_le_neg_one hM hadj1
    have hm2 := cartanAdj_entry_le_neg_one hM hadj2
    linarith

/-- **No two heavy endpoints on a simple chain** (`D̃_n`, `B̃_n`, `C̃_n`). -/
lemma _root_.Matrix.IsFiniteCartan.no_heavy_chain (hM : M.IsFiniteCartan) {m : ℕ}
    (p : Fin (m + 2) → ι) (hp : Injective p)
    (hsingle : ∀ t : Fin (m + 1), M (p t.castSucc) (p t.succ) = -1 ∧ M (p t.succ) (p t.castSucc) = -1)
    (L R : Finset ι)
    (hL_disj : ∀ a ∈ L, a ∉ Set.range p)
    (hR_disj : ∀ b ∈ R, b ∉ Set.range p)
    (hLR_disj : Disjoint L R)
    (hL_wt : 2 ≤ ∑ a ∈ L, M (p 0) a * M a (p 0))
    (hR_wt : 2 ≤ ∑ b ∈ R, M (p (Fin.last (m + 1))) b * M b (p (Fin.last (m + 1)))) :
    False := by
  let Pset : Finset ι := Finset.univ.image p
  let v : ι → ℤ := fun x =>
    if x ∈ Pset then 2
    else if x ∈ L then -M x (p 0)
    else if x ∈ R then -M x (p (Fin.last (m + 1)))
    else 0
  have hp_mem : ∀ t, p t ∈ Pset := fun t => Finset.mem_image_of_mem p (Finset.mem_univ t)
  have hL_notP : ∀ a ∈ L, a ∉ Pset := fun a ha hmem => by
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hmem
    exact hL_disj _ ha ⟨t, rfl⟩
  have hR_notP : ∀ b ∈ R, b ∉ Pset := fun b hb hmem => by
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hmem
    exact hR_disj _ hb ⟨t, rfl⟩
  have hR_notL : ∀ b ∈ R, b ∉ L := fun b hb hL => Finset.disjoint_right.mp hLR_disj hb hL
  have hv_p : ∀ t, v (p t) = 2 := fun t => ite_eq_left_iff.mpr fun h => absurd (hp_mem t) h
  have hv_L : ∀ a ∈ L, v a = -M a (p 0) := fun a ha => by simp [v, hL_notP a ha, ha]
  have hv_R : ∀ b ∈ R, v b = -M b (p (Fin.last (m + 1))) := fun b hb => by
    simp [v, hR_notP b hb, hR_notL b hb, hb]
  have hv_nn : ∀ x, 0 ≤ v x := by
    intro x; dsimp [v]
    by_cases h1 : x ∈ Pset
    · simp [h1]
    · by_cases h2 : x ∈ L
      · simp only [h1, h2, ↓reduceIte]
        have hne : x ≠ p 0 := fun h => hL_disj x h2 ⟨0, h.symm⟩
        linarith [hM.offDiag_nonpos x (p 0) hne]
      · by_cases h3 : x ∈ R
        · simp only [h1, h2, h3, ↓reduceIte]
          have hne : x ≠ p (Fin.last (m + 1)) := fun h => hR_disj x h3 ⟨Fin.last (m + 1), h.symm⟩
          linarith [hM.offDiag_nonpos x (p (Fin.last (m + 1))) hne]
        · simp [h1, h2, h3]
  apply hM.not_exists_nonneg_mulVec_nonpos v
  · intro hv; have := congrFun hv (p 0); rw [hv_p 0] at this; simp at this
  · exact hv_nn
  · intro k hk
    by_cases hP : k ∈ Pset
    · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hP
      by_cases ht0 : t = 0
      · subst ht0
        have hdisj : Disjoint ({p 0, p 1} : Finset ι) L := by
          rw [Finset.disjoint_left]
          intro x hx hxL
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hL_disj _ hxL ⟨0, rfl⟩
          · exact hL_disj _ hxL ⟨1, rfl⟩
        have h01 : p 0 ≠ p 1 := fun h => by
          have := congrArg Fin.val (hp h); simp at this
        have hle := hM.mulVec_le_sum hv_nn (p 0) ({p 0, p 1} ∪ L) (by simp)
        have hstep0 : M (p 0) (p 1) = -1 := (hsingle 0).1
        rw [Finset.sum_union hdisj, Finset.sum_pair h01, hM.diag (p 0), hv_p 0, hv_p 1,
          hstep0] at hle
        have hLsum : ∑ a ∈ L, M (p 0) a * v a = -(∑ a ∈ L, M (p 0) a * M a (p 0)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [hv_L a ha]; ring
        rw [hLsum] at hle; linarith
      · by_cases htm : t = Fin.last (m + 1)
        · subst htm
          let prev : Fin (m + 2) := (Fin.last m).castSucc
          have hdisj : Disjoint ({p (Fin.last (m + 1)), p prev} : Finset ι) R := by
            rw [Finset.disjoint_left]
            intro x hx hxR
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hR_disj _ hxR ⟨Fin.last (m + 1), rfl⟩
            · exact hR_disj _ hxR ⟨prev, rfl⟩
          have hne : p (Fin.last (m + 1)) ≠ p prev := fun h => by
            have := congrArg Fin.val (hp h); simp [prev] at this
          have hle := hM.mulVec_le_sum hv_nn (p (Fin.last (m + 1)))
            ({p (Fin.last (m + 1)), p prev} ∪ R) (by simp)
          have hstep : M (p (Fin.last (m + 1))) (p prev) = -1 := by
            have hs := (hsingle (Fin.last m)).2
            have h1 : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext (by simp)
            rwa [h1] at hs
          rw [Finset.sum_union hdisj, Finset.sum_pair hne, hM.diag _, hv_p _, hv_p _, hstep] at hle
          have hRsum : ∑ b ∈ R, M (p (Fin.last (m + 1))) b * v b =
              -(∑ b ∈ R, M (p (Fin.last (m + 1))) b * M b (p (Fin.last (m + 1)))) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun b hb => ?_
            rw [hv_R b hb]; ring
          rw [hRsum] at hle; linarith
        · have ht_pos : 0 < t.val := Nat.pos_of_ne_zero fun h => ht0 (Fin.ext h)
          have ht_lt : t.val < m + 1 := Nat.lt_of_le_of_ne (by omega) fun h => htm (Fin.ext h)
          let tPrev : Fin (m + 1) := ⟨t.val - 1, by omega⟩
          let tNext : Fin (m + 1) := ⟨t.val, ht_lt⟩
          have htp_succ : tPrev.succ = t := Fin.ext (by dsimp [tPrev]; omega)
          have htn_cast : tNext.castSucc = t := Fin.ext rfl
          have hne1 : p t ≠ p tPrev.castSucc := fun h => by
            have := congrArg Fin.val (hp h); dsimp [tPrev] at this; omega
          have hne2 : p t ≠ p tNext.succ := fun h => by
            have := congrArg Fin.val (hp h); dsimp [tNext] at this; omega
          have hne3 : p tPrev.castSucc ≠ p tNext.succ := fun h => by
            have := congrArg Fin.val (hp h); dsimp [tPrev, tNext] at this; omega
          have hle := hM.mulVec_le_sum hv_nn (p t) {p t, p tPrev.castSucc, p tNext.succ} (by simp)
          rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_pair hne3,
            hM.diag (p t), hv_p t, hv_p tPrev.castSucc, hv_p tNext.succ] at hle
          have hm1 : M (p t) (p tPrev.castSucc) = -1 := by rw [← htp_succ]; exact (hsingle tPrev).2
          have hm2 : M (p t) (p tNext.succ) = -1 := by rw [← htn_cast]; exact (hsingle tNext).1
          rw [hm1, hm2] at hle; linarith
    · by_cases hL : k ∈ L
      · have hne : k ≠ p 0 := fun h => hL_disj k hL ⟨0, h.symm⟩
        have hle := hM.mulVec_le_sum hv_nn k {k, p 0} (by simp)
        rw [Finset.sum_pair hne, hM.diag k, hv_L k hL, hv_p 0] at hle; linarith
      · by_cases hR : k ∈ R
        · have hne : k ≠ p (Fin.last (m + 1)) := fun h => hR_disj k hR ⟨Fin.last (m + 1), h.symm⟩
          have hle := hM.mulVec_le_sum hv_nn k {k, p (Fin.last (m + 1))} (by simp)
          rw [Finset.sum_pair hne, hM.diag k, hv_R k hR, hv_p (Fin.last (m + 1))] at hle; linarith
        · exfalso; exact hk (by simp [v, hP, hL, hR])

/-! ### Part 3: Simple paths, tree decomposition, and the Dynkin Classification Theorem -/

/-- A simple (injective) path in the Dynkin graph of `M`, of length `m` (`m + 1` vertices). -/
def IsSimplePath (M : Matrix ι ι ℤ) {m : ℕ} (p : Fin (m + 1) → ι) : Prop :=
  Injective p ∧ ∀ t : Fin m, cartanAdj M (p t.castSucc) (p t.succ)

omit [Fintype ι] in
/-- Every reachability witness in an undirected graph `R` yields an injective simple path. -/
lemma exists_simplePath_of_reflTransGen {R : ι → ι → Prop} {x y : ι} (h : ReflTransGen R x y) :
    ∃ (m : ℕ) (p : Fin (m + 1) → ι),
      Injective p ∧ p 0 = x ∧ p (Fin.last m) = y ∧
      ∀ t : Fin m, R (p t.castSucc) (p t.succ) := by
  induction h with
  | refl =>
    exact ⟨0, fun _ => x, fun a b _ => Fin.ext (by omega), rfl, rfl, fun t => Fin.elim0 t⟩
  | @tail b c _ hbc ih =>
    obtain ⟨m, p, hp, hp0, hpm, hstep⟩ := ih
    by_cases hc : c ∈ Set.range p
    · obtain ⟨k, hk⟩ := hc
      refine ⟨k.val, fun i => p ⟨i.val, by omega⟩, ?_, ?_, ?_, ?_⟩
      · intro i j hij
        exact Fin.ext (by simpa using congrArg Fin.val (hp hij))
      · exact hp0
      · have hkl : (⟨(Fin.last k.val).val, by omega⟩ : Fin (m + 1)) = k := Fin.ext (by simp)
        dsimp only; rw [hkl]; exact hk
      · intro t
        exact hstep ⟨t.val, by omega⟩
    · refine ⟨m + 1, Fin.snoc (α := fun _ => ι) p c, ?_, ?_, ?_, ?_⟩
      · intro i j hij
        revert hij
        refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j <;>
          intro hij
        · rfl
        · exfalso
          rw [Fin.snoc_last, Fin.snoc_castSucc] at hij
          exact hc ⟨j', hij.symm⟩
        · exfalso
          rw [Fin.snoc_castSucc, Fin.snoc_last] at hij
          exact hc ⟨i', hij⟩
        · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij
          exact congrArg Fin.castSucc (hp hij)
      · change Fin.snoc (α := fun _ => ι) p c (0 : Fin (m + 1)).castSucc = x
        rw [Fin.snoc_castSucc]; exact hp0
      · exact Fin.snoc_last (α := fun _ => ι) c p
      · intro t
        refine Fin.lastCases ?_ (fun t' => ?_) t
        · change R (Fin.snoc (α := fun _ => ι) p c (Fin.last m).castSucc)
            (Fin.snoc (α := fun _ => ι) p c (Fin.last (m + 1)))
          rw [Fin.snoc_castSucc, Fin.snoc_last, hpm]; exact hbc
        · change R (Fin.snoc (α := fun _ => ι) p c t'.castSucc.castSucc)
            (Fin.snoc (α := fun _ => ι) p c t'.succ.castSucc)
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hstep t'

/-- On a simple path in a finite-type Cartan matrix, non-consecutive vertices are non-adjacent
(otherwise they would form a cycle of length `≥ 3`). -/
lemma not_cartanAdj_of_simplePath_nonadj (hM : M.IsFiniteCartan) {m : ℕ} {p : Fin (m + 1) → ι}
    (hp : IsSimplePath M p) {a b : Fin (m + 1)} (hab : a.val + 1 < b.val) :
    ¬ cartanAdj M (p a) (p b) := by
  intro hadj
  set k := b.val - a.val + 1
  have hk : 3 ≤ k := by omega
  let f : Fin k → ι := fun t => p ⟨a.val + t.val, by omega⟩
  have hf : Injective f := fun t₁ t₂ h => by
    have := congrArg Fin.val (hp.1 h); dsimp at this; exact Fin.ext (by omega)
  apply hM.no_cycle hk f hf
  intro t
  by_cases hlast : t.val + 1 < k
  · have hmod : (t.val + 1) % k = t.val + 1 := Nat.mod_eq_of_lt hlast
    have hst := hp.2 ⟨a.val + t.val, by omega⟩
    have h1 : f t = p (⟨a.val + t.val, by omega⟩ : Fin m).castSucc := rfl
    have h2 : f ⟨(t.val + 1) % k, Nat.mod_lt _ (by omega)⟩ =
        p (⟨a.val + t.val, by omega⟩ : Fin m).succ :=
      congrArg p (Fin.ext (by dsimp; rw [hmod]; omega))
    rw [h1, h2]; exact hst
  · have ht_eq : t.val = b.val - a.val := by omega
    have hmod : (t.val + 1) % k = 0 := by
      rw [show t.val + 1 = k by omega, Nat.mod_self]
    have hfa : f ⟨(t.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = p a := by
      dsimp [f]; congr 1; ext; dsimp; rw [hmod]; omega
    have hfb : f t = p b := by
      dsimp [f]; congr 1; ext; dsimp; omega
    rw [hfa, hfb]
    exact (cartanAdj_symm hM).mp hadj

/-- Reachability from `u` to `x` in the Dynkin graph of `M` without visiting `c`. -/
def ReachAvoiding (M : Matrix ι ι ℤ) (c u x : ι) : Prop :=
  ReflTransGen (fun a b => a ≠ c ∧ b ≠ c ∧ cartanAdj M a b) u x

lemma reachAvoiding_symm (hM : M.IsFiniteCartan) {c u x : ι} (h : ReachAvoiding M c u x) :
    ReachAvoiding M c x u :=
  reflTransGen_symm (fun _ _ ⟨h1, h2, h3⟩ => ⟨h2, h1, (cartanAdj_symm hM).mp h3⟩) h

/-- In a tree (finite-type Cartan matrix), two distinct neighbors `u ≠ v` of `c` cannot reach a
common vertex without passing through `c`. -/
lemma not_reachAvoiding_both (hM : M.IsFiniteCartan) {c u v x : ι}
    (hu : cartanAdj M c u) (hv : cartanAdj M c v) (huv : u ≠ v)
    (hux : ReachAvoiding M c u x) (hvx : ReachAvoiding M c v x) : False := by
  have huv_reach : ReachAvoiding M c u v := hux.trans (reachAvoiding_symm hM hvx)
  obtain ⟨m, p, hp_inj, hp0, hpm, hstep⟩ := exists_simplePath_of_reflTransGen huv_reach
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm : m = 0 := by omega
    subst hm
    exact huv (hp0.symm.trans hpm)
  have hc_not : ∀ i : Fin (m + 1), p i ≠ c := fun i => by
    by_cases hi : i.val < m
    · exact (hstep ⟨i.val, hi⟩).1
    · have : i = Fin.last m := Fin.ext (by simp; omega)
      subst this; rw [hpm]; exact hv.1.symm
  -- Form the cycle `c, p 0, p 1, ..., p m` of length `m + 2 ≥ 3`.
  let f : Fin (m + 2) → ι := Fin.cons c p
  have hf : Injective f := by
    intro a b hab
    revert hab
    refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b <;> intro hab
    · rfl
    · exfalso; simp only [f, Fin.cons_zero, Fin.cons_succ] at hab
      exact hc_not b' hab.symm
    · exfalso; simp only [f, Fin.cons_zero, Fin.cons_succ] at hab
      exact hc_not a' hab
    · simp only [f, Fin.cons_succ] at hab
      exact congrArg Fin.succ (hp_inj hab)
  apply hM.no_cycle (by omega : 3 ≤ m + 2) f hf
  intro t
  refine Fin.cases ?_ (fun t' => ?_) t
  · have h1 : (⟨((0 : Fin (m + 2)).val + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) =
        Fin.succ 0 := Fin.ext (by
          simp only [Fin.val_zero, Fin.val_succ, zero_add]
          exact Nat.mod_eq_of_lt (by omega))
    rw [h1]; simp only [f, Fin.cons_zero, Fin.cons_succ, hp0]; exact hu
  · by_cases hlast : t'.val + 1 < m + 1
    · have hnext : (⟨(t'.succ.val + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) =
          (⟨t'.val + 1, hlast⟩ : Fin (m + 1)).succ := Fin.ext (by
            simp only [Fin.val_succ]
            exact Nat.mod_eq_of_lt (by omega))
      rw [hnext]; simp only [f, Fin.cons_succ]
      exact (hstep ⟨t'.val, by omega⟩).2.2
    · have ht'_eq : t' = Fin.last m := Fin.ext (by simp; omega)
      subst ht'_eq
      have hmod : ((Fin.last m).succ.val + 1) % (m + 2) = 0 := by
        rw [Fin.val_succ, Fin.val_last, Nat.mod_self]
      have hnext : (⟨((Fin.last m).succ.val + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = 0 := by
        ext; dsimp; exact hmod
      rw [hnext]; simp only [f, Fin.cons_succ, Fin.cons_zero, hpm]
      exact (cartanAdj_symm hM).mp hv

/-- In a connected Dynkin graph, every `x ≠ c` is reachable avoiding `c` from some neighbor of `c`. -/
lemma exists_nhd_reachAvoiding (hI : M.IsIndecomposable) {c x : ι} (hx : x ≠ c) :
    ∃ u ∈ cartanNhd M c, ReachAvoiding M c u x := by
  obtain ⟨m, p, hp_inj, hp0, hpm, hstep⟩ :=
    exists_simplePath_of_reflTransGen (reflTransGen_cartanAdj_of_isIndecomposable hI c x)
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm : m = 0 := by omega
    subst hm
    exact hx (hpm.symm.trans hp0)
  let u := p ⟨1, by omega⟩
  have hu_nhd : u ∈ cartanNhd M c := by
    rw [mem_cartanNhd_iff, ← hp0]
    exact hstep ⟨0, by omega⟩
  refine ⟨u, hu_nhd, ?_⟩
  -- Walk along `p 1, p 2, ..., p m`, none of which equals `p 0 = c`.
  have hwalk : ∀ k (hk : 1 ≤ k) (hkm : k ≤ m),
      ReachAvoiding M c u (p ⟨k, by omega⟩) := by
    intro k hk hkm
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ (by omega : 0 < k + 1)) with h0 | hk_pos
      · have hk0 : k = 0 := by omega
        subst hk0; exact ReflTransGen.refl
      · refine (ih (by omega) (by omega)).tail ⟨?_, ?_, hstep ⟨k, by omega⟩⟩
        · intro h; rw [← hp0] at h
          have := congrArg Fin.val (hp_inj h); simp at this; omega
        · intro h; rw [← hp0] at h
          have := congrArg Fin.val (hp_inj h); simp at this
  have hlast : (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp)
  have hfin := hwalk m hm_pos le_rfl
  rwa [hlast, hpm] at hfin

/-- Removing a vertex `u` of degree `≤ 1` from a connected Dynkin graph leaves a connected graph. -/
lemma isIndecomposable_submatrix_erase_leaf (hM : M.IsFiniteCartan) (hI : M.IsIndecomposable)
    {u : ι} (hu : (cartanNhd M u).card ≤ 1) :
    (M.submatrix (Subtype.val : {x : ι // x ≠ u} → ι) Subtype.val).IsIndecomposable := by
  rw [isIndecomposable_iff_reflTransGen]
  intro ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨m, p, hp_inj, hp0, hpm, hstep⟩ :=
    exists_simplePath_of_reflTransGen (reflTransGen_cartanAdj_of_isIndecomposable hI x y)
  have hnot_u : ∀ i : Fin (m + 1), p i ≠ u := by
    intro i hi
    by_cases hi0 : i.val = 0
    · have : i = 0 := Fin.ext hi0
      subst this; exact hx (hp0.symm.trans hi)
    · by_cases him : i.val = m
      · have : i = Fin.last m := Fin.ext him
        subst this; exact hy (hpm.symm.trans hi)
      · -- Interior vertex `p i = u` has TWO distinct neighbors `p (i-1)` and `p (i+1)`.
        have hn1 : p ⟨i.val - 1, by omega⟩ ∈ cartanNhd M u := by
          rw [mem_cartanNhd_iff, ← hi]
          have hst := (cartanAdj_symm hM).mp (hstep ⟨i.val - 1, by omega⟩)
          have h1 : (⟨i.val - 1, by omega⟩ : Fin m).succ = i := Fin.ext (by simp; omega)
          have h2 : (⟨i.val - 1, by omega⟩ : Fin m).castSucc = ⟨i.val - 1, by omega⟩ := rfl
          rwa [h1, h2] at hst
        have hn2 : p ⟨i.val + 1, by omega⟩ ∈ cartanNhd M u := by
          rw [mem_cartanNhd_iff, ← hi]
          exact hstep ⟨i.val, by omega⟩
        have hne : p ⟨i.val - 1, by omega⟩ ≠ p ⟨i.val + 1, by omega⟩ := fun h => by
          have := congrArg Fin.val (hp_inj h); dsimp at this; omega
        have hcard : 2 ≤ (cartanNhd M u).card := by
          calc 2 = ({p ⟨i.val - 1, by omega⟩, p ⟨i.val + 1, by omega⟩} : Finset ι).card :=
                (Finset.card_pair hne).symm
            _ ≤ (cartanNhd M u).card :=
                Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hn1, Finset.singleton_subset_iff.mpr hn2⟩)
        omega
  have hwalk : ∀ k (hk : k ≤ m),
      ReflTransGen (fun a b : {x : ι // x ≠ u} => M a.1 b.1 ≠ 0) ⟨x, hx⟩
        ⟨p ⟨k, by omega⟩, hnot_u ⟨k, by omega⟩⟩ := by
    intro k hk
    induction k with
    | zero =>
      have : (⟨p ⟨0, by omega⟩, hnot_u ⟨0, by omega⟩⟩ : {x : ι // x ≠ u}) = ⟨x, hx⟩ :=
        Subtype.ext hp0
      rw [this]
    | succ k ih =>
      exact (ih (by omega)).tail (hstep ⟨k, by omega⟩).2
  have hfin : (⟨p ⟨m, by omega⟩, hnot_u ⟨m, by omega⟩⟩ : {x : ι // x ≠ u}) = ⟨y, hy⟩ :=
    Subtype.ext hpm
  simpa [hfin] using hwalk m le_rfl

/-- **Path Lemma**: a nonempty connected finite-type Cartan matrix whose every vertex has degree
`≤ 2` and with a distinguished vertex `v₀` of degree `≤ 1` is a simple path starting at `v₀`. -/
lemma exists_path_equiv_of_deg_le_two :
    ∀ (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ},
      Fintype.card ι = n → M.IsFiniteCartan → M.IsIndecomposable →
      (∀ x : ι, (cartanNhd M x).card ≤ 2) →
      ∀ v₀ : ι, (cartanNhd M v₀).card ≤ 1 →
      ∃ e : Fin n ≃ ι, (∀ h0 : 0 < n, e ⟨0, h0⟩ = v₀) ∧
        ∀ i j : Fin n, cartanAdj M (e i) (e j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  intro n
  induction n with
  | zero =>
    intro ι _ _ _ hcard _ _ _ v₀ _
    exact absurd hcard (@Fintype.card_ne_zero _ _ ⟨v₀⟩)
  | succ n ih =>
    intro ι _ _ M hcard hM hI hdeg v₀ hv₀
    rcases n with _ | n
    · -- `|ι| = 1`: unique vertex `v₀`.
      have huniq : ∀ x : ι, x = v₀ := fun x => by
        by_contra hne
        have h2 : 2 ≤ Fintype.card ι := by
          calc 2 = ({x, v₀} : Finset ι).card := (Finset.card_pair hne).symm
            _ ≤ Finset.univ.card := Finset.card_le_univ _
        omega
      refine ⟨{ toFun := fun _ => v₀, invFun := fun _ => 0,
                left_inv := fun i => Fin.ext (by omega),
                right_inv := fun x => (huniq x).symm }, fun _ => rfl, fun i j => ?_⟩
      have hi : i = 0 := Fin.ext (by omega)
      have hj : j = 0 := Fin.ext (by omega)
      subst hi; subst hj
      simp [cartanAdj_irrefl]
    · -- `|ι| = n + 2 ≥ 2`: `v₀` has a unique neighbor `w`.
      have hex_ne : ∃ y : ι, y ≠ v₀ := by
        by_contra hall; push Not at hall
        have hle : Fintype.card ι ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => by
          rw [hall a, hall b]
        omega
      obtain ⟨y, hy⟩ := hex_ne
      obtain ⟨w, hw_nhd, -⟩ := exists_nhd_reachAvoiding hI hy
      have hw_ne : w ≠ v₀ := (mem_cartanNhd_iff.mp hw_nhd).1.symm
      have hv₀_nhd_eq : cartanNhd M v₀ = {w} := by
        have hsub : {w} ⊆ cartanNhd M v₀ := Finset.singleton_subset_iff.mpr hw_nhd
        exact (Finset.eq_of_subset_of_card_le hsub (by simpa using hv₀)).symm
      -- Restrict to `ι' := {x : ι // x ≠ v₀}`.
      let ι' := {x : ι // x ≠ v₀}
      let M' : Matrix ι' ι' ℤ := M.submatrix Subtype.val Subtype.val
      have hcard' : Fintype.card ι' = n + 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]; omega
      have hM' : M'.IsFiniteCartan := hM.submatrix Subtype.val_injective
      have hI' : M'.IsIndecomposable := isIndecomposable_submatrix_erase_leaf hM hI hv₀
      have hnhd_sub : ∀ x : ι', (cartanNhd M' x).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
          (cartanNhd M x.1).erase v₀ := by
        intro x z hz
        obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hz
        rw [Finset.mem_erase, mem_cartanNhd_iff]
        refine ⟨u.2, ?_⟩
        have hadj := mem_cartanNhd_iff.mp hu
        exact ⟨fun h => hadj.1 (Subtype.ext h), hadj.2⟩
      have hdeg' : ∀ x : ι', (cartanNhd M' x).card ≤ 2 := fun x => by
        calc (cartanNhd M' x).card
            = ((cartanNhd M' x).map ⟨Subtype.val, Subtype.val_injective⟩).card :=
              (Finset.card_map _).symm
          _ ≤ ((cartanNhd M x.1).erase v₀).card := Finset.card_le_card (hnhd_sub x)
          _ ≤ (cartanNhd M x.1).card := Finset.card_erase_le
          _ ≤ 2 := hdeg x.1
      have hw_deg' : (cartanNhd M' ⟨w, hw_ne⟩).card ≤ 1 := by
        have hv₀_mem : v₀ ∈ cartanNhd M w :=
          mem_cartanNhd_iff.mpr ((cartanAdj_symm hM).mp (mem_cartanNhd_iff.mp hw_nhd))
        have h1 : (cartanNhd M' ⟨w, hw_ne⟩).card ≤ ((cartanNhd M w).erase v₀).card := by
          calc (cartanNhd M' ⟨w, hw_ne⟩).card
              = ((cartanNhd M' ⟨w, hw_ne⟩).map ⟨Subtype.val, Subtype.val_injective⟩).card :=
                (Finset.card_map _).symm
            _ ≤ ((cartanNhd M w).erase v₀).card := Finset.card_le_card (hnhd_sub ⟨w, hw_ne⟩)
        rw [Finset.card_erase_of_mem hv₀_mem] at h1
        have := hdeg w; omega
      obtain ⟨e', he'0_all, he'_adj⟩ := ih hcard' hM' hI' hdeg' ⟨w, hw_ne⟩ hw_deg'
      have he'0 : e' 0 = ⟨w, hw_ne⟩ := he'0_all (Nat.succ_pos n)
      let e : Fin (n + 2) ≃ ι :=
        { toFun := Fin.cons v₀ (fun i => (e' i).1)
          invFun := fun x => if hx : x = v₀ then 0 else (e'.symm ⟨x, hx⟩).succ
          left_inv := fun i => by
            refine Fin.cases ?_ (fun i' => ?_) i
            · simp
            · simp only [Fin.cons_succ]
              simp [(e' i').2]
          right_inv := fun x => by
            by_cases hx : x = v₀
            · subst hx; simp
            · simp [hx] }
      refine ⟨e, fun _ => rfl, fun i j => ?_⟩
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [e, cartanAdj_irrefl]
      · simp only [e, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
        rw [← mem_cartanNhd_iff, hv₀_nhd_eq, Finset.mem_singleton]
        constructor
        · intro h
          have hj0 : e' j' = ⟨w, hw_ne⟩ := Subtype.ext h
          have hj'0 : j' = 0 := e'.injective (hj0.trans he'0.symm)
          subst hj'0; left; rfl
        · intro h
          have hj'0 : j' = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
          subst hj'0; exact congrArg Subtype.val he'0
      · simp only [e, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
        rw [cartanAdj_symm hM, ← mem_cartanNhd_iff, hv₀_nhd_eq, Finset.mem_singleton]
        constructor
        · intro h
          have hi0 : e' i' = ⟨w, hw_ne⟩ := Subtype.ext h
          have hi'0 : i' = 0 := e'.injective (hi0.trans he'0.symm)
          subst hi'0; right; rfl
        · intro h
          have hi'0 : i' = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
          subst hi'0; exact congrArg Subtype.val he'0
      · simp only [e, Equiv.coe_fn_mk, Fin.cons_succ, Fin.val_succ]
        have hiff : cartanAdj M (e' i').1 (e' j').1 ↔ cartanAdj M' (e' i') (e' j') := by
          simp only [cartanAdj, M', Matrix.submatrix_apply, ne_eq, Subtype.val_injective.eq_iff]
        rw [hiff, he'_adj i' j']
        omega

/-! #### Forbidden affine diagrams `F̃_4`, `Ẽ_6`, `Ẽ_7`, `Ẽ_8` -/

/-- **Forbidden `F̃_4` (long-side extension)**: no 5-vertex path `u₂ - u₁ - u₀ => v₀ - v₁`. -/
lemma _root_.Matrix.IsFiniteCartan.no_affineF4_left (hM : M.IsFiniteCartan)
    (f : Fin 5 → ι) (hf : Injective f)
    (h01 : M (f 0) (f 1) = -1 ∧ M (f 1) (f 0) = -1)
    (h12 : M (f 1) (f 2) = -1 ∧ M (f 2) (f 1) = -1)
    (h23 : M (f 2) (f 3) = -2 ∧ M (f 3) (f 2) = -1)
    (h34 : M (f 3) (f 4) = -1 ∧ M (f 4) (f 3) = -1) : False := by
  let w : Fin 5 → ℤ := ![1, 2, 3, 2, 1]
  let v : ι → ℤ := fun x => ∑ t : Fin 5, if x = f t then w t else 0
  have hv_f : ∀ t : Fin 5, v (f t) = w t := fun t => by
    dsimp [v]; rw [Finset.sum_eq_single t]
    · simp
    · intro s _ hs; exact ite_eq_right_iff.mpr fun h => absurd (hf h).symm hs
    · intro h; exact absurd (Finset.mem_univ _) h
  have hv_nn : ∀ x, 0 ≤ v x := fun x => Finset.sum_nonneg fun t _ => by
    split_ifs <;> [fin_cases t <;> decide; exact le_rfl]
  have hne : ∀ a b : Fin 5, a ≠ b → f a ≠ f b := fun a b h => fun h' => h (hf h')
  apply hM.not_exists_nonneg_mulVec_nonpos v
  · intro hv; have := congrFun hv (f 0); rw [hv_f 0] at this; simp [w] at this
  · exact hv_nn
  · intro x hx
    have hx_mem : ∃ t : Fin 5, x = f t := by
      by_contra h; push Not at h; apply hx
      dsimp [v]; exact Finset.sum_eq_zero fun t _ => ite_eq_right_iff.mpr fun h' => absurd h' (h t)
    obtain ⟨t, rfl⟩ := hx_mem
    fin_cases t
    · have hle := hM.mulVec_le_sum hv_nn (f 0) {f 0, f 1} (by simp)
      rw [Finset.sum_pair (hne 0 1 (by decide)), hM.diag _, hv_f 0, hv_f 1, h01.1] at hle
      simpa [w] using hle
    · have hle := hM.mulVec_le_sum hv_nn (f 1) {f 1, f 0, f 2} (by simp)
      rw [Finset.sum_insert (by simp [hne 1 0 (by decide), hne 1 2 (by decide)]),
        Finset.sum_pair (hne 0 2 (by decide)), hM.diag _, hv_f 1, hv_f 0, hv_f 2, h01.2, h12.1] at hle
      simpa [w] using hle
    · have hle := hM.mulVec_le_sum hv_nn (f 2) {f 2, f 1, f 3} (by simp)
      rw [Finset.sum_insert (by simp [hne 2 1 (by decide), hne 2 3 (by decide)]),
        Finset.sum_pair (hne 1 3 (by decide)), hM.diag _, hv_f 2, hv_f 1, hv_f 3, h12.2, h23.1] at hle
      simpa [w] using hle
    · have hle := hM.mulVec_le_sum hv_nn (f 3) {f 3, f 2, f 4} (by simp)
      rw [Finset.sum_insert (by simp [hne 3 2 (by decide), hne 3 4 (by decide)]),
        Finset.sum_pair (hne 2 4 (by decide)), hM.diag _, hv_f 3, hv_f 2, hv_f 4, h23.2, h34.1] at hle
      simpa [w] using hle
    · have hle := hM.mulVec_le_sum hv_nn (f 4) {f 4, f 3} (by simp)
      rw [Finset.sum_pair (hne 4 3 (by decide)), hM.diag _, hv_f 4, hv_f 3, h34.2] at hle
      simpa [w] using hle

/-- **Forbidden `F̃_4` (short-side extension)**: no 5-vertex path `u₁ - u₀ => v₀ - v₁ - v₂`. -/
lemma _root_.Matrix.IsFiniteCartan.no_affineF4_right (hM : M.IsFiniteCartan)
    (f : Fin 5 → ι) (hf : Injective f)
    (h01 : M (f 0) (f 1) = -1 ∧ M (f 1) (f 0) = -1)
    (h12 : M (f 1) (f 2) = -2 ∧ M (f 2) (f 1) = -1)
    (h23 : M (f 2) (f 3) = -1 ∧ M (f 3) (f 2) = -1)
    (h34 : M (f 3) (f 4) = -1 ∧ M (f 4) (f 3) = -1) : False := by
  let w : Fin 5 → ℤ := ![2, 4, 3, 2, 1]
  let v : ι → ℤ := fun x => ∑ t : Fin 5, if x = f t then w t else 0
  have hv_f : ∀ t : Fin 5, v (f t) = w t := fun t => by
    dsimp [v]; rw [Finset.sum_eq_single t]
    · simp
    · intro s _ hs; exact ite_eq_right_iff.mpr fun h => absurd (hf h).symm hs
    · intro h; exact absurd (Finset.mem_univ _) h
  have hv_nn : ∀ x, 0 ≤ v x := fun x => Finset.sum_nonneg fun t _ => by
    split_ifs <;> [fin_cases t <;> decide; exact le_rfl]
  have hne : ∀ a b : Fin 5, a ≠ b → f a ≠ f b := fun a b h => fun h' => h (hf h')
  apply hM.not_exists_nonneg_mulVec_nonpos v
  · intro hv; have := congrFun hv (f 0); rw [hv_f 0] at this; simp [w] at this
  · exact hv_nn
  · intro x hx
    have hx_mem : ∃ t : Fin 5, x = f t := by
      by_contra h; push Not at h; apply hx
      dsimp [v]; exact Finset.sum_eq_zero fun t _ => ite_eq_right_iff.mpr fun h' => absurd h' (h t)
    obtain ⟨t, rfl⟩ := hx_mem
    fin_cases t
    · have hle := hM.mulVec_le_sum hv_nn (f 0) {f 0, f 1} (by simp)
      rw [Finset.sum_pair (hne 0 1 (by decide)), hM.diag _, hv_f 0, hv_f 1, h01.1] at hle
      simpa [w] using hle
    · have hle := hM.mulVec_le_sum hv_nn (f 1) {f 1, f 0, f 2} (by simp)
      rw [Finset.sum_insert (by simp [hne 1 0 (by decide), hne 1 2 (by decide)]),
        Finset.sum_pair (hne 0 2 (by decide)), hM.diag _, hv_f 1, hv_f 0, hv_f 2, h01.2, h12.1] at hle
      simpa [w] using hle
    · have hle := hM.mulVec_le_sum hv_nn (f 2) {f 2, f 1, f 3} (by simp)
      rw [Finset.sum_insert (by simp [hne 2 1 (by decide), hne 2 3 (by decide)]),
        Finset.sum_pair (hne 1 3 (by decide)), hM.diag _, hv_f 2, hv_f 1, hv_f 3, h12.2, h23.1] at hle
      simpa [w] using hle
    · have hle := hM.mulVec_le_sum hv_nn (f 3) {f 3, f 2, f 4} (by simp)
      rw [Finset.sum_insert (by simp [hne 3 2 (by decide), hne 3 4 (by decide)]),
        Finset.sum_pair (hne 2 4 (by decide)), hM.diag _, hv_f 3, hv_f 2, hv_f 4, h23.2, h34.1] at hle
      simpa [w] using hle
    · have hle := hM.mulVec_le_sum hv_nn (f 4) {f 4, f 3} (by simp)
      rw [Finset.sum_pair (hne 4 3 (by decide)), hM.diag _, hv_f 4, hv_f 3, h34.2] at hle
      simpa [w] using hle

/-- Helper for simply-laced forbidden affine diagrams (`Ẽ_6`, `Ẽ_7`, `Ẽ_8`): given `k` distinct
vertices `f : Fin k → ι` with weights `w : Fin k → ℤ` (`0 < w t`), if at every vertex `t` the sum
of weights of `f`-neighbors of `f t` is `≥ 2 * w t`, we get a contradiction. -/
lemma _root_.Matrix.IsFiniteCartan.no_simplyLaced_subdiagram (hM : M.IsFiniteCartan) {k : ℕ}
    (hk : 0 < k) (f : Fin k → ι) (hf : Injective f) (w : Fin k → ℤ) (hw : ∀ t, 0 < w t)
    (hdom : ∀ t : Fin k, 2 * w t ≤
      ∑ s ∈ Finset.univ.filter (fun s => M (f t) (f s) ≤ -1), w s) : False := by
  let v : ι → ℤ := fun x => ∑ t : Fin k, if x = f t then w t else 0
  have hv_f : ∀ t : Fin k, v (f t) = w t := fun t => by
    dsimp [v]; rw [Finset.sum_eq_single t]
    · simp
    · intro s _ hs; exact ite_eq_right_iff.mpr fun h => absurd (hf h).symm hs
    · intro h; exact absurd (Finset.mem_univ _) h
  have hv_nn : ∀ x, 0 ≤ v x := fun x => Finset.sum_nonneg fun t _ => by
    split_ifs with h
    · exact (hw t).le
    · exact le_rfl
  apply hM.not_exists_nonneg_mulVec_nonpos v
  · intro hv; have := congrFun hv (f ⟨0, hk⟩); rw [hv_f ⟨0, hk⟩] at this
    exact (hw ⟨0, hk⟩).ne' this
  · exact hv_nn
  · intro x hx
    have hx_mem : ∃ t : Fin k, x = f t := by
      by_contra h; push Not at h; apply hx
      dsimp [v]; exact Finset.sum_eq_zero fun t _ => ite_eq_right_iff.mpr fun h' => absurd h' (h t)
    obtain ⟨t, rfl⟩ := hx_mem
    let N := Finset.univ.filter (fun s : Fin k => M (f t) (f s) ≤ -1)
    have ht_notN : t ∉ N := by
      simp only [N, Finset.mem_filter, Finset.mem_univ, true_and, hM.diag (f t)]; omega
    have hle := hM.mulVec_le_sum hv_nn (f t) (insert (f t) (N.image f)) (by simp)
    have hft_not : f t ∉ N.image f := fun h => by
      obtain ⟨s, hs, hfs⟩ := Finset.mem_image.mp h
      exact ht_notN (hf hfs ▸ hs)
    rw [Finset.sum_insert hft_not, hM.diag (f t), hv_f t, Finset.sum_image (fun a _ b _ h => hf h)] at hle
    have hN_le : ∑ s ∈ N, M (f t) (f s) * v (f s) ≤ -(∑ s ∈ N, w s) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun s hs => ?_
      rw [hv_f s]
      have hms : M (f t) (f s) ≤ -1 := (Finset.mem_filter.mp hs).2
      nlinarith [hw s]
    linarith [hdom t]

/-! #### Main Dynkin Classification Theorem -/

/-- Helper: every adjacent pair in a finite-type Cartan matrix has `(M i j, M j i)` in the five
standard pairs. -/
lemma cartanAdj_entry_cases (hM : M.IsFiniteCartan) {i j : ι} (h : cartanAdj M i j) :
    (M i j = -1 ∧ M j i = -1) ∨
    (M i j = -2 ∧ M j i = -1) ∨ (M i j = -1 ∧ M j i = -2) ∨
    (M i j = -3 ∧ M j i = -1) ∨ (M i j = -1 ∧ M j i = -3) := by
  have h1 := cartanAdj_entry_le_neg_one hM h
  have h2 := cartanAdj_entry_le_neg_one hM ((cartanAdj_symm hM).mp h)
  have h3 := hM.mul_comm_le_three h.1
  have hb1 : -3 ≤ M i j := by nlinarith
  have hb2 : -3 ≤ M j i := by nlinarith
  interval_cases (M i j) <;> interval_cases (M j i) <;> omega

/-- A vertex `c` is *heavy* if either it has degree `3` or it is incident to an edge of weight `≥ 2`.
In a connected finite-type Cartan matrix without triple edges, any two distinct heavy features are
forbidden by `no_heavy_chain`. -/
private lemma exists_unique_heavy_feature (hM : M.IsFiniteCartan) (hI : M.IsIndecomposable)
    (hno3 : ∀ i j : ι, i ≠ j → M i j * M j i ≤ 2) :
    -- Either no branch point and no double edge,
    ((∀ x : ι, (cartanNhd M x).card ≤ 2) ∧ ∀ i j : ι, i ≠ j → M i j * M j i ≤ 1) ∨
    -- Or no branch point and a unique double edge `(u, v)` with `M u v = -2`, `M v u = -1`,
    ((∀ x : ι, (cartanNhd M x).card ≤ 2) ∧
      ∃ u v : ι, u ≠ v ∧ M u v = -2 ∧ M v u = -1 ∧
        ∀ i j : ι, i ≠ j → M i j * M j i = 2 → (i = u ∧ j = v) ∨ (i = v ∧ j = u)) ∨
    -- Or no double edge and a unique branch point `c` of degree `3`.
    ((∀ i j : ι, i ≠ j → M i j * M j i ≤ 1) ∧
      ∃ c : ι, (cartanNhd M c).card = 3 ∧ ∀ x : ι, x ≠ c → (cartanNhd M x).card ≤ 2) := by
  -- Helper: weight of a subset `S ⊆ cartanNhd M x`.
  have hno_branch_and_double_same : ∀ c u : ι, (cartanNhd M c).card = 3 →
      c ≠ u → M c u * M u c ≠ 2 := by
    intro c u hdeg hcu hwt
    have hu_mem : u ∈ cartanNhd M c := mem_cartanNhd_iff.mpr ⟨hcu, fun h0 => by simp [h0] at hwt⟩
    have hsub : cartanNhd M c ⊆ Finset.univ.erase c := fun x hx =>
      Finset.mem_erase.mpr ⟨((mem_cartanNhd_iff.mp hx).1).symm, Finset.mem_univ x⟩
    have hsum_ge : 4 ≤ ∑ x ∈ Finset.univ.erase c, M c x * M x c := by
      have h1 : ∑ x ∈ cartanNhd M c, M c x * M x c ≤
          ∑ x ∈ Finset.univ.erase c, M c x * M x c :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun x hx _ =>
          mul_nonneg_of_nonpos_of_nonpos
            (hM.offDiag_nonpos c x (Finset.mem_erase.mp hx).1.symm)
            (hM.offDiag_nonpos x c (Finset.mem_erase.mp hx).1)
      have h2 : ∑ x ∈ (cartanNhd M c).erase u, (1 : ℤ) ≤
          ∑ x ∈ (cartanNhd M c).erase u, M c x * M x c :=
        Finset.sum_le_sum fun x hx =>
          cartanAdj_weight_pos hM (mem_cartanNhd_iff.mp (Finset.mem_erase.mp hx).2)
      rw [← Finset.add_sum_erase _ _ hu_mem, hwt] at h1
      have hcard : ((cartanNhd M c).erase u).card = 2 := by
        rw [Finset.card_erase_of_mem hu_mem, hdeg]
      simp only [Finset.sum_const, hcard, nsmul_eq_mul, mul_one] at h2
      norm_cast at h2
      linarith
    linarith [hM.sum_edgeWeight_le_three c]
  have hno_two_double_same : ∀ c u v : ι, c ≠ u → c ≠ v → u ≠ v →
      M c u * M u c = 2 → M c v * M v c ≠ 2 := by
    intro c u v hcu hcv huv hwu hwv
    have hsub : ({u, v} : Finset ι) ⊆ Finset.univ.erase c :=
      Finset.insert_subset_iff.mpr ⟨Finset.mem_erase.mpr ⟨hcu.symm, Finset.mem_univ _⟩,
        Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hcv.symm, Finset.mem_univ _⟩)⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => M c x * M x c) hsub
      fun x hx _ => mul_nonneg_of_nonpos_of_nonpos
        (hM.offDiag_nonpos c x (Finset.mem_erase.mp hx).1.symm)
        (hM.offDiag_nonpos x c (Finset.mem_erase.mp hx).1)
    rw [Finset.sum_pair huv, hwu, hwv] at hle
    linarith [hM.sum_edgeWeight_le_three c]
  -- Core contradiction: if there are two distinct heavy vertices `x ≠ y` with disjoint sets `L, R`
  -- of external neighbors of weight `≥ 2` on the shortest path between `x` and `y`, pick a MINIMAL
  -- simple path between ANY two heavy vertices where a vertex is heavy if `deg = 3` or it has a
  -- double-edge neighbor NOT on the path!
  -- Actually even cleaner: define a "feature" as either a degree-3 vertex `c` or a double edge `{u, v}`.
  -- First prove: NO TWO DISTINCT DOUBLE EDGES, NO TWO BRANCH POINTS, AND NO BRANCH POINT + DOUBLE EDGE.
  -- Helper: given a simple path `p : Fin (m + 2) → ι` with all edges single, and `L ⊆ cartanNhd M (p 0)`
  -- excluding `p 1` with weight `≥ 2`, and `R ⊆ cartanNhd M (p (m+1))` excluding `p m` with weight `≥ 2`,
  -- obtain `False` via `no_heavy_chain`!
  have hkill_chain : ∀ {m : ℕ} (p : Fin (m + 2) → ι), IsSimplePath M p →
      (∀ t : Fin (m + 1), M (p t.castSucc) (p t.succ) = -1 ∧ M (p t.succ) (p t.castSucc) = -1) →
      ∀ (L R : Finset ι),
        (∀ a ∈ L, cartanAdj M (p 0) a ∧ a ≠ p 1) →
        (∀ b ∈ R, cartanAdj M (p (Fin.last (m + 1))) b ∧ b ≠ p (Fin.last m).castSucc) →
        2 ≤ ∑ a ∈ L, M (p 0) a * M a (p 0) →
        2 ≤ ∑ b ∈ R, M (p (Fin.last (m + 1))) b * M b (p (Fin.last (m + 1))) →
        False := by
    intro m p hp hsingle L R hL hR hLwt hRwt
    have hL_disj : ∀ a ∈ L, a ∉ Set.range p := by
      rintro a ha ⟨k, rfl⟩
      have hk0 : k ≠ 0 := fun h => (hL _ ha).1.1 (by rw [h])
      have hk1 : k ≠ 1 := fun h => (hL _ ha).2 (by rw [h])
      have hgt : (0 : Fin (m + 2)).val + 1 < k.val := by
        have h0 : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
        have h1 : k.val ≠ 1 := fun h => hk1 (Fin.ext h)
        simp; omega
      exact not_cartanAdj_of_simplePath_nonadj hM hp hgt (hL _ ha).1
    have hR_disj : ∀ b ∈ R, b ∉ Set.range p := by
      rintro b hb ⟨k, rfl⟩
      have hkm1 : k ≠ Fin.last (m + 1) := fun h => (hR _ hb).1.1 (by rw [h])
      have hkm : k ≠ (Fin.last m).castSucc := fun h => (hR _ hb).2 (by rw [h])
      have hlt : k.val + 1 < (Fin.last (m + 1)).val := by
        have h1 : k.val ≠ m + 1 := fun h => hkm1 (Fin.ext h)
        have h2 : k.val ≠ m := fun h => hkm (Fin.ext h)
        have := k.isLt; simp; omega
      exact not_cartanAdj_of_simplePath_nonadj hM hp hlt ((cartanAdj_symm hM).mp (hR _ hb).1)
    have hLR_disj : Disjoint L R := by
      rw [Finset.disjoint_left]
      intro z hzL hzR
      -- `p 0 - p 1 - ... - p (m+1) - z - p 0` is a simple cycle of length `m + 3 ≥ 3`!
      let f : Fin (m + 3) → ι := Fin.snoc p z
      have hf : Injective f := by
        intro a b hab
        revert hab
        refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b <;>
          intro hab
        · rfl
        · simp only [f, Fin.snoc_last, Fin.snoc_castSucc] at hab
          exact absurd ⟨b', hab.symm⟩ (hL_disj z hzL)
        · simp only [f, Fin.snoc_castSucc, Fin.snoc_last] at hab
          exact absurd ⟨a', hab⟩ (hL_disj z hzL)
        · simp only [f, Fin.snoc_castSucc] at hab
          exact congrArg Fin.castSucc (hp.1 hab)
      apply hM.no_cycle (by omega : 3 ≤ m + 3) f hf
      intro t
      refine Fin.lastCases ?_ (fun t' => ?_) t
      · have hmod : ((Fin.last (m + 2)).val + 1) % (m + 3) = 0 := by
          rw [Fin.val_last, Nat.mod_self]
        have h0 : (⟨((Fin.last (m + 2)).val + 1) % (m + 3), Nat.mod_lt _ (by omega)⟩ : Fin (m + 3)) =
            (0 : Fin (m + 2)).castSucc := by ext; dsimp; exact hmod
        rw [h0]; simp only [f, Fin.snoc_last, Fin.snoc_castSucc]
        exact (cartanAdj_symm hM).mp (hL z hzL).1
      · by_cases ht : t'.val + 1 < m + 2
        · have hmod : (t'.castSucc.val + 1) % (m + 3) = t'.val + 1 := by
            rw [Fin.val_castSucc]; exact Nat.mod_eq_of_lt (by omega)
          have hnext : (⟨(t'.castSucc.val + 1) % (m + 3), Nat.mod_lt _ (by omega)⟩ : Fin (m + 3)) =
              (⟨t'.val + 1, ht⟩ : Fin (m + 2)).castSucc := by ext; dsimp; exact hmod
          rw [hnext]; simp only [f, Fin.snoc_castSucc]
          exact hp.2 ⟨t'.val, by omega⟩
        · have ht_eq : t' = Fin.last (m + 1) := Fin.ext (by simp; omega)
          subst ht_eq
          have hmod : ((Fin.last (m + 1)).castSucc.val + 1) % (m + 3) = m + 2 := by
            rw [Fin.val_castSucc, Fin.val_last]; exact Nat.mod_eq_of_lt (by omega)
          have hnext : (⟨((Fin.last (m + 1)).castSucc.val + 1) % (m + 3), Nat.mod_lt _ (by omega)⟩ :
              Fin (m + 3)) = Fin.last (m + 2) := by ext; dsimp; exact hmod
          rw [hnext]; simp only [f, Fin.snoc_castSucc, Fin.snoc_last]
          exact (hR z hzR).1
    exact hM.no_heavy_chain p hp.1 hsingle L R hL_disj hR_disj hLR_disj hLwt hRwt
  -- Helper: on any path with an interior double edge, truncate to the first double edge!
  -- Actually let's prove directly:
  -- (A) If there is a double edge `u₀ - v₀`, then there is NO other double edge and NO branch point!
  have hdouble_unique : ∀ u₀ v₀ : ι, u₀ ≠ v₀ → M u₀ v₀ * M v₀ u₀ = 2 →
      (∀ x : ι, (cartanNhd M x).card ≤ 2) ∧
      ∀ i j : ι, i ≠ j → M i j * M j i = 2 → (i = u₀ ∧ j = v₀) ∨ (i = v₀ ∧ j = u₀) := by
    intro u₀ v₀ huv₀ hwt₀
    -- Define the set of vertices that are EITHER a branch point OR an endpoint of a double edge
    -- other than `{u₀, v₀}`: call such a vertex `Bad`.
    let Bad (x : ι) : Prop :=
      (cartanNhd M x).card = 3 ∨
        ∃ y : ι, x ≠ y ∧ M x y * M y x = 2 ∧ ¬ ((x = u₀ ∧ y = v₀) ∨ (x = v₀ ∧ y = u₀))
    suffices hnoBad : ∀ x : ι, ¬ Bad x by
      refine ⟨fun x => ?_, fun i j hij hwt => ?_⟩
      · have hle := card_cartanNhd_le_three hM x
        have hne : (cartanNhd M x).card ≠ 3 := fun h => hnoBad x (Or.inl h)
        omega
      · by_contra hnot
        exact hnoBad i (Or.inr ⟨j, hij, hwt, hnot⟩)
    intro x₀ hx₀
    -- Take a simple path from `u₀` to `x₀` of MINIMAL length among all `(start ∈ {u₀, v₀}, target with Bad)`.
    -- Better: induct on the length `m` of a simple path `p` from `{u₀, v₀}` to a `Bad` vertex!
    have hex_path : ∃ (m : ℕ) (p : Fin (m + 1) → ι),
        IsSimplePath M p ∧ (p 0 = u₀ ∨ p 0 = v₀) ∧ Bad (p (Fin.last m)) := by
      obtain ⟨m, p, hp_inj, hp0, hpm, hstep⟩ :=
        exists_simplePath_of_reflTransGen (reflTransGen_cartanAdj_of_isIndecomposable hI u₀ x₀)
      exact ⟨m, p, ⟨hp_inj, hstep⟩, Or.inl hp0, hpm ▸ hx₀⟩
    -- Take the minimum `m`!
    classical
    obtain ⟨p, hp, hp0, hpm⟩ := Nat.find_spec hex_path
    have hmin : ∀ m' < Nat.find hex_path, ∀ p' : Fin (m' + 1) → ι,
        IsSimplePath M p' → (p' 0 = u₀ ∨ p' 0 = v₀) → ¬ Bad (p' (Fin.last m')) :=
      fun m' hm' p' hp' hp'0 hbad' => Nat.find_min hex_path hm' ⟨p', hp', hp'0, hbad'⟩
    generalize hfind : Nat.find hex_path = d at p hp hp0 hpm hmin
    -- Check `d = 0`: `p 0 ∈ {u₀, v₀}` cannot be `Bad`!
    rcases d with _ | m
    · simp only [Fin.last_zero] at hpm
      rcases hpm with hdeg | ⟨y, hny, hwy, hnot⟩
      · rcases hp0 with h | h
        · exact hno_branch_and_double_same u₀ v₀ (h ▸ hdeg) huv₀ hwt₀
        · exact hno_branch_and_double_same v₀ u₀ (h ▸ hdeg) huv₀.symm (by linarith)
      · rcases hp0 with h | h
        · rw [h] at hny hwy hnot
          have hy_ne : y ≠ v₀ := fun hy => hnot (Or.inl ⟨rfl, hy⟩)
          exact hno_two_double_same u₀ v₀ y huv₀ hny hy_ne.symm hwt₀ hwy
        · rw [h] at hny hwy hnot
          have hy_ne : y ≠ u₀ := fun hy => hnot (Or.inr ⟨rfl, hy⟩)
          exact hno_two_double_same v₀ u₀ y huv₀.symm hny hy_ne.symm (by linarith) hwy
    · -- `m + 1 ≥ 1`: First note `p 1 ∉ {u₀, v₀}` (otherwise truncate from `p 1`, shorter path!).
      have hp1_not : p 1 ≠ u₀ ∧ p 1 ≠ v₀ := by
        constructor <;> intro h1
        · exact hmin m (Nat.lt_succ_self m) (fun i => p i.succ)
            ⟨fun a b h => Fin.succ_injective _ (hp.1 h), fun t => hp.2 t.succ⟩ (Or.inl h1) hpm
        · exact hmin m (Nat.lt_succ_self m) (fun i => p i.succ)
            ⟨fun a b h => Fin.succ_injective _ (hp.1 h), fun t => hp.2 t.succ⟩ (Or.inr h1) hpm
      -- Second, NO interior vertex `p t` (`t < m + 1`) is `Bad`!
      have hno_bad_lt : ∀ t : Fin (m + 1), ¬ Bad (p t.castSucc) := fun t hbad =>
        hmin t.val (by omega) (fun i : Fin (t.val + 1) => p ⟨i.val, by omega⟩)
          ⟨fun a b h => Fin.ext (by simpa using congrArg Fin.val (hp.1 h)),
           fun s => hp.2 ⟨s.val, by omega⟩⟩
          hp0 (by
            have hidx : (⟨(Fin.last t.val).val, by omega⟩ : Fin (m + 2)) = t.castSucc :=
              Fin.ext (by simp)
            rwa [hidx])
      -- Therefore every edge `t` along `p` is a SINGLE edge!
      have hsingle : ∀ t : Fin (m + 1),
          M (p t.castSucc) (p t.succ) = -1 ∧ M (p t.succ) (p t.castSucc) = -1 := by
        intro t
        have hadj := hp.2 t
        have hle2 := hno3 _ _ hadj.1
        have hne2 : M (p t.castSucc) (p t.succ) * M (p t.succ) (p t.castSucc) ≠ 2 := by
          intro hwt2
          by_cases hsame : (p t.castSucc = u₀ ∧ p t.succ = v₀) ∨ (p t.castSucc = v₀ ∧ p t.succ = u₀)
          · have hts_in : p t.succ = u₀ ∨ p t.succ = v₀ := by tauto
            have hshort : m + 1 - t.succ.val < m + 1 := by rw [Fin.val_succ]; omega
            exact hmin (m + 1 - t.succ.val) hshort
              (fun i : Fin (m + 1 - t.succ.val + 1) => p ⟨t.succ.val + i.val, by omega⟩)
              ⟨fun a b h => Fin.ext (by have := congrArg Fin.val (hp.1 h); dsimp at this; omega),
               fun s => hp.2 ⟨t.succ.val + s.val, by omega⟩⟩
              hts_in (by
                have hidx : (⟨t.succ.val + (Fin.last (m + 1 - t.succ.val)).val, by omega⟩ :
                    Fin (m + 2)) = Fin.last (m + 1) := Fin.ext (by simp; omega)
                rwa [hidx])
          · exact hno_bad_lt t (Or.inr ⟨p t.succ, hadj.1, hwt2, hsame⟩)
        rcases cartanAdj_entry_cases hM hadj with h | h | h | h | h
        · exact h
        · exfalso; exact hne2 (by rw [h.1, h.2]; norm_num)
        · exfalso; exact hne2 (by rw [h.1, h.2]; norm_num)
        · exfalso; rw [h.1, h.2] at hle2; norm_num at hle2
        · exfalso; rw [h.1, h.2] at hle2; norm_num at hle2
      -- Left set `L`: the other endpoint of the double edge `{u₀, v₀}`!
      let wL : ι := if p 0 = u₀ then v₀ else u₀
      have hwL_adj : cartanAdj M (p 0) wL := by
        rcases hp0 with h | h
        · simp only [wL, h, ↓reduceIte]
          exact ⟨huv₀, fun h0 => by simp [h0] at hwt₀⟩
        · simp only [wL, h, huv₀.symm, ↓reduceIte]
          exact ⟨huv₀.symm, fun h0 => by simp [h0] at hwt₀⟩
      have hwL_ne1 : wL ≠ p 1 := by
        dsimp [wL]; split_ifs <;> [exact hp1_not.2.symm; exact hp1_not.1.symm]
      have hwL_wt : M (p 0) wL * M wL (p 0) = 2 := by
        rcases hp0 with h | h
        · simp [wL, h, hwt₀]
        · simp only [wL, h, huv₀.symm, ↓reduceIte]; linarith
      -- Right set `R`: from `Bad (p (Fin.last (m + 1)))`!
      rcases hpm with hdegR | ⟨yR, hnyR, hwyR, hnotR⟩
      · -- Branch point at right end: `R = (cartanNhd M (p (last (m+1)))).erase (p (last m).castSucc)`!
        let R := (cartanNhd M (p (Fin.last (m + 1)))).erase (p (Fin.last m).castSucc)
        have hprev_mem : p (Fin.last m).castSucc ∈ cartanNhd M (p (Fin.last (m + 1))) := by
          rw [mem_cartanNhd_iff]
          have hs := hp.2 (Fin.last m)
          have h1 : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext (by simp)
          rw [h1] at hs
          exact (cartanAdj_symm hM).mp hs
        have hR_card : R.card = 2 := by rw [Finset.card_erase_of_mem hprev_mem, hdegR]
        have hR_wt : 2 ≤ ∑ b ∈ R, M (p (Fin.last (m + 1))) b * M b (p (Fin.last (m + 1))) := by
          calc (2 : ℤ) = ∑ _b ∈ R, (1 : ℤ) := by simp [hR_card]
            _ ≤ ∑ b ∈ R, M (p (Fin.last (m + 1))) b * M b (p (Fin.last (m + 1))) :=
                Finset.sum_le_sum fun b hb =>
                  cartanAdj_weight_pos hM (mem_cartanNhd_iff.mp (Finset.mem_erase.mp hb).2)
        exact hkill_chain p hp hsingle {wL} R
          (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact ⟨hwL_adj, hwL_ne1⟩)
          (fun b hb => ⟨mem_cartanNhd_iff.mp (Finset.mem_erase.mp hb).2, (Finset.mem_erase.mp hb).1⟩)
          (by simp [hwL_wt]) hR_wt
      · -- Double edge at right end: `yR ≠ p (last m).castSucc` (since the last edge of `p` is single!).
        have hyR_ne : yR ≠ p (Fin.last m).castSucc := by
          intro h
          have hs := (hsingle (Fin.last m)).2
          have hs1 := (hsingle (Fin.last m)).1
          have h1 : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext (by simp)
          rw [h1] at hs hs1
          rw [h, hs, hs1] at hwyR; norm_num at hwyR
        have hyR_adj : cartanAdj M (p (Fin.last (m + 1))) yR :=
          ⟨hnyR, fun h0 => by simp [h0] at hwyR⟩
        exact hkill_chain p hp hsingle {wL} {yR}
          (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact ⟨hwL_adj, hwL_ne1⟩)
          (fun b hb => by rw [Finset.mem_singleton.mp hb]; exact ⟨hyR_adj, hyR_ne⟩)
          (by simp [hwL_wt]) (by simp [hwyR])
  -- Now split on whether ANY double edge exists!
  by_cases hdouble : ∃ u v : ι, u ≠ v ∧ M u v * M v u = 2
  · obtain ⟨u, v, huv, hwt⟩ := hdouble
    obtain ⟨hdeg, huniq⟩ := hdouble_unique u v huv hwt
    right; left
    refine ⟨hdeg, ?_⟩
    rcases cartanAdj_entry_cases hM ⟨huv, fun h0 => by simp [h0] at hwt⟩ with h | h | h | h | h
    · exfalso; rw [h.1, h.2] at hwt; norm_num at hwt
    · exact ⟨u, v, huv, h.1, h.2, huniq⟩
    · exact ⟨v, u, huv.symm, h.2, h.1, fun i j hij hw => (huniq i j hij hw).symm⟩
    · exfalso; rw [h.1, h.2] at hwt; norm_num at hwt
    · exfalso; rw [h.1, h.2] at hwt; norm_num at hwt
  · -- No double edge! Every adjacent pair is `(-1, -1)`.
    push Not at hdouble
    have hsingle_all : ∀ i j : ι, i ≠ j → M i j * M j i ≤ 1 := fun i j hij => by
      have hle2 := hno3 i j hij
      have hne2 := hdouble i j hij
      omega
    have hsingle_adj : ∀ i j : ι, cartanAdj M i j → M i j = -1 ∧ M j i = -1 := fun i j hadj => by
      have hle1 := hsingle_all i j hadj.1
      rcases cartanAdj_entry_cases hM hadj with h | h | h | h | h
      · exact h
      · exfalso; rw [h.1, h.2] at hle1; norm_num at hle1
      · exfalso; rw [h.1, h.2] at hle1; norm_num at hle1
      · exfalso; rw [h.1, h.2] at hle1; norm_num at hle1
      · exfalso; rw [h.1, h.2] at hle1; norm_num at hle1
    by_cases hbranch : ∃ c : ι, (cartanNhd M c).card = 3
    · obtain ⟨c, hc⟩ := hbranch
      right; right
      refine ⟨hsingle_all, c, hc, fun x hx => ?_⟩
      have hle3 := card_cartanNhd_le_three hM x
      suffices hne3 : (cartanNhd M x).card ≠ 3 by omega
      intro hx3
      -- Two distinct branch points `c ≠ x`: kill with `hkill_chain`!
      obtain ⟨m, p, hp_inj, hp0, hpm, hstep⟩ :=
        exists_simplePath_of_reflTransGen (reflTransGen_cartanAdj_of_isIndecomposable hI c x)
      rcases m with _ | m
      · exact hx (hpm.symm.trans hp0)
      · let L := (cartanNhd M (p 0)).erase (p 1)
        let R := (cartanNhd M (p (Fin.last (m + 1)))).erase (p (Fin.last m).castSucc)
        have h1_mem : p 1 ∈ cartanNhd M (p 0) := mem_cartanNhd_iff.mpr (hstep 0)
        have hprev_mem : p (Fin.last m).castSucc ∈ cartanNhd M (p (Fin.last (m + 1))) := by
          rw [mem_cartanNhd_iff]
          have hs := hstep (Fin.last m)
          have h1 : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext (by simp)
          rw [h1] at hs; exact (cartanAdj_symm hM).mp hs
        have hL_card : L.card = 2 := by rw [Finset.card_erase_of_mem h1_mem, hp0, hc]
        have hR_card : R.card = 2 := by rw [Finset.card_erase_of_mem hprev_mem, hpm, hx3]
        have hL_wt : 2 ≤ ∑ a ∈ L, M (p 0) a * M a (p 0) := by
          calc (2 : ℤ) = ∑ _a ∈ L, (1 : ℤ) := by simp [hL_card]
            _ ≤ ∑ a ∈ L, M (p 0) a * M a (p 0) :=
                Finset.sum_le_sum fun a ha =>
                  cartanAdj_weight_pos hM (mem_cartanNhd_iff.mp (Finset.mem_erase.mp ha).2)
        have hR_wt : 2 ≤ ∑ b ∈ R, M (p (Fin.last (m + 1))) b * M b (p (Fin.last (m + 1))) := by
          calc (2 : ℤ) = ∑ _b ∈ R, (1 : ℤ) := by simp [hR_card]
            _ ≤ ∑ b ∈ R, M (p (Fin.last (m + 1))) b * M b (p (Fin.last (m + 1))) :=
                Finset.sum_le_sum fun b hb =>
                  cartanAdj_weight_pos hM (mem_cartanNhd_iff.mp (Finset.mem_erase.mp hb).2)
        exact hkill_chain p ⟨hp_inj, hstep⟩ (fun t => hsingle_adj _ _ (hstep t)) L R
          (fun a ha => ⟨mem_cartanNhd_iff.mp (Finset.mem_erase.mp ha).2, (Finset.mem_erase.mp ha).1⟩)
          (fun b hb => ⟨mem_cartanNhd_iff.mp (Finset.mem_erase.mp hb).2, (Finset.mem_erase.mp hb).1⟩)
          hL_wt hR_wt
    · push Not at hbranch
      left
      exact ⟨fun x => by have := card_cartanNhd_le_three hM x; have := hbranch x; omega,
        hsingle_all⟩

/-- Every nonempty connected finite-type Cartan matrix has a vertex of degree `≤ 1`. -/
lemma exists_deg_le_one [Nonempty ι] (hM : M.IsFiniteCartan) (hI : M.IsIndecomposable) :
    ∃ v₀ : ι, (cartanNhd M v₀).card ≤ 1 := by
  by_cases hsub : Subsingleton ι
  · obtain ⟨v₀⟩ := ‹Nonempty ι›
    refine ⟨v₀, ?_⟩
    have hemp : cartanNhd M v₀ = ∅ := by
      ext u; simp [mem_cartanNhd_iff, cartanAdj, Subsingleton.elim v₀ u]
    simp [hemp]
  · have : Nontrivial ι := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨i, j, hij, hMij, huniq⟩ := hM.exists_ne_and_apply_ne_zero_and hI
    refine ⟨i, ?_⟩
    have hsub : cartanNhd M i ⊆ {j} := fun k hk => by
      rw [Finset.mem_singleton]
      have hadj := mem_cartanNhd_iff.mp hk
      exact huniq k hadj.1.symm hadj.2
    exact (Finset.card_le_card hsub).trans (by simp)

/-- Helper: decompose a branch `C_u := {x | ReachAvoiding M c u x}` at a vertex `c` into a path
starting at `u`, when every vertex outside `c` has degree `≤ 2`. -/
private lemma exists_branch_path (hM : M.IsFiniteCartan)
    {c u : ι} (hu : cartanAdj M c u)
    (hdeg : ∀ x : ι, x ≠ c → (cartanNhd M x).card ≤ 2) :
    ∃ (len : ℕ) (hlen : 1 ≤ len) (f : Fin len ≃ {x : ι // ReachAvoiding M c u x}),
      (f ⟨0, hlen⟩).1 = u ∧
      ∀ i j : Fin len, cartanAdj M (f i).1 (f j).1 ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  classical
  let B := {x : ι // ReachAvoiding M c u x}
  let MB : Matrix B B ℤ := M.submatrix Subtype.val Subtype.val
  have hMB : MB.IsFiniteCartan := hM.submatrix Subtype.val_injective
  have hu_mem : ReachAvoiding M c u u := ReflTransGen.refl
  have hB_ne : ∀ x : B, x.1 ≠ c := fun ⟨x, hx⟩ => by
    induction hx with
    | refl => exact hu.1.symm
    | tail _ hbc _ => exact hbc.2.1
  have hIB : MB.IsIndecomposable := by
    rw [isIndecomposable_iff_reflTransGen]
    have hto : ∀ x : B, ReflTransGen (fun a b : B => MB a b ≠ 0) ⟨u, hu_mem⟩ x := by
      rintro ⟨x, hx⟩
      induction hx with
      | refl => exact ReflTransGen.refl
      | @tail y z hyz hstep ih =>
        exact ih.tail hstep.2.2.2
    have hsym : ∀ a b : B, MB a b ≠ 0 → MB b a ≠ 0 := fun a b h =>
      (not_iff_not.mpr (hMB.zero_comm a b)).mp h
    intro a b
    exact (reflTransGen_symm hsym (hto a)).trans (hto b)
  have hnhd_sub : ∀ x : B, (cartanNhd MB x).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
      (cartanNhd M x.1).erase c := by
    intro x z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
    rw [Finset.mem_erase, mem_cartanNhd_iff]
    have hadj := mem_cartanNhd_iff.mp hy
    exact ⟨hB_ne y, fun h => hadj.1 (Subtype.ext h), hadj.2⟩
  have hdegB : ∀ x : B, (cartanNhd MB x).card ≤ 2 := fun x => by
    calc (cartanNhd MB x).card
        = ((cartanNhd MB x).map ⟨Subtype.val, Subtype.val_injective⟩).card :=
          (Finset.card_map _).symm
      _ ≤ ((cartanNhd M x.1).erase c).card := Finset.card_le_card (hnhd_sub x)
      _ ≤ (cartanNhd M x.1).card := Finset.card_erase_le
      _ ≤ 2 := hdeg x.1 (hB_ne x)
  have hu_degB : (cartanNhd MB ⟨u, hu_mem⟩).card ≤ 1 := by
    have hc_mem : c ∈ cartanNhd M u := mem_cartanNhd_iff.mpr ((cartanAdj_symm hM).mp hu)
    have h1 : (cartanNhd MB ⟨u, hu_mem⟩).card ≤ ((cartanNhd M u).erase c).card := by
      calc (cartanNhd MB ⟨u, hu_mem⟩).card
          = ((cartanNhd MB ⟨u, hu_mem⟩).map ⟨Subtype.val, Subtype.val_injective⟩).card :=
            (Finset.card_map _).symm
        _ ≤ ((cartanNhd M u).erase c).card := Finset.card_le_card (hnhd_sub ⟨u, hu_mem⟩)
    rw [Finset.card_erase_of_mem hc_mem] at h1
    have := hdeg u hu.1.symm; omega
  have hpos : 1 ≤ Fintype.card B := Fintype.card_pos_iff.mpr ⟨⟨u, hu_mem⟩⟩
  obtain ⟨f, hf0, hfadj⟩ := exists_path_equiv_of_deg_le_two (Fintype.card B) rfl hMB hIB hdegB
    ⟨u, hu_mem⟩ hu_degB
  refine ⟨Fintype.card B, hpos, f, ?_, fun i j => ?_⟩
  · exact congrArg Subtype.val (hf0 hpos)
  · have hiff : cartanAdj M (f i).1 (f j).1 ↔ cartanAdj MB (f i) (f j) := by
      simp only [cartanAdj, MB, Matrix.submatrix_apply, ne_eq, Subtype.val_injective.eq_iff]
    exact hiff.trans (hfadj i j)

/-- Pure arithmetic helper for the adjacency relation of `CartanMatrix.E (r + 4)` in terms of
branch tags `(arm, index)`. -/
private lemma idxE_adj_iff (a b : ℕ) :
    (let f : ℕ → ℕ × ℕ := fun k =>
      if k = 0 then (2, 1) else if k = 1 then (1, 0)
      else if k = 2 then (2, 0) else if k = 3 then (0, 0) else (3, k - 4)
     let u := f a; let v := f b
     (u.1 = 0 ∧ v.1 ≠ 0 ∧ v.2 = 0) ∨ (v.1 = 0 ∧ u.1 ≠ 0 ∧ u.2 = 0) ∨
     (u.1 = v.1 ∧ u.1 ≠ 0 ∧ (u.2 + 1 = v.2 ∨ v.2 + 1 = u.2))) ↔
    ((a = 0 ∧ b = 2) ∨ (b = 0 ∧ a = 2) ∨
     (a = 1 ∧ b = 3) ∨ (b = 1 ∧ a = 3) ∨
     (2 ≤ a ∧ a + 1 = b) ∨ (2 ≤ b ∧ b + 1 = a)) := by
  dsimp only
  split_ifs <;> simp_all <;> omega

set_option maxHeartbeats 400000 in
/-- Case III of the Dynkin classification: a simply-laced connected finite-type Cartan matrix with
a unique branch point `c` of degree `3` is isomorphic to `D_n` (`n ≥ 4`), `E_6`, `E_7`, or `E_8`. -/
private lemma exists_canonical_type_branch (hM : M.IsFiniteCartan) (hI : M.IsIndecomposable)
    (hsingle : ∀ i j : ι, i ≠ j → M i j * M j i ≤ 1)
    {c : ι} (hc3 : (cartanNhd M c).card = 3)
    (hdeg_other : ∀ x : ι, x ≠ c → (cartanNhd M x).card ≤ 2) :
    ∃ (t : SimpleDynkinType), t.IsCanonical ∧
      ∃ e : Fin t.rank ≃ ι, M.submatrix e e = t.cartanMatrix := by
  classical
  have hsingle_adj : ∀ i j : ι, cartanAdj M i j → M i j = -1 ∧ M j i = -1 := fun i j hadj => by
    have hle1 := hsingle i j hadj.1
    rcases cartanAdj_entry_cases hM hadj with h | h | h | h | h
    · exact h
    · exfalso; rw [h.1, h.2] at hle1; norm_num at hle1
    · exfalso; rw [h.1, h.2] at hle1; norm_num at hle1
    · exfalso; rw [h.1, h.2] at hle1; norm_num at hle1
    · exfalso; rw [h.1, h.2] at hle1; norm_num at hle1
  obtain ⟨u₁, u₂, u₃, hu₁₂, hu₁₃, hu₂₃, hnhd_eq⟩ := Finset.card_eq_three.mp hc3
  have hadj₁ : cartanAdj M c u₁ := mem_cartanNhd_iff.mp (hnhd_eq ▸ by simp)
  have hadj₂ : cartanAdj M c u₂ := mem_cartanNhd_iff.mp (hnhd_eq ▸ by simp)
  have hadj₃ : cartanAdj M c u₃ := mem_cartanNhd_iff.mp (hnhd_eq ▸ by simp)
  obtain ⟨l₁, hl₁, f₁, hf₁0, hf₁_adj⟩ := exists_branch_path hM hadj₁ hdeg_other
  obtain ⟨l₂, hl₂, f₂, hf₂0, hf₂_adj⟩ := exists_branch_path hM hadj₂ hdeg_other
  obtain ⟨l₃, hl₃, f₃, hf₃0, hf₃_adj⟩ := exists_branch_path hM hadj₃ hdeg_other
  have hsort : ∃ (a b d : ι) (p q r : ℕ) (hp : 1 ≤ p) (hq : p ≤ q) (hr : q ≤ r)
      (ga : Fin p ≃ {x : ι // ReachAvoiding M c a x})
      (gb : Fin q ≃ {x : ι // ReachAvoiding M c b x})
      (gd : Fin r ≃ {x : ι // ReachAvoiding M c d x}),
      a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ cartanNhd M c = {a, b, d} ∧
      (ga ⟨0, by omega⟩).1 = a ∧ (gb ⟨0, by omega⟩).1 = b ∧ (gd ⟨0, by omega⟩).1 = d ∧
      (∀ i j, cartanAdj M (ga i).1 (ga j).1 ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
      (∀ i j, cartanAdj M (gb i).1 (gb j).1 ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
      (∀ i j, cartanAdj M (gd i).1 (gd j).1 ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
    rcases le_total l₁ l₂ with h12 | h21
    · rcases le_total l₂ l₃ with h23 | h32
      · exact ⟨u₁, u₂, u₃, l₁, l₂, l₃, hl₁, h12, h23, f₁, f₂, f₃, hu₁₂, hu₁₃, hu₂₃, hnhd_eq,
          hf₁0, hf₂0, hf₃0, hf₁_adj, hf₂_adj, hf₃_adj⟩
      · rcases le_total l₁ l₃ with h13 | h31
        · exact ⟨u₁, u₃, u₂, l₁, l₃, l₂, hl₁, h13, h32, f₁, f₃, f₂, hu₁₃, hu₁₂, hu₂₃.symm,
            by rw [hnhd_eq]; ext x; simp; tauto, hf₁0, hf₃0, hf₂0, hf₁_adj, hf₃_adj, hf₂_adj⟩
        · exact ⟨u₃, u₁, u₂, l₃, l₁, l₂, hl₃, h31, h12, f₃, f₁, f₂, hu₁₃.symm, hu₂₃.symm, hu₁₂,
            by rw [hnhd_eq]; ext x; simp; tauto, hf₃0, hf₁0, hf₂0, hf₃_adj, hf₁_adj, hf₂_adj⟩
    · rcases le_total l₁ l₃ with h13 | h31
      · exact ⟨u₂, u₁, u₃, l₂, l₁, l₃, hl₂, h21, h13, f₂, f₁, f₃, hu₁₂.symm, hu₂₃, hu₁₃,
          by rw [hnhd_eq]; ext x; simp; tauto, hf₂0, hf₁0, hf₃0, hf₂_adj, hf₁_adj, hf₃_adj⟩
      · rcases le_total l₂ l₃ with h23 | h32
        · exact ⟨u₂, u₃, u₁, l₂, l₃, l₁, hl₂, h23, h31, f₂, f₃, f₁, hu₂₃, hu₁₂.symm, hu₁₃.symm,
            by rw [hnhd_eq]; ext x; simp; tauto, hf₂0, hf₃0, hf₁0, hf₂_adj, hf₃_adj, hf₁_adj⟩
        · exact ⟨u₃, u₂, u₁, l₃, l₂, l₁, hl₃, h32, h21, f₃, f₂, f₁, hu₂₃.symm, hu₁₃.symm, hu₁₂.symm,
            by rw [hnhd_eq]; ext x; simp; tauto, hf₃0, hf₂0, hf₁0, hf₃_adj, hf₂_adj, hf₁_adj⟩
  obtain ⟨a, b, d, p, q, r, hp1, hpq, hqr, ga, gb, gd, hab, had, hbd, hnhd_abd,
    hga0, hgb0, hgd0, hga_adj, hgb_adj, hgd_adj⟩ := hsort
  have hadja : cartanAdj M c a := mem_cartanNhd_iff.mp (hnhd_abd ▸ by simp)
  have hadjb : cartanAdj M c b := mem_cartanNhd_iff.mp (hnhd_abd ▸ by simp)
  have hadjd : cartanAdj M c d := mem_cartanNhd_iff.mp (hnhd_abd ▸ by simp)
  have hdisj_ab : ∀ i j, (ga i).1 ≠ (gb j).1 := fun i j h =>
    not_reachAvoiding_both hM hadja hadjb hab (ga i).2 (h ▸ (gb j).2)
  have hdisj_ad : ∀ i j, (ga i).1 ≠ (gd j).1 := fun i j h =>
    not_reachAvoiding_both hM hadja hadjd had (ga i).2 (h ▸ (gd j).2)
  have hdisj_bd : ∀ i j, (gb i).1 ≠ (gd j).1 := fun i j h =>
    not_reachAvoiding_both hM hadjb hadjd hbd (gb i).2 (h ▸ (gd j).2)
  have hne_c_a : ∀ i, (ga i).1 ≠ c := fun i => by
    rcases ga i with ⟨x, hx⟩
    induction hx with | refl => exact hadja.1.symm | tail _ h _ => exact h.2.1
  have hne_c_b : ∀ i, (gb i).1 ≠ c := fun i => by
    rcases gb i with ⟨x, hx⟩
    induction hx with | refl => exact hadjb.1.symm | tail _ h _ => exact h.2.1
  have hne_c_d : ∀ i, (gd i).1 ≠ c := fun i => by
    rcases gd i with ⟨x, hx⟩
    induction hx with | refl => exact hadjd.1.symm | tail _ h _ => exact h.2.1
  have hno_edge_ab : ∀ i j, ¬ cartanAdj M (ga i).1 (gb j).1 := fun i j h =>
    not_reachAvoiding_both hM hadja hadjb hab
      ((ga i).2.tail ⟨hne_c_a i, hne_c_b j, h⟩) (gb j).2
  have hno_edge_ad : ∀ i j, ¬ cartanAdj M (ga i).1 (gd j).1 := fun i j h =>
    not_reachAvoiding_both hM hadja hadjd had
      ((ga i).2.tail ⟨hne_c_a i, hne_c_d j, h⟩) (gd j).2
  have hno_edge_bd : ∀ i j, ¬ cartanAdj M (gb i).1 (gd j).1 := fun i j h =>
    not_reachAvoiding_both hM hadjb hadjd hbd
      ((gb i).2.tail ⟨hne_c_b i, hne_c_d j, h⟩) (gd j).2
  have hc_adj_a : ∀ i : Fin p, cartanAdj M c (ga i).1 ↔ i.val = 0 := fun i => by
    rw [← mem_cartanNhd_iff, hnhd_abd]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h | h)
      · exact congrArg Fin.val (ga.injective (Subtype.ext (h.trans hga0.symm)))
      · exact absurd (h.trans hgb0.symm) (hdisj_ab i ⟨0, by omega⟩)
      · exact absurd (h.trans hgd0.symm) (hdisj_ad i ⟨0, by omega⟩)
    · intro h; left; have : i = ⟨0, by omega⟩ := Fin.ext h; rw [this, hga0]
  have hc_adj_b : ∀ i : Fin q, cartanAdj M c (gb i).1 ↔ i.val = 0 := fun i => by
    rw [← mem_cartanNhd_iff, hnhd_abd]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h | h)
      · exact absurd (h.trans hga0.symm).symm (hdisj_ab ⟨0, by omega⟩ i)
      · exact congrArg Fin.val (gb.injective (Subtype.ext (h.trans hgb0.symm)))
      · exact absurd (h.trans hgd0.symm) (hdisj_bd i ⟨0, by omega⟩)
    · intro h; right; left; have : i = ⟨0, by omega⟩ := Fin.ext h; rw [this, hgb0]
  have hc_adj_d : ∀ i : Fin r, cartanAdj M c (gd i).1 ↔ i.val = 0 := fun i => by
    rw [← mem_cartanNhd_iff, hnhd_abd]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h | h)
      · exact absurd (h.trans hga0.symm).symm (hdisj_ad ⟨0, by omega⟩ i)
      · exact absurd (h.trans hgb0.symm).symm (hdisj_bd ⟨0, by omega⟩ i)
      · exact congrArg Fin.val (gd.injective (Subtype.ext (h.trans hgd0.symm)))
    · intro h; right; right; have : i = ⟨0, by omega⟩ := Fin.ext h; rw [this, hgd0]
  have hcover : ∀ x : ι, x = c ∨ (∃ i, (ga i).1 = x) ∨ (∃ i, (gb i).1 = x) ∨ (∃ i, (gd i).1 = x) := by
    intro x
    by_cases hxc : x = c
    · exact Or.inl hxc
    · obtain ⟨u, hu_nhd, hreach⟩ := exists_nhd_reachAvoiding hI hxc
      rw [hnhd_abd] at hu_nhd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_nhd
      rcases hu_nhd with rfl | rfl | rfl
      · right; left; exact ⟨ga.symm ⟨x, hreach⟩, congrArg Subtype.val (ga.apply_symm_apply _)⟩
      · right; right; left; exact ⟨gb.symm ⟨x, hreach⟩, congrArg Subtype.val (gb.apply_symm_apply _)⟩
      · right; right; right; exact ⟨gd.symm ⟨x, hreach⟩, congrArg Subtype.val (gd.apply_symm_apply _)⟩
  have hM_eq : ∀ x y : ι, M x y = if x = y then 2 else if cartanAdj M x y then -1 else 0 := by
    intro x y
    by_cases hxy : x = y
    · subst hxy; simp [hM.diag]
    · simp only [hxy, ↓reduceIte]
      by_cases hadj : cartanAdj M x y
      · rw [ite_eq_left_iff.mpr (fun h => absurd hadj h)]
        exact (hsingle_adj x y hadj).1
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hadj)]
        by_contra hne0; exact hadj ⟨hxy, hne0⟩
  have hM_le_neg1 : ∀ x y : ι, cartanAdj M x y → M x y ≤ -1 := fun x y h =>
    cartanAdj_entry_le_neg_one hM h
  let treeMap : Unit ⊕ Fin p ⊕ Fin q ⊕ Fin r → ι
    | Sum.inl () => c
    | Sum.inr (Sum.inl i) => (ga i).1
    | Sum.inr (Sum.inr (Sum.inl i)) => (gb i).1
    | Sum.inr (Sum.inr (Sum.inr i)) => (gd i).1
  have htreeMap_inj : Injective treeMap := by
    rintro (⟨⟩ | i | i | i) (⟨⟩ | j | j | j) h
    all_goals first
      | rfl
      | exact absurd h.symm (hne_c_a _)
      | exact absurd h.symm (hne_c_b _)
      | exact absurd h.symm (hne_c_d _)
      | exact absurd h (hne_c_a _)
      | exact absurd h (hne_c_b _)
      | exact absurd h (hne_c_d _)
      | exact absurd h (hdisj_ab _ _)
      | exact absurd h.symm (hdisj_ab _ _)
      | exact absurd h (hdisj_ad _ _)
      | exact absurd h.symm (hdisj_ad _ _)
      | exact absurd h (hdisj_bd _ _)
      | exact absurd h.symm (hdisj_bd _ _)
      | exact congrArg (Sum.inr ∘ Sum.inl) (ga.injective (Subtype.ext h))
      | exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl) (gb.injective (Subtype.ext h))
      | exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr) (gd.injective (Subtype.ext h))
  -- Rule out `p ≥ 2` (`Ẽ_6`):
  have hp_eq_one : p = 1 := by
    by_contra hp2
    have h2p : 2 ≤ p := by omega
    let idx : Fin 7 → Unit ⊕ Fin p ⊕ Fin q ⊕ Fin r := fun t =>
      match t.val with
      | 0 => Sum.inl ()
      | 1 => Sum.inr (Sum.inl ⟨0, by omega⟩)
      | 2 => Sum.inr (Sum.inl ⟨1, by omega⟩)
      | 3 => Sum.inr (Sum.inr (Sum.inl ⟨0, by omega⟩))
      | 4 => Sum.inr (Sum.inr (Sum.inl ⟨1, by omega⟩))
      | 5 => Sum.inr (Sum.inr (Sum.inr ⟨0, by omega⟩))
      | _ => Sum.inr (Sum.inr (Sum.inr ⟨1, by omega⟩))
    let inv : Unit ⊕ Fin p ⊕ Fin q ⊕ Fin r → ℕ
      | Sum.inl () => 0
      | Sum.inr (Sum.inl j) => 1 + j.val
      | Sum.inr (Sum.inr (Sum.inl j)) => 3 + j.val
      | Sum.inr (Sum.inr (Sum.inr j)) => 5 + j.val
    have hinv : ∀ t : Fin 7, inv (idx t) = t.val := fun t => by fin_cases t <;> rfl
    let f : Fin 7 → ι := treeMap ∘ idx
    have hf : Injective f := htreeMap_inj.comp fun i j hij =>
      Fin.ext ((hinv i).symm.trans ((congrArg inv hij).trans (hinv j)))
    let w : Fin 7 → ℤ := ![3, 2, 1, 2, 1, 2, 1]
    apply hM.no_simplyLaced_subdiagram (by omega : 0 < 7) f hf w (fun t => by fin_cases t <;> decide)
    intro t
    have ha0 : M c (ga ⟨0, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hc_adj_a _).mpr rfl)
    have ha0' : M (ga ⟨0, by omega⟩).1 c ≤ -1 := hM_le_neg1 _ _ ((cartanAdj_symm hM).mp ((hc_adj_a _).mpr rfl))
    have ha01 : M (ga ⟨0, by omega⟩).1 (ga ⟨1, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hga_adj _ _).mpr (Or.inl rfl))
    have ha10 : M (ga ⟨1, by omega⟩).1 (ga ⟨0, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hga_adj _ _).mpr (Or.inr rfl))
    have hb0 : M c (gb ⟨0, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hc_adj_b _).mpr rfl)
    have hb0' : M (gb ⟨0, by omega⟩).1 c ≤ -1 := hM_le_neg1 _ _ ((cartanAdj_symm hM).mp ((hc_adj_b _).mpr rfl))
    have hb01 : M (gb ⟨0, by omega⟩).1 (gb ⟨1, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hgb_adj _ _).mpr (Or.inl rfl))
    have hb10 : M (gb ⟨1, by omega⟩).1 (gb ⟨0, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hgb_adj _ _).mpr (Or.inr rfl))
    have hd0 : M c (gd ⟨0, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hc_adj_d _).mpr rfl)
    have hd0' : M (gd ⟨0, by omega⟩).1 c ≤ -1 := hM_le_neg1 _ _ ((cartanAdj_symm hM).mp ((hc_adj_d _).mpr rfl))
    have hd01 : M (gd ⟨0, by omega⟩).1 (gd ⟨1, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hgd_adj _ _).mpr (Or.inl rfl))
    have hd10 : M (gd ⟨1, by omega⟩).1 (gd ⟨0, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hgd_adj _ _).mpr (Or.inr rfl))
    have hsub_sum : ∀ (S : Finset (Fin 7)),
        (∀ s ∈ S, M (f t) (f s) ≤ -1) →
        ∑ s ∈ S, w s ≤ ∑ s ∈ Finset.univ.filter (fun s => M (f t) (f s) ≤ -1), w s :=
      fun S hS => Finset.sum_le_sum_of_subset_of_nonneg
        (fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS s hs⟩)
        (fun s _ _ => by fin_cases s <;> decide)
    fin_cases t
    · exact le_trans (by simp [w] : (2 * w 0 : ℤ) ≤ ∑ s ∈ ({1, 3, 5} : Finset (Fin 7)), w s)
        (hsub_sum {1, 3, 5} fun s hs => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl | rfl <;> assumption)
    · exact le_trans (by simp [w] : (2 * w 1 : ℤ) ≤ ∑ s ∈ ({0, 2} : Finset (Fin 7)), w s)
        (hsub_sum {0, 2} fun s hs => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl <;> assumption)
    · exact le_trans (by simp [w] : (2 * w 2 : ℤ) ≤ ∑ s ∈ ({1} : Finset (Fin 7)), w s)
        (hsub_sum {1} fun s hs => by rw [Finset.mem_singleton.mp hs]; exact ha10)
    · exact le_trans (by simp [w] : (2 * w 3 : ℤ) ≤ ∑ s ∈ ({0, 4} : Finset (Fin 7)), w s)
        (hsub_sum {0, 4} fun s hs => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl <;> assumption)
    · exact le_trans (by simp [w] : (2 * w 4 : ℤ) ≤ ∑ s ∈ ({3} : Finset (Fin 7)), w s)
        (hsub_sum {3} fun s hs => by rw [Finset.mem_singleton.mp hs]; exact hb10)
    · exact le_trans (by simp [w] : (2 * w 5 : ℤ) ≤ ∑ s ∈ ({0, 6} : Finset (Fin 7)), w s)
        (hsub_sum {0, 6} fun s hs => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl <;> assumption)
    · exact le_trans (by simp [w] : (2 * w 6 : ℤ) ≤ ∑ s ∈ ({5} : Finset (Fin 7)), w s)
        (hsub_sum {5} fun s hs => by rw [Finset.mem_singleton.mp hs]; exact hd10)
  -- Now `p = 1`! Split on `q = 1` (`D (r + 3)`) vs `q ≥ 2` (`E_6`, `E_7`, `E_8`)!
  by_cases hq1 : q = 1
  · let toF : Fin (r + 3) → ι := fun i =>
      if h1 : i.val < r then (gd ⟨r - 1 - i.val, by omega⟩).1
      else if i.val = r then c
      else if i.val = r + 1 then a
      else b
    have htoF_inj : Injective toF := by
      intro i j hij
      dsimp only [toF] at hij
      split_ifs at hij with h1 h2 h3 h4 h5 h6 h7 h8 h9
      · have := congrArg Fin.val (gd.injective (Subtype.ext hij)); dsimp at this
        exact Fin.ext (by omega)
      · exact absurd hij (hne_c_d _)
      · exact absurd (hij.trans hga0.symm).symm (hdisj_ad ⟨0, by omega⟩ _)
      · exact absurd (hij.trans hgb0.symm).symm (hdisj_bd ⟨0, by omega⟩ _)
      · exact absurd hij.symm (hne_c_d _)
      · exact Fin.ext (by omega)
      · exact absurd hij hadja.1
      · exact absurd hij hadjb.1
      · exact absurd (hij.symm.trans hga0.symm).symm (hdisj_ad ⟨0, by omega⟩ _)
      · exact absurd hij.symm hadja.1
      · exact Fin.ext (by omega)
      · exact absurd hij hab
      · exact absurd (hij.symm.trans hgb0.symm).symm (hdisj_bd ⟨0, by omega⟩ _)
      · exact absurd hij.symm hadjb.1
      · exact absurd hij hab.symm
      · exact Fin.ext (by omega)
    have htoF_surj : Function.Surjective toF := by
      intro x
      rcases hcover x with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact ⟨⟨r, by omega⟩, by simp [toF]⟩
      · have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
        rw [hi0, hga0]
        exact ⟨⟨r + 1, by omega⟩, by simp [toF]⟩
      · have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
        rw [hi0, hgb0]
        exact ⟨⟨r + 2, by omega⟩, by simp [toF]⟩
      · refine ⟨⟨r - 1 - i.val, by omega⟩, ?_⟩
        have hlt : r - 1 - i.val < r := by omega
        simp only [toF, hlt, ↓reduceDIte]
        congr 2; ext; dsimp; omega
    let eD : Fin (r + 3) ≃ ι := Equiv.ofBijective toF ⟨htoF_inj, htoF_surj⟩
    refine ⟨SimpleDynkinType.D (r + 3), show 4 ≤ r + 3 by omega, eD, ?_⟩
    change M.submatrix eD eD = CartanMatrix.D (r + 3)
    ext i j
    change M (toF i) (toF j) = CartanMatrix.D (r + 3) i j
    simp only [CartanMatrix.D, Matrix.of_apply]
    rw [hM_eq]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : toF i ≠ toF j := fun h => hij (htoF_inj h)
      simp only [hij, hne, ↓reduceIte]
      have hadj_iff : cartanAdj M (toF i) (toF j) ↔
          (i.val + 1 = j.val ∧ j.val + 2 < r + 3) ∨
          (j.val + 1 = i.val ∧ i.val + 2 < r + 3) ∨
          (i.val + 3 = r + 3 ∧ (j.val + 2 = r + 3 ∨ j.val + 1 = r + 3)) ∨
          (j.val + 3 = r + 3 ∧ (i.val + 2 = r + 3 ∨ i.val + 1 = r + 3)) := by
        dsimp only [toF]
        split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9
        · rw [hgd_adj]; dsimp; omega
        · rw [cartanAdj_symm hM, hc_adj_d]; dsimp; omega
        · rw [← hga0]; exact ⟨fun h => absurd h (fun h' => hno_edge_ad _ _ ((cartanAdj_symm hM).mp h')),
            fun h => by omega⟩
        · rw [← hgb0]; exact ⟨fun h => absurd h (fun h' => hno_edge_bd _ _ ((cartanAdj_symm hM).mp h')),
            fun h => by omega⟩
        · rw [hc_adj_d]; dsimp; omega
        · exact ⟨fun h => absurd h cartanAdj_irrefl, fun h => by omega⟩
        · exact ⟨fun _ => by omega, fun _ => hadja⟩
        · exact ⟨fun _ => by omega, fun _ => hadjb⟩
        · rw [← hga0]; exact ⟨fun h => absurd h (hno_edge_ad _ _), fun h => by omega⟩
        · exact ⟨fun _ => by omega, fun _ => (cartanAdj_symm hM).mp hadja⟩
        · exact ⟨fun h => absurd h cartanAdj_irrefl, fun h => by omega⟩
        · rw [← hga0, ← hgb0]; exact ⟨fun h => absurd h (hno_edge_ab _ _), fun h => by omega⟩
        · rw [← hgb0]; exact ⟨fun h => absurd h (hno_edge_bd _ _), fun h => by omega⟩
        · exact ⟨fun _ => by omega, fun _ => (cartanAdj_symm hM).mp hadjb⟩
        · rw [← hgb0, ← hga0]; exact ⟨fun h => absurd h (fun h' => hno_edge_ab _ _ ((cartanAdj_symm hM).mp h')),
            fun h => by omega⟩
        · exact ⟨fun h => absurd h cartanAdj_irrefl, fun h => by omega⟩
      have hle2 : ¬ r + 3 ≤ 2 := by omega
      simp only [hle2, ↓reduceIte]
      by_cases hcond : cartanAdj M (toF i) (toF j)
      · rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]
        have hcond' := hadj_iff.mp hcond
        split_ifs <;> omega
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)]
        have hnot := mt hadj_iff.mpr hcond
        split_ifs
        all_goals first | rfl | (exfalso; apply hnot; omega)
  · -- `p = 1`, `2 ≤ q ≤ r`!
    -- Rule out `q ≥ 3` (`Ẽ_7`):
    have hq_eq_two : q = 2 := by
      by_contra hq3
      have h3q : 3 ≤ q := by omega
      let idx : Fin 8 → Unit ⊕ Fin p ⊕ Fin q ⊕ Fin r := fun t =>
        match t.val with
        | 0 => Sum.inl ()
        | 1 => Sum.inr (Sum.inl ⟨0, by omega⟩)
        | 2 => Sum.inr (Sum.inr (Sum.inl ⟨0, by omega⟩))
        | 3 => Sum.inr (Sum.inr (Sum.inl ⟨1, by omega⟩))
        | 4 => Sum.inr (Sum.inr (Sum.inl ⟨2, by omega⟩))
        | 5 => Sum.inr (Sum.inr (Sum.inr ⟨0, by omega⟩))
        | 6 => Sum.inr (Sum.inr (Sum.inr ⟨1, by omega⟩))
        | _ => Sum.inr (Sum.inr (Sum.inr ⟨2, by omega⟩))
      let inv : Unit ⊕ Fin p ⊕ Fin q ⊕ Fin r → ℕ
        | Sum.inl () => 0
        | Sum.inr (Sum.inl _) => 1
        | Sum.inr (Sum.inr (Sum.inl j)) => 2 + j.val
        | Sum.inr (Sum.inr (Sum.inr j)) => 5 + j.val
      have hinv : ∀ t : Fin 8, inv (idx t) = t.val := fun t => by fin_cases t <;> rfl
      let f : Fin 8 → ι := treeMap ∘ idx
      have hf : Injective f := htreeMap_inj.comp fun i j hij =>
        Fin.ext ((hinv i).symm.trans ((congrArg inv hij).trans (hinv j)))
      let w : Fin 8 → ℤ := ![4, 2, 3, 2, 1, 3, 2, 1]
      apply hM.no_simplyLaced_subdiagram (by omega : 0 < 8) f hf w (fun t => by fin_cases t <;> decide)
      intro t
      have ha0 : M c (ga ⟨0, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hc_adj_a _).mpr rfl)
      have ha0' : M (ga ⟨0, by omega⟩).1 c ≤ -1 := hM_le_neg1 _ _ ((cartanAdj_symm hM).mp ((hc_adj_a _).mpr rfl))
      have hb0 : M c (gb ⟨0, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hc_adj_b _).mpr rfl)
      have hb0' : M (gb ⟨0, by omega⟩).1 c ≤ -1 := hM_le_neg1 _ _ ((cartanAdj_symm hM).mp ((hc_adj_b _).mpr rfl))
      have hb01 : M (gb ⟨0, by omega⟩).1 (gb ⟨1, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hgb_adj _ _).mpr (Or.inl rfl))
      have hb10 : M (gb ⟨1, by omega⟩).1 (gb ⟨0, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hgb_adj _ _).mpr (Or.inr rfl))
      have hb12 : M (gb ⟨1, by omega⟩).1 (gb ⟨2, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hgb_adj _ _).mpr (Or.inl rfl))
      have hb21 : M (gb ⟨2, by omega⟩).1 (gb ⟨1, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hgb_adj _ _).mpr (Or.inr rfl))
      have hd0 : M c (gd ⟨0, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hc_adj_d _).mpr rfl)
      have hd0' : M (gd ⟨0, by omega⟩).1 c ≤ -1 := hM_le_neg1 _ _ ((cartanAdj_symm hM).mp ((hc_adj_d _).mpr rfl))
      have hd01 : M (gd ⟨0, by omega⟩).1 (gd ⟨1, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hgd_adj _ _).mpr (Or.inl rfl))
      have hd10 : M (gd ⟨1, by omega⟩).1 (gd ⟨0, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hgd_adj _ _).mpr (Or.inr rfl))
      have hd12 : M (gd ⟨1, by omega⟩).1 (gd ⟨2, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hgd_adj _ _).mpr (Or.inl rfl))
      have hd21 : M (gd ⟨2, by omega⟩).1 (gd ⟨1, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hgd_adj _ _).mpr (Or.inr rfl))
      have hsub_sum : ∀ (S : Finset (Fin 8)),
          (∀ s ∈ S, M (f t) (f s) ≤ -1) →
          ∑ s ∈ S, w s ≤ ∑ s ∈ Finset.univ.filter (fun s => M (f t) (f s) ≤ -1), w s :=
        fun S hS => Finset.sum_le_sum_of_subset_of_nonneg
          (fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS s hs⟩)
          (fun s _ _ => by fin_cases s <;> decide)
      fin_cases t
      · exact le_trans (by simp [w] : (2 * w 0 : ℤ) ≤ ∑ s ∈ ({1, 2, 5} : Finset (Fin 8)), w s)
          (hsub_sum {1, 2, 5} fun s hs => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with rfl | rfl | rfl <;> assumption)
      · exact le_trans (by simp [w] : (2 * w 1 : ℤ) ≤ ∑ s ∈ ({0} : Finset (Fin 8)), w s)
          (hsub_sum {0} fun s hs => by rw [Finset.mem_singleton.mp hs]; exact ha0')
      · exact le_trans (by simp [w] : (2 * w 2 : ℤ) ≤ ∑ s ∈ ({0, 3} : Finset (Fin 8)), w s)
          (hsub_sum {0, 3} fun s hs => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with rfl | rfl <;> assumption)
      · exact le_trans (by simp [w] : (2 * w 3 : ℤ) ≤ ∑ s ∈ ({2, 4} : Finset (Fin 8)), w s)
          (hsub_sum {2, 4} fun s hs => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with rfl | rfl <;> assumption)
      · exact le_trans (by simp [w] : (2 * w 4 : ℤ) ≤ ∑ s ∈ ({3} : Finset (Fin 8)), w s)
          (hsub_sum {3} fun s hs => by rw [Finset.mem_singleton.mp hs]; exact hb21)
      · exact le_trans (by simp [w] : (2 * w 5 : ℤ) ≤ ∑ s ∈ ({0, 6} : Finset (Fin 8)), w s)
          (hsub_sum {0, 6} fun s hs => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with rfl | rfl <;> assumption)
      · exact le_trans (by simp [w] : (2 * w 6 : ℤ) ≤ ∑ s ∈ ({5, 7} : Finset (Fin 8)), w s)
          (hsub_sum {5, 7} fun s hs => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with rfl | rfl <;> assumption)
      · exact le_trans (by simp [w] : (2 * w 7 : ℤ) ≤ ∑ s ∈ ({6} : Finset (Fin 8)), w s)
          (hsub_sum {6} fun s hs => by rw [Finset.mem_singleton.mp hs]; exact hd21)
    -- Rule out `r ≥ 5` (`Ẽ_8`):
    have hr_le_four : r ≤ 4 := by
      by_contra hr5
      have h5r : 5 ≤ r := by omega
      let idx : Fin 9 → Unit ⊕ Fin p ⊕ Fin q ⊕ Fin r := fun t =>
        match t.val with
        | 0 => Sum.inl ()
        | 1 => Sum.inr (Sum.inl ⟨0, by omega⟩)
        | 2 => Sum.inr (Sum.inr (Sum.inl ⟨0, by omega⟩))
        | 3 => Sum.inr (Sum.inr (Sum.inl ⟨1, by omega⟩))
        | 4 => Sum.inr (Sum.inr (Sum.inr ⟨0, by omega⟩))
        | 5 => Sum.inr (Sum.inr (Sum.inr ⟨1, by omega⟩))
        | 6 => Sum.inr (Sum.inr (Sum.inr ⟨2, by omega⟩))
        | 7 => Sum.inr (Sum.inr (Sum.inr ⟨3, by omega⟩))
        | _ => Sum.inr (Sum.inr (Sum.inr ⟨4, by omega⟩))
      let inv : Unit ⊕ Fin p ⊕ Fin q ⊕ Fin r → ℕ
        | Sum.inl () => 0
        | Sum.inr (Sum.inl _) => 1
        | Sum.inr (Sum.inr (Sum.inl j)) => 2 + j.val
        | Sum.inr (Sum.inr (Sum.inr j)) => 4 + j.val
      have hinv : ∀ t : Fin 9, inv (idx t) = t.val := fun t => by fin_cases t <;> rfl
      let f : Fin 9 → ι := treeMap ∘ idx
      have hf : Injective f := htreeMap_inj.comp fun i j hij =>
        Fin.ext ((hinv i).symm.trans ((congrArg inv hij).trans (hinv j)))
      let w : Fin 9 → ℤ := ![6, 3, 4, 2, 5, 4, 3, 2, 1]
      apply hM.no_simplyLaced_subdiagram (by omega : 0 < 9) f hf w (fun t => by fin_cases t <;> decide)
      intro t
      have ha0 : M c (ga ⟨0, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hc_adj_a _).mpr rfl)
      have ha0' : M (ga ⟨0, by omega⟩).1 c ≤ -1 := hM_le_neg1 _ _ ((cartanAdj_symm hM).mp ((hc_adj_a _).mpr rfl))
      have hb0 : M c (gb ⟨0, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hc_adj_b _).mpr rfl)
      have hb0' : M (gb ⟨0, by omega⟩).1 c ≤ -1 := hM_le_neg1 _ _ ((cartanAdj_symm hM).mp ((hc_adj_b _).mpr rfl))
      have hb01 : M (gb ⟨0, by omega⟩).1 (gb ⟨1, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hgb_adj _ _).mpr (Or.inl rfl))
      have hb10 : M (gb ⟨1, by omega⟩).1 (gb ⟨0, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hgb_adj _ _).mpr (Or.inr rfl))
      have hd0 : M c (gd ⟨0, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hc_adj_d _).mpr rfl)
      have hd0' : M (gd ⟨0, by omega⟩).1 c ≤ -1 := hM_le_neg1 _ _ ((cartanAdj_symm hM).mp ((hc_adj_d _).mpr rfl))
      have hd01 : M (gd ⟨0, by omega⟩).1 (gd ⟨1, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hgd_adj _ _).mpr (Or.inl rfl))
      have hd10 : M (gd ⟨1, by omega⟩).1 (gd ⟨0, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hgd_adj _ _).mpr (Or.inr rfl))
      have hd12 : M (gd ⟨1, by omega⟩).1 (gd ⟨2, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hgd_adj _ _).mpr (Or.inl rfl))
      have hd21 : M (gd ⟨2, by omega⟩).1 (gd ⟨1, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hgd_adj _ _).mpr (Or.inr rfl))
      have hd23 : M (gd ⟨2, by omega⟩).1 (gd ⟨3, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hgd_adj _ _).mpr (Or.inl rfl))
      have hd32 : M (gd ⟨3, by omega⟩).1 (gd ⟨2, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hgd_adj _ _).mpr (Or.inr rfl))
      have hd34 : M (gd ⟨3, by omega⟩).1 (gd ⟨4, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hgd_adj _ _).mpr (Or.inl rfl))
      have hd43 : M (gd ⟨4, by omega⟩).1 (gd ⟨3, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hgd_adj _ _).mpr (Or.inr rfl))
      have hsub_sum : ∀ (S : Finset (Fin 9)),
          (∀ s ∈ S, M (f t) (f s) ≤ -1) →
          ∑ s ∈ S, w s ≤ ∑ s ∈ Finset.univ.filter (fun s => M (f t) (f s) ≤ -1), w s :=
        fun S hS => Finset.sum_le_sum_of_subset_of_nonneg
          (fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS s hs⟩)
          (fun s _ _ => by fin_cases s <;> decide)
      fin_cases t
      · exact le_trans (by simp [w] : (2 * w 0 : ℤ) ≤ ∑ s ∈ ({1, 2, 4} : Finset (Fin 9)), w s)
          (hsub_sum {1, 2, 4} fun s hs => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with rfl | rfl | rfl <;> assumption)
      · exact le_trans (by simp [w] : (2 * w 1 : ℤ) ≤ ∑ s ∈ ({0} : Finset (Fin 9)), w s)
          (hsub_sum {0} fun s hs => by rw [Finset.mem_singleton.mp hs]; exact ha0')
      · exact le_trans (by simp [w] : (2 * w 2 : ℤ) ≤ ∑ s ∈ ({0, 3} : Finset (Fin 9)), w s)
          (hsub_sum {0, 3} fun s hs => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with rfl | rfl <;> assumption)
      · exact le_trans (by simp [w] : (2 * w 3 : ℤ) ≤ ∑ s ∈ ({2} : Finset (Fin 9)), w s)
          (hsub_sum {2} fun s hs => by rw [Finset.mem_singleton.mp hs]; exact hb10)
      · exact le_trans (by simp [w] : (2 * w 4 : ℤ) ≤ ∑ s ∈ ({0, 5} : Finset (Fin 9)), w s)
          (hsub_sum {0, 5} fun s hs => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with rfl | rfl <;> assumption)
      · exact le_trans (by simp [w] : (2 * w 5 : ℤ) ≤ ∑ s ∈ ({4, 6} : Finset (Fin 9)), w s)
          (hsub_sum {4, 6} fun s hs => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with rfl | rfl <;> assumption)
      · exact le_trans (by simp [w] : (2 * w 6 : ℤ) ≤ ∑ s ∈ ({5, 7} : Finset (Fin 9)), w s)
          (hsub_sum {5, 7} fun s hs => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with rfl | rfl <;> assumption)
      · exact le_trans (by simp [w] : (2 * w 7 : ℤ) ≤ ∑ s ∈ ({6, 8} : Finset (Fin 9)), w s)
          (hsub_sum {6, 8} fun s hs => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with rfl | rfl <;> assumption)
      · exact le_trans (by simp [w] : (2 * w 8 : ℤ) ≤ ∑ s ∈ ({7} : Finset (Fin 9)), w s)
          (hsub_sum {7} fun s hs => by rw [Finset.mem_singleton.mp hs]; exact hd43)
    -- Now `p = 1`, `q = 2`, `r ∈ {2, 3, 4}`! Build `eE : Fin (r + 4) ≃ ι` matching `CartanMatrix.E (r + 4)`!
    let idxE : Fin (r + 4) → Unit ⊕ Fin p ⊕ Fin q ⊕ Fin r := fun i =>
      if i.val = 0 then Sum.inr (Sum.inr (Sum.inl ⟨1, by omega⟩))
      else if i.val = 1 then Sum.inr (Sum.inl ⟨0, by omega⟩)
      else if i.val = 2 then Sum.inr (Sum.inr (Sum.inl ⟨0, by omega⟩))
      else if i.val = 3 then Sum.inl ()
      else Sum.inr (Sum.inr (Sum.inr ⟨i.val - 4, by omega⟩))
    let invE : Unit ⊕ Fin p ⊕ Fin q ⊕ Fin r → ℕ
      | Sum.inl () => 3
      | Sum.inr (Sum.inl _) => 1
      | Sum.inr (Sum.inr (Sum.inl j)) => if j.val = 0 then 2 else 0
      | Sum.inr (Sum.inr (Sum.inr j)) => j.val + 4
    have hinvE : ∀ i : Fin (r + 4), invE (idxE i) = i.val := fun i => by
      dsimp only [idxE]; split_ifs <;> simp [invE] <;> omega
    let toE : Fin (r + 4) → ι := treeMap ∘ idxE
    have htoE_inj : Injective toE := htreeMap_inj.comp fun i j hij =>
      Fin.ext ((hinvE i).symm.trans ((congrArg invE hij).trans (hinvE j)))
    have htoE_surj : Function.Surjective toE := by
      intro x
      rcases hcover x with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact ⟨⟨3, by omega⟩, by simp [toE, idxE, treeMap]⟩
      · have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
        rw [hi0]; exact ⟨⟨1, by omega⟩, by simp [toE, idxE, treeMap]⟩
      · by_cases hi0 : i.val = 0
        · have : i = ⟨0, by omega⟩ := Fin.ext hi0
          rw [this]; exact ⟨⟨2, by omega⟩, by simp [toE, idxE, treeMap]⟩
        · have : i = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [this]; exact ⟨⟨0, by omega⟩, by simp [toE, idxE, treeMap]⟩
      · refine ⟨⟨i.val + 4, by omega⟩, ?_⟩
        have h0 : i.val + 4 ≠ 0 := by omega
        have h1 : i.val + 4 ≠ 1 := by omega
        have h2 : i.val + 4 ≠ 2 := by omega
        have h3 : i.val + 4 ≠ 3 := by omega
        simp only [toE, Function.comp_apply, idxE, h0, h1, h2, h3, ↓reduceIte, treeMap]
        exact congrArg (fun k => (gd k).1) (Fin.ext (by dsimp; omega))
    let eE : Fin (r + 4) ≃ ι := Equiv.ofBijective toE ⟨htoE_inj, htoE_surj⟩
    have hE_mat : M.submatrix eE eE = CartanMatrix.E (r + 4) := by
      ext i j
      change M (toE i) (toE j) = CartanMatrix.E (r + 4) i j
      simp only [CartanMatrix.E, Matrix.of_apply]
      rw [hM_eq]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : toE i ≠ toE j := fun h => hij (htoE_inj h)
        simp only [hij, hne, ↓reduceIte]
        let tagOf : Unit ⊕ Fin p ⊕ Fin q ⊕ Fin r → ℕ × ℕ
          | Sum.inl () => (0, 0)
          | Sum.inr (Sum.inl k) => (1, k.val)
          | Sum.inr (Sum.inr (Sum.inl k)) => (2, k.val)
          | Sum.inr (Sum.inr (Sum.inr k)) => (3, k.val)
        have htree_adj : ∀ u v : Unit ⊕ Fin p ⊕ Fin q ⊕ Fin r,
            cartanAdj M (treeMap u) (treeMap v) ↔
            ((tagOf u).1 = 0 ∧ (tagOf v).1 ≠ 0 ∧ (tagOf v).2 = 0) ∨
            ((tagOf v).1 = 0 ∧ (tagOf u).1 ≠ 0 ∧ (tagOf u).2 = 0) ∨
            ((tagOf u).1 = (tagOf v).1 ∧ (tagOf u).1 ≠ 0 ∧
              ((tagOf u).2 + 1 = (tagOf v).2 ∨ (tagOf v).2 + 1 = (tagOf u).2)) := by
          rintro (⟨⟩ | i' | i' | i') (⟨⟩ | j' | j' | j')
          all_goals dsimp only [treeMap, tagOf]
          · exact ⟨fun h => absurd h cartanAdj_irrefl, by omega⟩
          · exact (hc_adj_a j').trans (by omega)
          · exact (hc_adj_b j').trans (by omega)
          · exact (hc_adj_d j').trans (by omega)
          · exact ((cartanAdj_symm hM).trans (hc_adj_a i')).trans (by omega)
          · exact (hga_adj i' j').trans (by omega)
          · exact ⟨fun h => absurd h (hno_edge_ab i' j'), by omega⟩
          · exact ⟨fun h => absurd h (hno_edge_ad i' j'), by omega⟩
          · exact ((cartanAdj_symm hM).trans (hc_adj_b i')).trans (by omega)
          · exact ⟨fun h => absurd ((cartanAdj_symm hM).mp h) (hno_edge_ab j' i'), by omega⟩
          · exact (hgb_adj i' j').trans (by omega)
          · exact ⟨fun h => absurd h (hno_edge_bd i' j'), by omega⟩
          · exact ((cartanAdj_symm hM).trans (hc_adj_d i')).trans (by omega)
          · exact ⟨fun h => absurd ((cartanAdj_symm hM).mp h) (hno_edge_ad j' i'), by omega⟩
          · exact ⟨fun h => absurd ((cartanAdj_symm hM).mp h) (hno_edge_bd j' i'), by omega⟩
          · exact (hgd_adj i' j').trans (by omega)
        have htag_idx : ∀ k : Fin (r + 4), tagOf (idxE k) =
            (if k.val = 0 then (2, 1) else if k.val = 1 then (1, 0)
             else if k.val = 2 then (2, 0) else if k.val = 3 then (0, 0)
             else (3, k.val - 4)) := fun k => by
          dsimp only [idxE]; split_ifs <;> rfl
        have hadj_iff : cartanAdj M (toE i) (toE j) ↔
            (i.val = 0 ∧ j.val = 2) ∨ (j.val = 0 ∧ i.val = 2) ∨
            (i.val = 1 ∧ j.val = 3) ∨ (j.val = 1 ∧ i.val = 3) ∨
            (2 ≤ i.val ∧ i.val + 1 = j.val) ∨ (2 ≤ j.val ∧ j.val + 1 = i.val) := by
          dsimp only [toE, Function.comp_apply]
          rw [htree_adj, htag_idx i, htag_idx j]
          exact idxE_adj_iff i.val j.val
        by_cases hcond : cartanAdj M (toE i) (toE j)
        · rw [ite_eq_left_iff.mpr (fun h => absurd hcond h),
            ite_eq_left_iff.mpr (fun h => absurd (hadj_iff.mp hcond) h)]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hcond),
            ite_eq_right_iff.mpr (fun h => absurd (hadj_iff.mpr h) hcond)]
    have hr_cases : r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases hr_cases with rfl | rfl | rfl
    · exact ⟨SimpleDynkinType.E6, trivial, eE, hE_mat⟩
    · exact ⟨SimpleDynkinType.E7, trivial, eE, hE_mat⟩
    · exact ⟨SimpleDynkinType.E8, trivial, eE, hE_mat⟩

/-- **Dynkin Classification Theorem (Existence)**: every nonempty indecomposable finite-type
Cartan matrix `M : Matrix ι ι ℤ` is simultaneously permutation-equivalent (`M.submatrix e e`) to
the Cartan matrix of a canonical simple Dynkin type `A_n` (`n ≥ 1`), `B_n` (`n ≥ 2`),
`C_n` (`n ≥ 3`), `D_n` (`n ≥ 4`), `G₂`, `F₄`, `E₆`, `E₇`, or `E₈`. -/
theorem _root_.Matrix.IsFiniteCartan.exists_canonical_type [Nonempty ι]
    (hM : M.IsFiniteCartan) (hI : M.IsIndecomposable) :
    ∃ (t : SimpleDynkinType), t.IsCanonical ∧
      ∃ e : Fin t.rank ≃ ι, M.submatrix e e = t.cartanMatrix := by
  classical
  -- Step 1: Check for a triple edge (`G₂`).
  by_cases h3 : ∃ i j : ι, i ≠ j ∧ M i j * M j i = 3
  · obtain ⟨i, j, hij, hwt⟩ := h3
    -- Orient `(i, j)` so `M i j = -3, M j i = -1`.
    have horient : ∃ a b : ι, a ≠ b ∧ M a b = -3 ∧ M b a = -1 := by
      rcases cartanAdj_entry_cases hM ⟨hij, fun h0 => by simp [h0] at hwt⟩ with h | h | h | h | h
      · exfalso; rw [h.1, h.2] at hwt; norm_num at hwt
      · exfalso; rw [h.1, h.2] at hwt; norm_num at hwt
      · exfalso; rw [h.1, h.2] at hwt; norm_num at hwt
      · exact ⟨i, j, hij, h.1, h.2⟩
      · exact ⟨j, i, hij.symm, h.2, h.1⟩
    obtain ⟨a, b, hab, hMab, hMba⟩ := horient
    have hother : ∀ x : ι, x ≠ a → x ≠ b → M a x = 0 ∧ M b x = 0 := by
      intro x hxa hxb
      constructor
      · by_contra hne
        have hsub : ({b, x} : Finset ι) ⊆ Finset.univ.erase a :=
          Finset.insert_subset_iff.mpr ⟨Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩,
            Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hxa, Finset.mem_univ _⟩)⟩
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun u => M a u * M u a) hsub
          fun u hu _ => mul_nonneg_of_nonpos_of_nonpos
            (hM.offDiag_nonpos a u (Finset.mem_erase.mp hu).1.symm)
            (hM.offDiag_nonpos u a (Finset.mem_erase.mp hu).1)
        rw [Finset.sum_pair hxb.symm, hMab, hMba] at hle
        have hax := cartanAdj_weight_pos hM ⟨hxa.symm, hne⟩
        linarith [hM.sum_edgeWeight_le_three a]
      · by_contra hne
        have hsub : ({a, x} : Finset ι) ⊆ Finset.univ.erase b :=
          Finset.insert_subset_iff.mpr ⟨Finset.mem_erase.mpr ⟨hab, Finset.mem_univ _⟩,
            Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hxb, Finset.mem_univ _⟩)⟩
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun u => M b u * M u b) hsub
          fun u hu _ => mul_nonneg_of_nonpos_of_nonpos
            (hM.offDiag_nonpos b u (Finset.mem_erase.mp hu).1.symm)
            (hM.offDiag_nonpos u b (Finset.mem_erase.mp hu).1)
        rw [Finset.sum_pair hxa.symm, hMab, hMba] at hle
        have hbx := cartanAdj_weight_pos hM ⟨hxb.symm, hne⟩
        linarith [hM.sum_edgeWeight_le_three b]
    have hall : ∀ x : ι, x = a ∨ x = b := by
      intro x
      have hreach := reflTransGen_cartanAdj_of_isIndecomposable hI a x
      induction hreach with
      | refl => exact Or.inl rfl
      | @tail y z _ hyz ih =>
        by_contra hnot; push Not at hnot
        rcases ih with rfl | rfl
        · exact hyz.2 (hother z hnot.1 hnot.2).1
        · exact hyz.2 (hother z hnot.1 hnot.2).2
    let e : Fin 2 ≃ ι :=
      { toFun := ![a, b]
        invFun := fun x => if x = a then 0 else 1
        left_inv := fun k => by fin_cases k <;> simp [hab.symm]
        right_inv := fun x => by
          rcases hall x with rfl | rfl <;> simp [hab.symm] }
    refine ⟨SimpleDynkinType.G2, trivial, e, ?_⟩
    change M.submatrix e e = CartanMatrix.G₂
    ext r s; fin_cases r <;> fin_cases s <;>
      dsimp [e, CartanMatrix.G₂] <;> simp [hM.diag, hMab, hMba]
  -- Step 2: No triple edge. Apply `exists_unique_heavy_feature`.
  push Not at h3
  have hno3 : ∀ i j : ι, i ≠ j → M i j * M j i ≤ 2 := fun i j hij => by
    have := hM.mul_comm_le_three hij; have := h3 i j hij; omega
  rcases exists_unique_heavy_feature hM hI hno3 with
    ⟨hdeg, hsingle⟩ | ⟨hdeg, u, v, huv, hMuv, hMvu, huniq⟩ | ⟨hsingle, c, hc3, hdeg_other⟩
  · -- Case I: Simply-laced path → `A_n` (`n = card ι ≥ 1`).
    obtain ⟨v₀, hv₀⟩ := exists_deg_le_one hM hI
    obtain ⟨e, _, he_adj⟩ := exists_path_equiv_of_deg_le_two (Fintype.card ι) rfl hM hI hdeg v₀ hv₀
    refine ⟨SimpleDynkinType.A (Fintype.card ι), Fintype.card_pos, e, ?_⟩
    change M.submatrix e e = CartanMatrix.A (Fintype.card ι)
    ext i j
    simp only [Matrix.submatrix_apply, CartanMatrix.A, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp [hM.diag]
    · simp only [hij, ↓reduceIte]
      by_cases hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val
      · rw [ite_eq_left_iff.mpr (fun h => absurd hadj h)]
        have hca := (he_adj i j).mpr hadj
        have hle1 := hsingle _ _ hca.1
        rcases cartanAdj_entry_cases hM hca with h | h | h | h | h
        · exact h.1
        · exfalso; rw [h.1, h.2] at hle1; norm_num at hle1
        · exfalso; rw [h.1, h.2] at hle1; norm_num at hle1
        · exfalso; rw [h.1, h.2] at hle1; norm_num at hle1
        · exfalso; rw [h.1, h.2] at hle1; norm_num at hle1
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hadj)]
        by_contra hne0
        exact hadj ((he_adj i j).mp ⟨fun h => hij (e.injective h), hne0⟩)
  · -- Case II: Path with unique double edge `(u, v)` (`M u v = -2, M v u = -1`) → `B_n`, `C_n`, or `F_4`.
    obtain ⟨v₀, hv₀⟩ := exists_deg_le_one hM hI
    set n := Fintype.card ι with hn_def
    obtain ⟨e₀, _, he₀_adj⟩ := exists_path_equiv_of_deg_le_two n rfl hM hI hdeg v₀ hv₀
    have hu_adj_v : cartanAdj M u v := ⟨huv, by omega⟩
    have hpos_uv : (e₀.symm u).val + 1 = (e₀.symm v).val ∨ (e₀.symm v).val + 1 = (e₀.symm u).val := by
      rw [← he₀_adj (e₀.symm u) (e₀.symm v), Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hu_adj_v
    -- Orient the path `e : Fin n ≃ ι` so `e k = u` and `e (k + 1) = v` (i.e. `M (e k) (e (k+1)) = -2`).
    have horient : ∃ (e : Fin n ≃ ι) (k : ℕ) (hk : k + 1 < n),
        (∀ i j : Fin n, cartanAdj M (e i) (e j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
        e ⟨k, by omega⟩ = u ∧ e ⟨k + 1, hk⟩ = v := by
      rcases hpos_uv with h | h
      · exact ⟨e₀, (e₀.symm u).val, by omega, he₀_adj, by simp,
          by have : (⟨(e₀.symm u).val + 1, by omega⟩ : Fin n) = e₀.symm v := Fin.ext h
             rw [this, Equiv.apply_symm_apply]⟩
      · let e₁ : Fin n ≃ ι := Fin.revPerm.trans e₀
        refine ⟨e₁, (Fin.rev (e₀.symm u)).val, ?_, ?_, ?_, ?_⟩
        · simp only [Fin.val_rev]; omega
        · intro i j
          change cartanAdj M (e₀ i.rev) (e₀ j.rev) ↔ _
          rw [he₀_adj]
          simp only [Fin.val_rev]; omega
        · simp only [e₁, Equiv.trans_apply, Fin.revPerm_apply]
          have : Fin.rev (⟨(Fin.rev (e₀.symm u)).val, by simp [Fin.val_rev]; omega⟩ : Fin n) =
              e₀.symm u := by ext; simp [Fin.val_rev]; omega
          rw [this, Equiv.apply_symm_apply]
        · simp only [e₁, Equiv.trans_apply, Fin.revPerm_apply]
          have : Fin.rev (⟨(Fin.rev (e₀.symm u)).val + 1, by simp [Fin.val_rev]; omega⟩ : Fin n) =
              e₀.symm v := by ext; simp [Fin.val_rev]; omega
          rw [this, Equiv.apply_symm_apply]
    obtain ⟨e, k, hk, he_adj, heu, hev⟩ := horient
    -- Every edge of `e` other than `(k, k + 1)` is `(-1, -1)`.
    have hsingle_e : ∀ i j : Fin n, i.val + 1 = j.val → i.val ≠ k →
        M (e i) (e j) = -1 ∧ M (e j) (e i) = -1 := by
      intro i j hij hik
      have hca : cartanAdj M (e i) (e j) := (he_adj i j).mpr (Or.inl hij)
      have hne2 : M (e i) (e j) * M (e j) (e i) ≠ 2 := by
        intro hwt2
        rcases huniq (e i) (e j) hca.1 hwt2 with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact hik (congrArg Fin.val (e.injective (h1.trans heu.symm)))
        · have hi_eq : i.val = k + 1 := congrArg Fin.val (e.injective (h1.trans hev.symm))
          have hj_eq : j.val = k := congrArg Fin.val (e.injective (h2.trans heu.symm))
          omega
      have hle2 := hno3 _ _ hca.1
      rcases cartanAdj_entry_cases hM hca with h | h | h | h | h
      · exact h
      · exfalso; exact hne2 (by rw [h.1, h.2]; norm_num)
      · exfalso; exact hne2 (by rw [h.1, h.2]; norm_num)
      · exfalso; rw [h.1, h.2] at hle2; norm_num at hle2
      · exfalso; rw [h.1, h.2] at hle2; norm_num at hle2
    -- Now split on `k + 1 = n - 1` (`B_n`), `k = 0` (`C_n`), or interior (`F_4`)!
    by_cases hright : k + 1 = n - 1
    · -- `B_n` (`n ≥ 2`).
      refine ⟨SimpleDynkinType.B n, show 2 ≤ n by omega, e, ?_⟩
      change M.submatrix e e = CartanMatrix.B n
      ext i j
      simp only [Matrix.submatrix_apply, CartanMatrix.B, Matrix.of_apply]
      by_cases hij : i = j
      · subst hij; simp [hM.diag]
      · simp only [hij, ↓reduceIte]
        by_cases h1 : i.val + 1 = j.val
        · simp only [h1, ↓reduceIte]
          by_cases hj : j.val = n - 1
          · simp only [hj, ↓reduceIte]
            have hei : e i = u := by
              rw [show i = ⟨k, Nat.lt_of_succ_lt hk⟩ from Fin.ext (by dsimp; omega)]; exact heu
            have hej : e j = v := by
              rw [show j = ⟨k + 1, hk⟩ from Fin.ext (by dsimp; omega)]; exact hev
            rw [hei, hej]; exact hMuv
          · simp only [hj, ↓reduceIte]
            exact (hsingle_e i j h1 (by omega)).1
        · simp only [h1, ↓reduceIte]
          by_cases h2 : j.val + 1 = i.val
          · simp only [h2, ↓reduceIte]
            by_cases hi : i.val = n - 1
            · have hei : e i = v := by
                rw [show i = ⟨k + 1, hk⟩ from Fin.ext (by dsimp; omega)]; exact hev
              have hej : e j = u := by
                rw [show j = ⟨k, Nat.lt_of_succ_lt hk⟩ from Fin.ext (by dsimp; omega)]; exact heu
              rw [hei, hej]; exact hMvu
            · exact (hsingle_e j i h2 (by omega)).2
          · simp only [h2, ↓reduceIte]
            by_contra hne0
            have := (he_adj i j).mp ⟨fun h => hij (e.injective h), hne0⟩
            exact h1 (this.resolve_right h2)
    · by_cases hleft : k = 0
      · -- `k = 0` and `k + 1 < n - 1` ⇒ `n ≥ 3`: reverse `e` to get `C_n`!
        let e' : Fin n ≃ ι := Fin.revPerm.trans e
        refine ⟨SimpleDynkinType.C n, show 3 ≤ n by omega, e', ?_⟩
        change M.submatrix e' e' = CartanMatrix.C n
        ext i j
        simp only [Matrix.submatrix_apply, CartanMatrix.C, Matrix.of_apply, e',
          Equiv.trans_apply, Fin.revPerm_apply]
        by_cases hij : i = j
        · subst hij; simp [hM.diag]
        · simp only [hij, ↓reduceIte]
          by_cases h1 : i.val + 1 = j.val
          · simp only [h1, ↓reduceIte]
            have hrev : j.rev.val + 1 = i.rev.val := by simp [Fin.val_rev]; omega
            by_cases hj : j.val = n - 1
            · have hi_eq : i.rev = ⟨k + 1, hk⟩ := Fin.ext (by simp [Fin.val_rev]; omega)
              have hj_eq : j.rev = ⟨k, by omega⟩ := Fin.ext (by simp [Fin.val_rev]; omega)
              rw [hi_eq, hj_eq, heu, hev]; exact hMvu
            · exact (hsingle_e j.rev i.rev hrev (by simp [Fin.val_rev]; omega)).2
          · simp only [h1, ↓reduceIte]
            by_cases h2 : j.val + 1 = i.val
            · simp only [h2, ↓reduceIte]
              have hrev : i.rev.val + 1 = j.rev.val := by simp [Fin.val_rev]; omega
              by_cases hi : i.val = n - 1
              · simp only [hi, ↓reduceIte]
                have hi_eq : i.rev = ⟨k, by omega⟩ := Fin.ext (by simp [Fin.val_rev]; omega)
                have hj_eq : j.rev = ⟨k + 1, hk⟩ := Fin.ext (by simp [Fin.val_rev]; omega)
                rw [hi_eq, hj_eq, heu, hev]; exact hMuv
              · simp only [hi, ↓reduceIte]
                exact (hsingle_e i.rev j.rev hrev (by simp [Fin.val_rev]; omega)).1
            · simp only [h2, ↓reduceIte]
              by_contra hne0
              have := (he_adj i.rev j.rev).mp ⟨fun h => hij (Fin.rev_injective (e.injective h)), hne0⟩
              simp only [Fin.val_rev] at this
              omega
      · -- `k ≥ 1` and `k + 1 < n - 1`: rule out `k ≥ 2` (`no_affineF4_left`) and `k + 3 < n` (`no_affineF4_right`)!
        have hk_lt2 : ¬ 2 ≤ k := fun hk2 => by
          let f : Fin 5 → ι := fun t => e ⟨k - 2 + t.val, by omega⟩
          have hf : Injective f := fun a b h => Fin.ext (by
            have := congrArg Fin.val (e.injective h); dsimp at this; omega)
          have hf_at : ∀ (t : Fin 5) (m : ℕ) (hm : m < n), k - 2 + t.val = m → f t = e ⟨m, hm⟩ :=
            fun t m hm h => congrArg e (Fin.ext h)
          apply hM.no_affineF4_left f hf
          · rw [hf_at 0 (k - 2) (by omega) (by simp), hf_at 1 (k - 1) (by omega) (by simp; omega)]
            exact hsingle_e ⟨k - 2, by omega⟩ ⟨k - 1, by omega⟩ (by simp; omega) (by simp; omega)
          · rw [hf_at 1 (k - 1) (by omega) (by simp; omega), hf_at 2 k (by omega) (by simp; omega)]
            exact hsingle_e ⟨k - 1, by omega⟩ ⟨k, by omega⟩ (by simp; omega) (by simp; omega)
          · rw [hf_at 2 k (by omega) (by simp; omega), hf_at 3 (k + 1) hk (by simp; omega), heu, hev]
            exact ⟨hMuv, hMvu⟩
          · rw [hf_at 3 (k + 1) hk (by simp; omega), hf_at 4 (k + 2) (by omega) (by simp; omega)]
            exact hsingle_e ⟨k + 1, hk⟩ ⟨k + 2, by omega⟩ (by simp) (by simp)
        have hn_lt5 : ¬ k + 3 < n := fun hk3 => by
          let f : Fin 5 → ι := fun t => e ⟨k - 1 + t.val, by omega⟩
          have hf : Injective f := fun a b h => Fin.ext (by
            have := congrArg Fin.val (e.injective h); dsimp at this; omega)
          have hf_at : ∀ (t : Fin 5) (m : ℕ) (hm : m < n), k - 1 + t.val = m → f t = e ⟨m, hm⟩ :=
            fun t m hm h => congrArg e (Fin.ext h)
          apply hM.no_affineF4_right f hf
          · rw [hf_at 0 (k - 1) (by omega) (by simp), hf_at 1 k (by omega) (by simp; omega)]
            exact hsingle_e ⟨k - 1, by omega⟩ ⟨k, by omega⟩ (by simp; omega) (by simp; omega)
          · rw [hf_at 1 k (by omega) (by simp; omega), hf_at 2 (k + 1) hk (by simp; omega), heu, hev]
            exact ⟨hMuv, hMvu⟩
          · rw [hf_at 2 (k + 1) hk (by simp; omega), hf_at 3 (k + 2) (by omega) (by simp; omega)]
            exact hsingle_e ⟨k + 1, hk⟩ ⟨k + 2, by omega⟩ (by simp) (by simp)
          · rw [hf_at 3 (k + 2) (by omega) (by simp; omega), hf_at 4 (k + 3) hk3 (by simp; omega)]
            exact hsingle_e ⟨k + 2, by omega⟩ ⟨k + 3, hk3⟩ (by simp) (by dsimp; omega)
        have hk1 : k = 1 := by omega
        have hn4 : n = 4 := by omega
        subst hk1
        let e4 : Fin 4 ≃ ι := (finCongr hn4.symm).trans e
        refine ⟨SimpleDynkinType.F4, trivial, e4, ?_⟩
        change M.submatrix e4 e4 = CartanMatrix.F₄
        have h01 := hsingle_e ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp) (by simp)
        have h23 := hsingle_e ⟨2, by omega⟩ ⟨3, by omega⟩ (by simp) (by simp)
        have he4_at : ∀ (a : Fin 4), e4 a = e ⟨a.val, by omega⟩ := fun _ => rfl
        have hnonadj : ∀ (a b : Fin n), a.val ≠ b.val → ¬ (a.val + 1 = b.val ∨ b.val + 1 = a.val) →
            M (e a) (e b) = 0 := fun a b hab h => by
          by_contra h0
          exact h ((he_adj a b).mp ⟨fun h' => hab (congrArg Fin.val (e.injective h')), h0⟩)
        ext i j
        simp only [Matrix.submatrix_apply, he4_at]
        fin_cases i <;> fin_cases j <;> dsimp [CartanMatrix.F₄]
        · exact hM.diag _
        · exact h01.1
        · exact hnonadj ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp) (by simp)
        · exact hnonadj ⟨0, by omega⟩ ⟨3, by omega⟩ (by simp) (by simp)
        · exact h01.2
        · exact hM.diag _
        · rw [heu, hev]; exact hMuv
        · exact hnonadj ⟨1, by omega⟩ ⟨3, by omega⟩ (by simp) (by simp)
        · exact hnonadj ⟨2, by omega⟩ ⟨0, by omega⟩ (by simp) (by simp)
        · rw [heu, hev]; exact hMvu
        · exact hM.diag _
        · exact h23.1
        · exact hnonadj ⟨3, by omega⟩ ⟨0, by omega⟩ (by simp) (by simp)
        · exact hnonadj ⟨3, by omega⟩ ⟨1, by omega⟩ (by simp) (by simp)
        · exact h23.2
        · exact hM.diag _
  · -- Case III: Simply-laced tree with unique branch point `c` of degree `3` → `D_n`, `E_6`, `E_7`, `E_8`.
    exact exists_canonical_type_branch hM hI hsingle hc3 hdeg_other

/-! ### Part 4: Uniqueness of the canonical Dynkin type, Root-System Corollary, and Prime Tables -/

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

/-- **Uniqueness of the canonical Dynkin type**: if two canonical simple Dynkin types have
permutation-equivalent Cartan matrices, they are equal. -/
theorem SimpleDynkinType.eq_of_cartanMatrix_submatrix_eq {t₁ t₂ : SimpleDynkinType}
    (ht₁ : t₁.IsCanonical) (ht₂ : t₂.IsCanonical)
    (e : Fin t₁.rank ≃ Fin t₂.rank)
    (he : t₂.cartanMatrix.submatrix e e = t₁.cartanMatrix) : t₁ = t₂ := by
  have hrank : t₁.rank = t₂.rank := by
    have := Fintype.card_congr e; simpa using this
  -- Invariant 1: determinant!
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
      ((∃ i j, t.cartanMatrix i j = -3) ↔ t = G2) := by
    intro t ht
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
      have hD : ∀ i j : Fin n, CartanMatrix.D n i j ≠ -3 := fun i j => by
        simp only [CartanMatrix.D, Matrix.of_apply]; split_ifs <;> omega
      exact ⟨fun ⟨i, j, h⟩ => absurd h (hD i j), fun h => by cases h⟩
  have hhas2 : ∀ {t : SimpleDynkinType}, t.IsCanonical →
      ((∃ i j, t.cartanMatrix i j = -2) ↔ (∃ n, t = B n) ∨ (∃ n, t = C n) ∨ t = F4) := by
    intro t ht
    cases t with
    | A n =>
      have hA : ∀ i j : Fin n, CartanMatrix.A n i j ≠ -2 := fun i j => by
        simp only [CartanMatrix.A, Matrix.of_apply]; split_ifs <;> omega
      exact ⟨fun ⟨i, j, h⟩ => absurd h (hA i j),
        fun h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ | h <;> cases h⟩
    | D n =>
      have hD : ∀ i j : Fin n, CartanMatrix.D n i j ≠ -2 := fun i j => by
        simp only [CartanMatrix.D, Matrix.of_apply]; split_ifs <;> omega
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
  -- Helper: distinguish `B n` from `C n` for `n ≥ 3` using the degree of the `-2` row vertex!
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
  -- Now compare all pairs using `hrank`, `hdet`, `hhas3`, `hhas2`, `hB_deg`, `hC_deg`!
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

/-! ### Part 5: Corollary for Mathlib's `RootPairing` and agreement with prime tables -/

section RootPairingAndPrimes

/-- **Dynkin classification for irreducible finite reduced crystallographic root systems**:
the Cartan matrix of any base `b` of such a root system is permutation-equivalent to the Cartan
matrix of a unique canonical `SimpleDynkinType`. -/
theorem rootPairing_existsUnique_canonical_type {ι R M N : Type*}
    [Finite ι] [Nonempty ι] [DecidableEq ι]
    [CommRing R] [CharZero R] [IsDomain R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {P : RootPairing ι R M N} [P.IsRootSystem] [P.IsCrystallographic]
    [P.IsReduced] [P.IsIrreducible] (b : P.Base) :
    ∃! t : SimpleDynkinType, t.IsCanonical ∧
      ∃ e : Fin t.rank ≃ b.support, b.cartanMatrix.submatrix e e = t.cartanMatrix := by
  have : Nonempty b.support := b.support_nonempty.coe_sort
  exact b.cartanMatrix_isFiniteCartan.existsUnique_canonical_type b.cartanMatrix_isIndecomposable

namespace SimpleDynkinType

/-- The coefficients of the highest root `α̃ = ∑ c_i α_i` in the simple-root basis matching
`SimpleDynkinType.cartanMatrix`. -/
def highestRootCoeff : (t : SimpleDynkinType) → Fin t.rank → ℕ
  | A _ => fun _ => 1
  | B _ => fun i => if i.val = 0 then 1 else 2
  | C n => fun i => if i.val = n - 1 then 1 else 2
  | D n => fun i => if i.val = 0 ∨ i.val = n - 2 ∨ i.val = n - 1 then 1 else 2
  | G2 => ![2, 3]
  | F4 => ![2, 3, 4, 2]
  | E6 => ![1, 2, 2, 3, 2, 1]
  | E7 => ![2, 2, 3, 4, 3, 2, 1]
  | E8 => ![2, 3, 4, 6, 5, 4, 3, 2]

/-- The coefficients of the coroot of the highest root `α̃^∨ = ∑ c_i^∨ α_i^∨` (equivalently, the
highest short root of `Φ^∨`) in the simple-coroot basis matching `SimpleDynkinType.cartanMatrix`. -/
def highestCorootCoeff : (t : SimpleDynkinType) → Fin t.rank → ℕ
  | A _ => fun _ => 1
  | B n => fun i => if i.val = 0 ∨ i.val = n - 1 then 1 else 2
  | C _ => fun _ => 1
  | D n => fun i => if i.val = 0 ∨ i.val = n - 2 ∨ i.val = n - 1 then 1 else 2
  | G2 => ![2, 1]
  | F4 => ![2, 3, 2, 1]
  | E6 => ![1, 2, 2, 3, 2, 1]
  | E7 => ![2, 2, 3, 4, 3, 2, 1]
  | E8 => ![2, 3, 4, 6, 5, 4, 3, 2]

lemma highestRootCoeff_pos (t : SimpleDynkinType) (i : Fin t.rank) :
    0 < t.highestRootCoeff i := by
  cases t with
  | A _ => exact Nat.zero_lt_one
  | B _ | C _ | D _ => dsimp [highestRootCoeff]; split_ifs <;> omega
  | G2 | F4 | E6 | E7 | E8 => fin_cases i <;> decide

lemma highestCorootCoeff_pos (t : SimpleDynkinType) (i : Fin t.rank) :
    0 < t.highestCorootCoeff i := by
  cases t with
  | A _ | C _ => exact Nat.zero_lt_one
  | B _ | D _ => dsimp [highestCorootCoeff]; split_ifs <;> omega
  | G2 | F4 | E6 | E7 | E8 => fin_cases i <;> decide

/-- A prime `p` is bad for a canonical Dynkin type `t` iff `p` divides some coefficient of the
highest root `α̃`. -/
theorem isBadPrime_iff_exists_dvd_highestRootCoeff {t : SimpleDynkinType} (ht : t.IsCanonical)
    {p : ℕ} (hp : p.Prime) :
    t.IsBadPrime p ↔ ∃ i : Fin t.rank, p ∣ t.highestRootCoeff i := by
  cases t with
  | A n =>
    simp only [IsBadPrime, highestRootCoeff, Nat.dvd_one, hp.ne_one, exists_false]
  | B n =>
    dsimp [IsCanonical] at ht
    simp only [IsBadPrime, highestRootCoeff, rank]
    constructor
    · rintro rfl; exact ⟨⟨1, by omega⟩, by simp⟩
    · rintro ⟨i, hi⟩; split_ifs at hi
      · exact absurd (Nat.dvd_one.mp hi) hp.ne_one
      · exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hi
  | C n =>
    dsimp [IsCanonical] at ht
    simp only [IsBadPrime, highestRootCoeff, rank]
    constructor
    · rintro rfl; exact ⟨⟨0, by omega⟩, by simp [show (0 : ℕ) ≠ n - 1 by omega]⟩
    · rintro ⟨i, hi⟩; split_ifs at hi
      · exact absurd (Nat.dvd_one.mp hi) hp.ne_one
      · exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hi
  | D n =>
    dsimp [IsCanonical] at ht
    simp only [IsBadPrime, highestRootCoeff, rank]
    constructor
    · rintro rfl
      refine ⟨⟨1, by omega⟩, ?_⟩
      have hne : ¬ (1 = n - 2 ∨ 1 = n - 1) := by omega
      simp [hne]
    · rintro ⟨i, hi⟩; split_ifs at hi
      · exact absurd (Nat.dvd_one.mp hi) hp.ne_one
      · exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hi
  | G2 =>
    simp only [IsBadPrime, highestRootCoeff, rank, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl dvd_rfl
      · exact Or.inr dvd_rfl
    · rintro (h | h)
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)
  | F4 =>
    simp only [IsBadPrime, highestRootCoeff, rank, Fin.exists_fin_succ, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one, IsEmpty.exists_iff,
      or_false]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl dvd_rfl
      · exact Or.inr (Or.inl dvd_rfl)
    · rintro (h | h | h | h)
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
          (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from h)))
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  | E6 =>
    simp only [IsBadPrime, highestRootCoeff, rank, Fin.exists_fin_succ, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one, IsEmpty.exists_iff,
      or_false]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inr (Or.inl dvd_rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inl dvd_rfl)))
    · rintro (h | h | h | h | h | h)
      · exact absurd (Nat.dvd_one.mp h) hp.ne_one
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
      · exact absurd (Nat.dvd_one.mp h) hp.ne_one
  | E7 =>
    simp only [IsBadPrime, highestRootCoeff, rank, Fin.exists_fin_succ, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one, IsEmpty.exists_iff,
      or_false]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl dvd_rfl
      · exact Or.inr (Or.inr (Or.inl dvd_rfl))
    · rintro (h | h | h | h | h | h | h)
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
          (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from h)))
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
      · exact absurd (Nat.dvd_one.mp h) hp.ne_one
  | E8 =>
    simp only [IsBadPrime, highestRootCoeff, rank, Fin.exists_fin_succ, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one, IsEmpty.exists_iff,
      or_false]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact Or.inl dvd_rfl
      · exact Or.inr (Or.inl dvd_rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl dvd_rfl))))
    · rintro (h | h | h | h | h | h | h | h)
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h))
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
          (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from h)))
      · rcases hp.dvd_mul.mp (show p ∣ 2 * 3 from h) with h2 | h3
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp h))
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
          (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from h)))
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h))
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)

/-- A prime `p` is a torsion prime for a canonical Dynkin type `t` iff `p` divides some
coefficient of the highest coroot `α̃^∨`. -/
theorem isTorsionPrime_iff_exists_dvd_highestCorootCoeff {t : SimpleDynkinType}
    (ht : t.IsCanonical) {p : ℕ} (hp : p.Prime) :
    t.IsTorsionPrime p ↔ ∃ i : Fin t.rank, p ∣ t.highestCorootCoeff i := by
  cases t with
  | A n | C n =>
    simp only [IsTorsionPrime, highestCorootCoeff, Nat.dvd_one, hp.ne_one, exists_false]
  | B n =>
    dsimp [IsCanonical] at ht
    simp only [IsTorsionPrime, highestCorootCoeff, rank]
    constructor
    · rintro ⟨hn3, rfl⟩
      refine ⟨⟨1, by omega⟩, ?_⟩
      have hne : ¬ (1 = n - 1) := by omega
      simp [hne]
    · rintro ⟨i, hi⟩
      split_ifs at hi with h0
      · exact absurd (Nat.dvd_one.mp hi) hp.ne_one
      · exact ⟨by omega, (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hi⟩
  | D n =>
    dsimp [IsCanonical] at ht
    simp only [IsTorsionPrime, highestCorootCoeff, rank]
    constructor
    · rintro ⟨_, rfl⟩
      refine ⟨⟨1, by omega⟩, ?_⟩
      have hne : ¬ (1 = n - 2 ∨ 1 = n - 1) := by omega
      simp [hne]
    · rintro ⟨i, hi⟩
      split_ifs at hi
      · exact absurd (Nat.dvd_one.mp hi) hp.ne_one
      · exact ⟨ht, (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hi⟩
  | G2 =>
    simp only [IsTorsionPrime, highestCorootCoeff, rank, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor
    · rintro rfl; exact Or.inl dvd_rfl
    · rintro (h | h)
      · exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
      · exact absurd (Nat.dvd_one.mp h) hp.ne_one
  | F4 =>
    simp only [IsTorsionPrime, highestCorootCoeff, rank, Fin.exists_fin_succ, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one, IsEmpty.exists_iff,
      or_false]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl dvd_rfl
      · exact Or.inr (Or.inl dvd_rfl)
    · rintro (h | h | h | h)
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
      · exact absurd (Nat.dvd_one.mp h) hp.ne_one
  | E6 =>
    exact isBadPrime_iff_exists_dvd_highestRootCoeff (t := E6) trivial hp
  | E7 =>
    exact isBadPrime_iff_exists_dvd_highestRootCoeff (t := E7) trivial hp
  | E8 =>
    exact isBadPrime_iff_exists_dvd_highestRootCoeff (t := E8) trivial hp

/-- A characteristic `p` (`0` or a prime) is **very good** for a canonical Dynkin type `t` iff
`p` is good for `t` and (`p = 0` or `p` does not divide `|det(C_t)|`). -/
theorem isVeryGoodChar_iff_isGoodChar_and_not_dvd_det {t : SimpleDynkinType}
    (ht : t.IsCanonical) {p : ℕ} (hp : p = 0 ∨ p.Prime) :
    t.IsVeryGoodChar p ↔ t.IsGoodChar p ∧ (p = 0 ∨ ¬ (p ∣ t.cartanMatrix.det.natAbs)) := by
  rw [det_cartanMatrix ht]
  cases t with
  | A n =>
    simp only [IsVeryGoodChar, IsGoodChar, IsBadPrime, not_false_eq_true, true_and]
    have hdet : ((n : ℤ) + 1).natAbs = n + 1 := by omega
    rw [hdet]
  | B n | C n =>
    simp only [IsVeryGoodChar, IsGoodChar, IsBadPrime]
    rcases hp with rfl | hp'
    · simp
    · constructor
      · intro h; refine ⟨h, Or.inr fun hdvd => h ?_⟩
        exact (Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).mp (by simpa using hdvd)
      · exact fun h => h.1
  | E7 =>
    simp only [IsVeryGoodChar, IsGoodChar, IsBadPrime]
    rcases hp with rfl | hp'
    · simp
    · constructor
      · intro h; refine ⟨h, Or.inr fun hdvd => h (Or.inl ?_)⟩
        exact (Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).mp (by simpa using hdvd)
      · exact fun h => h.1
  | D n =>
    simp only [IsVeryGoodChar, IsGoodChar, IsBadPrime]
    rcases hp with rfl | hp'
    · simp
    · constructor
      · intro h; refine ⟨h, Or.inr fun hdvd => h ?_⟩
        exact (Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).mp
          (hp'.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using hdvd))
      · exact fun h => h.1
  | E6 =>
    simp only [IsVeryGoodChar, IsGoodChar, IsBadPrime]
    rcases hp with rfl | hp'
    · simp
    · constructor
      · intro h; refine ⟨h, Or.inr fun hdvd => h (Or.inr ?_)⟩
        exact (Nat.prime_dvd_prime_iff_eq hp' Nat.prime_three).mp (by simpa using hdvd)
      · exact fun h => h.1
  | G2 | F4 | E8 =>
    simp only [IsVeryGoodChar, IsGoodChar, IsBadPrime]
    rcases hp with rfl | hp'
    · simp
    · simp [hp'.ne_one]

/-! #### Symmetrizer and Unique Characterization of Highest Root / Coroot Coefficients -/

/-- The dual symmetrizer `e_i = ‖α̃‖² / ‖α_i‖² ∈ {1, 2, 3}` for each canonical Dynkin type,
satisfying `e_i * C_{ij} = e_j * C_{ji}` and `e_i * c_i^∨ = c_i`. -/
def dualSymmetrizer : (t : SimpleDynkinType) → Fin t.rank → ℕ
  | A _ | D _ | E6 | E7 | E8 => fun _ => 1
  | B n => fun i => if i.val = n - 1 then 2 else 1
  | C n => fun i => if i.val = n - 1 then 1 else 2
  | G2 => ![1, 3]
  | F4 => ![1, 1, 2, 2]

lemma dualSymmetrizer_pos (t : SimpleDynkinType) (i : Fin t.rank) :
    0 < t.dualSymmetrizer i := by
  cases t with
  | A _ | D _ | E6 | E7 | E8 => exact Nat.zero_lt_one
  | B _ | C _ => dsimp [dualSymmetrizer]; split_ifs <;> omega
  | G2 | F4 => fin_cases i <;> decide

lemma dualSymmetrizer_mul_highestCorootCoeff {t : SimpleDynkinType} (ht : t.IsCanonical)
    (i : Fin t.rank) :
    t.dualSymmetrizer i * t.highestCorootCoeff i = t.highestRootCoeff i := by
  cases t with
  | A _ | D _ => simp [dualSymmetrizer, highestCorootCoeff, highestRootCoeff]
  | B n =>
    dsimp [IsCanonical] at ht
    dsimp [dualSymmetrizer, highestCorootCoeff, highestRootCoeff]
    split_ifs <;> omega
  | C n =>
    dsimp [IsCanonical] at ht
    dsimp [dualSymmetrizer, highestCorootCoeff, highestRootCoeff]
    split_ifs <;> omega
  | G2 | F4 | E6 | E7 | E8 => fin_cases i <;> decide

lemma dualSymmetrizer_mul_cartanMatrix_symm {t : SimpleDynkinType} (ht : t.IsCanonical)
    (i j : Fin t.rank) :
    (t.dualSymmetrizer i : ℤ) * t.cartanMatrix i j =
      (t.dualSymmetrizer j : ℤ) * t.cartanMatrix j i := by
  revert i j
  cases t with
  | A n =>
    intro i j
    simp only [dualSymmetrizer, Nat.cast_one, one_mul, cartanMatrix]
    exact (CartanMatrix.A_isSymm n).apply j i
  | D n =>
    intro i j
    simp only [dualSymmetrizer, Nat.cast_one, one_mul, cartanMatrix]
    exact (CartanMatrix.D_isSymm n).apply j i
  | B n =>
    dsimp only [IsCanonical, rank] at ht ⊢
    intro i j
    have hi := i.isLt; have hj := j.isLt
    dsimp only [dualSymmetrizer, cartanMatrix]
    simp only [CartanMatrix.B, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte]
      split_ifs <;> first | (norm_num; done) | omega
  | C n =>
    dsimp only [IsCanonical, rank] at ht ⊢
    intro i j
    have hi := i.isLt; have hj := j.isLt
    dsimp only [dualSymmetrizer, cartanMatrix]
    simp only [CartanMatrix.C, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte]
      split_ifs <;> first | (norm_num; done) | omega
  | G2 | F4 | E6 | E7 | E8 => intro i j; fin_cases i <;> fin_cases j <;> decide

/-- Any positive symmetrizer `e` of an indecomposable finite-type Cartan matrix `M` gives a
positive-definite symmetric bilinear form `diagonal e * M`. -/
lemma posDef_of_symmetrizer {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℤ} (hM : M.IsFiniteCartan) (hI : M.IsIndecomposable)
    {e : ι → ℤ} (he_pos : ∀ i, 0 < e i) (he_symm : ∀ i j, e i * M i j = e j * M j i) :
    ∀ x : ι → ℤ, x ≠ 0 → 0 < x ⬝ᵥ (diagonal e * M) *ᵥ x := by
  obtain ⟨d, hd_pos, hd_posDef⟩ := hM.exists_posDef
  have hd_symm : ∀ i j, d i * M i j = d j * M j i := fun i j => by
    have h := congrFun (congrFun hd_posDef.isHermitian j) i
    simpa [Matrix.conjTranspose_apply, Matrix.mul_apply, Matrix.diagonal_apply] using h
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hprop : ∀ i : ι, e i * d i₀ = d i * e i₀ := by
    intro i
    have hreach := (isIndecomposable_iff_reflTransGen M).mp hI i₀ i
    induction hreach with
    | refl => ring
    | @tail a b _ hab ih =>
      have hba : M b a ≠ 0 := (not_iff_not.mpr (hM.zero_comm a b)).mp hab
      have hmul : (e b * d i₀) * M b a = (d b * e i₀) * M b a := by
        calc (e b * d i₀) * M b a = (e b * M b a) * d i₀ := by ring
          _ = (e a * M a b) * d i₀ := by rw [he_symm b a]
          _ = (e a * d i₀) * M a b := by ring
          _ = (d a * e i₀) * M a b := by rw [ih]
          _ = (d a * M a b) * e i₀ := by ring
          _ = (d b * M b a) * e i₀ := by rw [hd_symm a b]
          _ = (d b * e i₀) * M b a := by ring
      exact mul_right_cancel₀ hba hmul
  intro x hx
  have hpos_d : 0 < x ⬝ᵥ (diagonal d * M) *ᵥ x := by
    simpa using hd_posDef.dotProduct_mulVec_pos hx
  have hscale : d i₀ * (x ⬝ᵥ (diagonal e * M) *ᵥ x) =
      e i₀ * (x ⬝ᵥ (diagonal d * M) *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.diagonal_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hi := hprop i
    calc d i₀ * (x i * (e i * M i j * x j))
        = (e i * d i₀) * (x i * M i j * x j) := by ring
      _ = (d i * e i₀) * (x i * M i j * x j) := by rw [hi]
      _ = e i₀ * (x i * (d i * M i j * x j)) := by ring
  have hprod : 0 < d i₀ * (x ⬝ᵥ (diagonal e * M) *ᵥ x) := by
    rw [hscale]; exact mul_pos (he_pos i₀) hpos_d
  exact pos_of_mul_pos_right hprod (le_of_lt (hd_pos i₀))

/-- Helper: evaluate a row sum of `CartanMatrix.A n` applied to any vector `v`. -/
private lemma cartanA_mulVec_apply {n : ℕ} (v : Fin n → ℤ) (i : Fin n) :
    (CartanMatrix.A n *ᵥ v) i =
      2 * v i - (if h : 0 < i.val then v ⟨i.val - 1, by omega⟩ else 0) -
        (if h : i.val + 1 < n then v ⟨i.val + 1, h⟩ else 0) := by
  simp only [Matrix.mulVec, dotProduct, CartanMatrix.A, Matrix.of_apply]
  have hsplit : ∀ f : Fin n → ℤ, (∀ j : Fin n, j ≠ i → i.val + 1 ≠ j.val → j.val + 1 ≠ i.val → f j = 0) →
      ∑ j : Fin n, f j = f i + (if h : 0 < i.val then f ⟨i.val - 1, by omega⟩ else 0) +
        (if h : i.val + 1 < n then f ⟨i.val + 1, h⟩ else 0) := by
    intro f hf
    let S : Finset (Fin n) := Finset.univ.filter fun j => j = i ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val
    rw [← Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hj
      exact hf j hj.1 hj.2.1 hj.2.2]
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
    rw [← Finset.add_sum_erase _ _ hiS]
    by_cases h1 : 0 < i.val
    · have hpS : (⟨i.val - 1, by omega⟩ : Fin n) ∈ S.erase i := by
        rw [Finset.mem_erase, Finset.mem_filter]
        exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _,
          Or.inr (Or.inr (by dsimp; omega))⟩
      rw [← Finset.add_sum_erase _ _ hpS]
      simp only [h1, ↓reduceDIte]
      by_cases h2 : i.val + 1 < n
      · have hrest : (S.erase i).erase ⟨i.val - 1, by omega⟩ = {⟨i.val + 1, h2⟩} := by
          ext j; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton, S]
          constructor
          · rintro ⟨hjp, hji, h | h | h⟩
            · exact absurd h hji
            · exact Fin.ext (by dsimp; omega)
            · exact absurd (Fin.ext (by dsimp; omega)) hjp
          · rintro rfl
            exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
              fun h => by have := congrArg Fin.val h; dsimp at this; omega, Or.inr (Or.inl rfl)⟩
        rw [hrest, Finset.sum_singleton]; simp only [h2, ↓reduceDIte]; ring
      · have hrest : (S.erase i).erase ⟨i.val - 1, by omega⟩ = ∅ := by
          ext j; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false, S]
          rintro ⟨hjp, hji, h | h | h⟩
          · exact hji h
          · omega
          · exact hjp (Fin.ext (by dsimp; omega))
        rw [hrest, Finset.sum_empty]; simp only [h2, ↓reduceDIte]; ring
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : i.val + 1 < n
      · have hrest : S.erase i = {⟨i.val + 1, h2⟩} := by
          ext j; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton, S]
          constructor
          · rintro ⟨hji, h | h | h⟩
            · exact absurd h hji
            · exact Fin.ext (by dsimp; omega)
            · omega
          · rintro rfl
            exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Or.inr (Or.inl rfl)⟩
        rw [hrest, Finset.sum_singleton]; simp only [h2, ↓reduceDIte]; ring
      · have hrest : S.erase i = ∅ := by
          ext j; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false, S]
          rintro ⟨hji, h | h | h⟩
          · exact hji h
          · omega
          · omega
        rw [hrest, Finset.sum_empty]; simp only [h2, ↓reduceDIte]; ring
  rw [hsplit _ (fun j h1 h2 h3 => by simp [h1.symm, h2, h3])]
  simp only [↓reduceIte]
  by_cases h1 : 0 < i.val <;> by_cases h2 : i.val + 1 < n
  · have hne1 : i ≠ ⟨i.val - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    have hne2 : i ≠ ⟨i.val + 1, h2⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    simp only [h1, h2, ↓reduceDIte, hne1, hne2, ↓reduceIte, true_or]
    have hprev : i.val - 1 + 1 = i.val := by omega
    simp only [hprev, or_true, ↓reduceIte]; ring
  · have hne1 : i ≠ ⟨i.val - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    simp only [h1, h2, ↓reduceDIte, hne1, ↓reduceIte]
    have hprev : i.val - 1 + 1 = i.val := by omega
    simp only [hprev, or_true, ↓reduceIte]; ring
  · have hne2 : i ≠ ⟨i.val + 1, h2⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    simp only [h1, h2, ↓reduceDIte, hne2, ↓reduceIte, true_or]; ring
  · simp only [h1, h2, ↓reduceDIte]; ring

/-- Helper: evaluate a row sum of `CartanMatrix.B n` (`n ≥ 2`) relative to `CartanMatrix.A n`. -/
private lemma cartanB_mulVec_apply {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ℤ) (i : Fin n) :
    (CartanMatrix.B n *ᵥ v) i =
      (CartanMatrix.A n *ᵥ v) i - (if i.val = n - 2 then v ⟨n - 1, by omega⟩ else 0) := by
  have hdiff : ∀ j : Fin n, CartanMatrix.B n i j - CartanMatrix.A n i j =
      if i.val = n - 2 ∧ j = ⟨n - 1, by omega⟩ then -1 else 0 := by
    intro j
    simp only [CartanMatrix.B, CartanMatrix.A, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      have : ¬ (i.val = n - 2 ∧ i = ⟨n - 1, by omega⟩) := fun ⟨h1, h2⟩ => by
        have := congrArg Fin.val h2; dsimp at this; omega
      simp [this]
    · simp only [hij, ↓reduceIte]
      by_cases h1 : i.val + 1 = j.val
      · simp only [h1, ↓reduceIte, true_or]
        by_cases hj : j.val = n - 1
        · have hcond : i.val = n - 2 ∧ j = ⟨n - 1, by omega⟩ := ⟨by omega, Fin.ext hj⟩
          simp [hcond]
        · have hcond : ¬ (i.val = n - 2 ∧ j = ⟨n - 1, by omega⟩) := fun ⟨_, h⟩ =>
            hj (congrArg Fin.val h)
          simp [hj, hcond]
      · have hcond : ¬ (i.val = n - 2 ∧ j = ⟨n - 1, by omega⟩) := fun ⟨h2, h3⟩ =>
          h1 (by have := congrArg Fin.val h3; dsimp at this; omega)
        simp only [h1, false_or, ↓reduceIte, hcond]
        split_ifs <;> ring
  have hsum : (CartanMatrix.B n *ᵥ v) i - (CartanMatrix.A n *ᵥ v) i =
      ∑ j : Fin n, (CartanMatrix.B n i j - CartanMatrix.A n i j) * v j := by
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, sub_mul]
  have hrhs : ∑ j : Fin n, (CartanMatrix.B n i j - CartanMatrix.A n i j) * v j =
      -(if i.val = n - 2 then v ⟨n - 1, by omega⟩ else 0) := by
    simp_rw [hdiff]
    by_cases hi : i.val = n - 2
    · simp only [hi, true_and, ↓reduceIte]
      rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [hi]
  linarith

/-- Helper: evaluate a row sum of `CartanMatrix.C n` (`n ≥ 2`) relative to `CartanMatrix.A n`. -/
private lemma cartanC_mulVec_apply {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ℤ) (i : Fin n) :
    (CartanMatrix.C n *ᵥ v) i =
      (CartanMatrix.A n *ᵥ v) i - (if i.val = n - 1 then v ⟨n - 2, by omega⟩ else 0) := by
  have hdiff : ∀ j : Fin n, CartanMatrix.C n i j - CartanMatrix.A n i j =
      if i.val = n - 1 ∧ j = ⟨n - 2, by omega⟩ then -1 else 0 := by
    intro j
    simp only [CartanMatrix.C, CartanMatrix.A, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      have : ¬ (i.val = n - 1 ∧ i = ⟨n - 2, by omega⟩) := fun ⟨h1, h2⟩ => by
        have := congrArg Fin.val h2; dsimp at this; omega
      simp [this]
    · simp only [hij, ↓reduceIte]
      by_cases h1 : i.val + 1 = j.val
      · have hcond : ¬ (i.val = n - 1 ∧ j = ⟨n - 2, by omega⟩) := fun ⟨h2, _⟩ => by omega
        simp [h1, hcond]
      · simp only [h1, false_or, ↓reduceIte]
        by_cases h2 : j.val + 1 = i.val
        · simp only [h2, ↓reduceIte]
          by_cases hi : i.val = n - 1
          · have hcond : i.val = n - 1 ∧ j = ⟨n - 2, by omega⟩ := ⟨hi, Fin.ext (by dsimp; omega)⟩
            simp [hi, hcond]
          · simp [hi]
        · have hcond : ¬ (i.val = n - 1 ∧ j = ⟨n - 2, by omega⟩) := fun ⟨h3, h4⟩ =>
            h2 (by have := congrArg Fin.val h4; dsimp at this; omega)
          simp [h2, hcond]
  have hsum : (CartanMatrix.C n *ᵥ v) i - (CartanMatrix.A n *ᵥ v) i =
      ∑ j : Fin n, (CartanMatrix.C n i j - CartanMatrix.A n i j) * v j := by
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, sub_mul]
  have hrhs : ∑ j : Fin n, (CartanMatrix.C n i j - CartanMatrix.A n i j) * v j =
      -(if i.val = n - 1 then v ⟨n - 2, by omega⟩ else 0) := by
    simp_rw [hdiff]
    by_cases hi : i.val = n - 1
    · simp only [hi, true_and, ↓reduceIte]
      rw [Finset.sum_eq_single (⟨n - 2, by omega⟩ : Fin n)]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [hi]
  linarith

/-- Helper: evaluate a row sum of `CartanMatrix.D n` (`n ≥ 4`) relative to `CartanMatrix.A n`. -/
private lemma cartanD_mulVec_apply {n : ℕ} (hn : 4 ≤ n) (v : Fin n → ℤ) (i : Fin n) :
    (CartanMatrix.D n *ᵥ v) i =
      (CartanMatrix.A n *ᵥ v) i +
        (if i.val = n - 2 then v ⟨n - 1, by omega⟩ else 0) +
        (if i.val = n - 1 then v ⟨n - 2, by omega⟩ else 0) -
        (if i.val = n - 3 then v ⟨n - 1, by omega⟩ else 0) -
        (if i.val = n - 1 then v ⟨n - 3, by omega⟩ else 0) := by
  have hi := i.isLt
  have hnotle2 : ¬ n ≤ 2 := by omega
  have hsum : (CartanMatrix.D n *ᵥ v) i - (CartanMatrix.A n *ᵥ v) i =
      ∑ j : Fin n, (CartanMatrix.D n i j - CartanMatrix.A n i j) * v j := by
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, sub_mul]
  have hentry : ∀ j : Fin n,
      (¬ (i.val = n - 2 ∧ j.val = n - 1)) →
      (¬ (i.val = n - 1 ∧ j.val = n - 2)) →
      (¬ (i.val = n - 3 ∧ j.val = n - 1)) →
      (¬ (i.val = n - 1 ∧ j.val = n - 3)) →
      CartanMatrix.D n i j = CartanMatrix.A n i j := by
    intro j h1 h2 h3 h4
    have hj := j.isLt
    simp only [CartanMatrix.D, CartanMatrix.A, Matrix.of_apply, hnotle2, ↓reduceIte]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte]
      by_cases hA : i.val + 1 = j.val ∨ j.val + 1 = i.val
      · simp only [hA, ↓reduceIte]
        rcases hA with ha | ha
        · by_cases hlt : j.val + 2 < n
          · have hd1 : i.val + 1 = j.val ∧ j.val + 2 < n := ⟨ha, hlt⟩
            simp only [hd1, and_self, ↓reduceIte]
          · have hd1 : ¬ (i.val + 1 = j.val ∧ j.val + 2 < n) := by omega
            have hd2 : ¬ (j.val + 1 = i.val ∧ i.val + 2 < n) := by omega
            have hd3 : i.val + 3 = n ∧ (j.val + 2 = n ∨ j.val + 1 = n) := ⟨by omega, Or.inl (by omega)⟩
            simp only [hd1, hd2, hd3, and_self, ↓reduceIte]
        · by_cases hlt : i.val + 2 < n
          · have hd1 : ¬ (i.val + 1 = j.val ∧ j.val + 2 < n) := by omega
            have hd2 : j.val + 1 = i.val ∧ i.val + 2 < n := ⟨ha, hlt⟩
            simp only [hd1, hd2, and_self, ↓reduceIte]
          · have hd1 : ¬ (i.val + 1 = j.val ∧ j.val + 2 < n) := by omega
            have hd2 : ¬ (j.val + 1 = i.val ∧ i.val + 2 < n) := by omega
            have hd3 : ¬ (i.val + 3 = n ∧ (j.val + 2 = n ∨ j.val + 1 = n)) := by omega
            have hd4 : j.val + 3 = n ∧ (i.val + 2 = n ∨ i.val + 1 = n) := ⟨by omega, Or.inl (by omega)⟩
            simp only [hd1, hd2, hd3, hd4, and_self, ↓reduceIte]
      · simp only [hA, ↓reduceIte]
        have hd1 : ¬ (i.val + 1 = j.val ∧ j.val + 2 < n) := by omega
        have hd2 : ¬ (j.val + 1 = i.val ∧ i.val + 2 < n) := by omega
        have hd3 : ¬ (i.val + 3 = n ∧ (j.val + 2 = n ∨ j.val + 1 = n)) := by
          rintro ⟨h3a, h3b | h3b⟩
          · exact hA (Or.inl (by omega))
          · exact h3 ⟨by omega, by omega⟩
        have hd4 : ¬ (j.val + 3 = n ∧ (i.val + 2 = n ∨ i.val + 1 = n)) := by
          rintro ⟨h4a, h4b | h4b⟩
          · exact hA (Or.inr (by omega))
          · exact h4 ⟨by omega, by omega⟩
        simp only [hd1, hd2, hd3, hd4, ↓reduceIte]
  by_cases hi3 : i.val = n - 3
  · have hne2 : i.val ≠ n - 2 := by omega
    have hne1 : i.val ≠ n - 1 := by omega
    have hiff3 : (i.val = n - 3) ↔ True := iff_true_intro hi3
    simp only [hne2, hne1, hiff3, ↓reduceIte, add_zero, sub_zero]
    have hD1 : CartanMatrix.D n i ⟨n - 1, by omega⟩ - CartanMatrix.A n i ⟨n - 1, by omega⟩ = -1 := by
      have hij : i ≠ ⟨n - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hd1 : ¬ (i.val + 1 = n - 1 ∧ n - 1 + 2 < n) := by omega
      have hd2 : ¬ (n - 1 + 1 = i.val ∧ i.val + 2 < n) := by omega
      have hd3 : i.val + 3 = n ∧ (n - 1 + 2 = n ∨ n - 1 + 1 = n) := ⟨by omega, Or.inr (by omega)⟩
      have ha : ¬ (i.val + 1 = n - 1 ∨ n - 1 + 1 = i.val) := by omega
      simp only [CartanMatrix.D, CartanMatrix.A, Matrix.of_apply, hnotle2, hij,
        hd1, hd2, hd3, ha, and_self, ↓reduceIte]; ring
    have hrhs : ∑ j : Fin n, (CartanMatrix.D n i j - CartanMatrix.A n i j) * v j =
        -v ⟨n - 1, by omega⟩ := by
      rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
      · rw [hD1]; ring
      · intro j _ hj
        have hjn1 : j.val ≠ n - 1 := fun h => hj (Fin.ext h)
        rw [hentry j (by omega) (by omega) (by omega) (by omega), sub_self, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    linarith
  · by_cases hi2 : i.val = n - 2
    · have hne1 : i.val ≠ n - 1 := by omega
      have hiff2 : (i.val = n - 2) ↔ True := iff_true_intro hi2
      simp only [hiff2, hne1, hi3, ↓reduceIte, add_zero, sub_zero]
      have hD1 : CartanMatrix.D n i ⟨n - 1, by omega⟩ - CartanMatrix.A n i ⟨n - 1, by omega⟩ = 1 := by
        have hij : i ≠ ⟨n - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have hd1 : ¬ (i.val + 1 = n - 1 ∧ n - 1 + 2 < n) := by omega
        have hd2 : ¬ (n - 1 + 1 = i.val ∧ i.val + 2 < n) := by omega
        have hd3 : ¬ (i.val + 3 = n ∧ (n - 1 + 2 = n ∨ n - 1 + 1 = n)) := by omega
        have hd4 : ¬ (n - 1 + 3 = n ∧ (i.val + 2 = n ∨ i.val + 1 = n)) := by omega
        have ha : i.val + 1 = n - 1 ∨ n - 1 + 1 = i.val := Or.inl (by omega)
        simp only [CartanMatrix.D, CartanMatrix.A, Matrix.of_apply, hnotle2, hij,
          hd1, hd2, hd3, hd4, ha, ↓reduceIte]; ring
      have hrhs : ∑ j : Fin n, (CartanMatrix.D n i j - CartanMatrix.A n i j) * v j =
          v ⟨n - 1, by omega⟩ := by
        rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
        · rw [hD1]; ring
        · intro j _ hj
          have hjn1 : j.val ≠ n - 1 := fun h => hj (Fin.ext h)
          rw [hentry j (by omega) (by omega) (by omega) (by omega), sub_self, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      linarith
    · by_cases hi1 : i.val = n - 1
      · have hiff1 : (i.val = n - 1) ↔ True := iff_true_intro hi1
        simp only [hi2, hiff1, hi3, ↓reduceIte, add_zero, sub_zero]
        have hD2 : CartanMatrix.D n i ⟨n - 2, by omega⟩ - CartanMatrix.A n i ⟨n - 2, by omega⟩ = 1 := by
          have hij : i ≠ ⟨n - 2, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hd1 : ¬ (i.val + 1 = n - 2 ∧ n - 2 + 2 < n) := by omega
          have hd2 : ¬ (n - 2 + 1 = i.val ∧ i.val + 2 < n) := by omega
          have hd3 : ¬ (i.val + 3 = n ∧ (n - 2 + 2 = n ∨ n - 2 + 1 = n)) := by omega
          have hd4 : ¬ (n - 2 + 3 = n ∧ (i.val + 2 = n ∨ i.val + 1 = n)) := by omega
          have ha : i.val + 1 = n - 2 ∨ n - 2 + 1 = i.val := Or.inr (by omega)
          simp only [CartanMatrix.D, CartanMatrix.A, Matrix.of_apply, hnotle2, hij,
            hd1, hd2, hd3, hd4, ha, ↓reduceIte]; ring
        have hD3 : CartanMatrix.D n i ⟨n - 3, by omega⟩ - CartanMatrix.A n i ⟨n - 3, by omega⟩ = -1 := by
          have hij : i ≠ ⟨n - 3, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hd1 : ¬ (i.val + 1 = n - 3 ∧ n - 3 + 2 < n) := by omega
          have hd2 : ¬ (n - 3 + 1 = i.val ∧ i.val + 2 < n) := by omega
          have hd3 : ¬ (i.val + 3 = n ∧ (n - 3 + 2 = n ∨ n - 3 + 1 = n)) := by omega
          have hd4 : n - 3 + 3 = n ∧ (i.val + 2 = n ∨ i.val + 1 = n) := ⟨by omega, Or.inr (by omega)⟩
          have ha : ¬ (i.val + 1 = n - 3 ∨ n - 3 + 1 = i.val) := by omega
          simp only [CartanMatrix.D, CartanMatrix.A, Matrix.of_apply, hnotle2, hij,
            hd1, hd2, hd3, hd4, ha, and_self, ↓reduceIte]; ring
        have hne23 : (⟨n - 2, by omega⟩ : Fin n) ≠ ⟨n - 3, by omega⟩ :=
          fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have hrhs : ∑ j : Fin n, (CartanMatrix.D n i j - CartanMatrix.A n i j) * v j =
            v ⟨n - 2, by omega⟩ - v ⟨n - 3, by omega⟩ := by
          rw [← Finset.sum_subset (Finset.subset_univ ({⟨n - 2, by omega⟩, ⟨n - 3, by omega⟩} : Finset (Fin n)))]
          · rw [Finset.sum_pair hne23, hD2, hD3]; ring
          · intro j _ hj
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
            have hjn2 : j.val ≠ n - 2 := fun h => hj.1 (Fin.ext h)
            have hjn3 : j.val ≠ n - 3 := fun h => hj.2 (Fin.ext h)
            rw [hentry j (by omega) (by omega) (by omega) (by omega), sub_self, zero_mul]
        linarith
      · simp only [hi2, hi1, hi3, ↓reduceIte, add_zero, sub_zero]
        have hrhs : ∑ j : Fin n, (CartanMatrix.D n i j - CartanMatrix.A n i j) * v j = 0 :=
          Finset.sum_eq_zero fun j _ => by
            rw [hentry j (by omega) (by omega) (by omega) (by omega), sub_self, zero_mul]
        linarith

set_option maxHeartbeats 400000 in
/-- **Unique characterization of highest coroot (and highest root) coefficients**: for any
canonical simple Dynkin type `t`, if `m' : Fin t.rank → ℕ` has positive entries, is dominant for
`t.cartanMatrix` (`0 ≤ (C *ᵥ m') i`), and has squared length `2` under the symmetrized Cartan form
`diagonal t.dualSymmetrizer * t.cartanMatrix`, then `m' = t.highestCorootCoeff` (and therefore
`fun i => t.dualSymmetrizer i * m' i = t.highestRootCoeff`). -/
theorem eq_highestCorootCoeff_of_dominant {t : SimpleDynkinType} (ht : t.IsCanonical)
    (m' : Fin t.rank → ℕ) (hpos : ∀ i, 0 < m' i)
    (hdom : ∀ i, 0 ≤ (t.cartanMatrix *ᵥ fun j => (m' j : ℤ)) i)
    (hnorm : (fun i => (m' i : ℤ)) ⬝ᵥ
      (diagonal (fun i => (t.dualSymmetrizer i : ℤ)) * t.cartanMatrix) *ᵥ
        (fun i => (m' i : ℤ)) = 2) :
    m' = t.highestCorootCoeff := by
  -- Reduce to verifying `c ⬝ᵥ Q *ᵥ c = 2` and `2 ≤ u ⬝ᵥ Q *ᵥ c` for the concrete rank!
  suffices hpair :
      (fun i => (t.highestCorootCoeff i : ℤ)) ⬝ᵥ
        (diagonal (fun i => (t.dualSymmetrizer i : ℤ)) * t.cartanMatrix) *ᵥ
          (fun i => (t.highestCorootCoeff i : ℤ)) = 2 ∧
      2 ≤ (fun i => (m' i : ℤ)) ⬝ᵥ
        (diagonal (fun i => (t.dualSymmetrizer i : ℤ)) * t.cartanMatrix) *ᵥ
          (fun i => (t.highestCorootCoeff i : ℤ)) by
    let Q : Matrix (Fin t.rank) (Fin t.rank) ℤ :=
      diagonal (fun i => (t.dualSymmetrizer i : ℤ)) * t.cartanMatrix
    let u : Fin t.rank → ℤ := fun i => (m' i : ℤ)
    let c : Fin t.rank → ℤ := fun i => (t.highestCorootCoeff i : ℤ)
    have hQ_symm : ∀ i j, Q i j = Q j i := fun i j => by
      simp only [Q, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      exact dualSymmetrizer_mul_cartanMatrix_symm ht i j
    have hQ_posDef : ∀ x : Fin t.rank → ℤ, x ≠ 0 → 0 < x ⬝ᵥ Q *ᵥ x := by
      have : Nonempty (Fin t.rank) := ⟨⟨0, by cases t <;> dsimp [IsCanonical, rank] at ht ⊢ <;> omega⟩⟩
      exact posDef_of_symmetrizer (isFiniteCartan_cartanMatrix t)
        (isIndecomposable_cartanMatrix ht)
        (fun i => Nat.cast_pos.mpr (dualSymmetrizer_pos t i))
        (dualSymmetrizer_mul_cartanMatrix_symm ht)
    have hdiff_eq : (u - c) ⬝ᵥ Q *ᵥ (u - c) =
        u ⬝ᵥ Q *ᵥ u + c ⬝ᵥ Q *ᵥ c - 2 * (u ⬝ᵥ Q *ᵥ c) := by
      have hsym : c ⬝ᵥ Q *ᵥ u = u ⬝ᵥ Q *ᵥ c := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hQ_symm j i]; ring
      simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, hsym]
      ring
    have hnonpos : (u - c) ⬝ᵥ Q *ᵥ (u - c) ≤ 0 := by linarith [hnorm, hpair.1, hpair.2]
    have hzero : u - c = 0 := by
      by_contra hne
      linarith [hQ_posDef (u - c) hne]
    funext i
    have hi : u i = c i := sub_eq_zero.mp (congrFun hzero i)
    exact Int.ofNat.inj hi
  have hQ_mulVec_gen : ∀ {r : ℕ} (e : Fin r → ℤ) (M : Matrix (Fin r) (Fin r) ℤ)
      (v : Fin r → ℤ) (i : Fin r), ((diagonal e * M) *ᵥ v) i = e i * (M *ᵥ v) i := by
    intro r e M v i
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum, mul_assoc]
  -- Case-split on `t` BEFORE introducing `m', hpos, hdom` so `Fin t.rank` reduces cleanly!
  clear hnorm
  revert m' hpos hdom
  cases t with
  | A n =>
    dsimp only [IsCanonical, rank] at ht ⊢
    intro m' hpos _
    let u : Fin n → ℤ := fun i => (m' i : ℤ)
    let c : Fin n → ℤ := fun _ => 1
    let Q : Matrix (Fin n) (Fin n) ℤ := diagonal (fun _ => 1) * CartanMatrix.A n
    change c ⬝ᵥ Q *ᵥ c = 2 ∧ 2 ≤ u ⬝ᵥ Q *ᵥ c
    have hQc : ∀ i : Fin n, (Q *ᵥ c) i =
        (if i.val = 0 then 1 else 0) + (if i.val = n - 1 then 1 else 0) := fun i => by
      rw [hQ_mulVec_gen, one_mul, cartanA_mulVec_apply]
      dsimp only [c]; split_ifs <;> omega
    have hdot : ∀ v : Fin n → ℤ, v ⬝ᵥ Q *ᵥ c =
        v ⟨0, by omega⟩ + v ⟨n - 1, by omega⟩ := fun v => by
      simp only [dotProduct, hQc, mul_add, Finset.sum_add_distrib]
      have h0 : ∑ i : Fin n, v i * (if i.val = 0 then (1 : ℤ) else 0) = v ⟨0, by omega⟩ := by
        rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)]
        · simp
        · intro i _ hi; have : i.val ≠ 0 := fun h => hi (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h1 : ∑ i : Fin n, v i * (if i.val = n - 1 then (1 : ℤ) else 0) = v ⟨n - 1, by omega⟩ := by
        rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
        · simp
        · intro i _ hi; have : i.val ≠ n - 1 := fun h => hi (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h0, h1]
    rw [hdot c, hdot u]
    have hu : ∀ j : Fin n, 1 ≤ u j := fun j => by have := hpos j; dsimp [u]; omega
    exact ⟨by simp [c], by linarith [hu ⟨0, by omega⟩, hu ⟨n - 1, by omega⟩]⟩
  | B n =>
    dsimp only [IsCanonical, rank] at ht ⊢
    intro m' hpos hdom
    let u : Fin n → ℤ := fun i => (m' i : ℤ)
    have hu : ∀ j : Fin n, 1 ≤ u j := fun j => by have := hpos j; dsimp [u]; omega
    let c : Fin n → ℤ := fun i => if i.val = 0 then 1 else if i.val = n - 1 then 1 else 2
    let e : Fin n → ℤ := fun i => if i.val = n - 1 then 2 else 1
    let Q : Matrix (Fin n) (Fin n) ℤ := diagonal e * CartanMatrix.B n
    have hc_eq : (fun i : Fin n => ((B n).highestCorootCoeff i : ℤ)) = c := by
      funext i; dsimp only [highestCorootCoeff, c]; split_ifs <;> first | rfl | (exfalso; omega)
    have he_eq : (fun i : Fin n => ((B n).dualSymmetrizer i : ℤ)) = e := by
      funext i; dsimp [dualSymmetrizer, e]; split_ifs <;> rfl
    change (fun i : Fin n => ((B n).highestCorootCoeff i : ℤ)) ⬝ᵥ
        (diagonal (fun i : Fin n => ((B n).dualSymmetrizer i : ℤ)) * CartanMatrix.B n) *ᵥ
          (fun i : Fin n => ((B n).highestCorootCoeff i : ℤ)) = 2 ∧
      2 ≤ u ⬝ᵥ (diagonal (fun i : Fin n => ((B n).dualSymmetrizer i : ℤ)) * CartanMatrix.B n) *ᵥ
        (fun i : Fin n => ((B n).highestCorootCoeff i : ℤ))
    rw [hc_eq, he_eq]
    change c ⬝ᵥ Q *ᵥ c = 2 ∧ 2 ≤ u ⬝ᵥ Q *ᵥ c
    by_cases hn2 : n = 2
    · subst hn2
      have hQc : ∀ i : Fin 2, (Q *ᵥ c) i = if i.val = 1 then 2 else 0 := fun i => by
        rw [hQ_mulVec_gen]
        fin_cases i <;> decide
      have hdot : ∀ v : Fin 2 → ℤ, v ⬝ᵥ Q *ᵥ c = 2 * v ⟨1, by omega⟩ := fun v => by
        simp only [dotProduct, hQc, Fin.sum_univ_two]; norm_num; ring
      rw [hdot c, hdot u]
      exact ⟨by decide, by linarith [hu ⟨1, by omega⟩]⟩
    · have hn3 : 3 ≤ n := by omega
      have hQc : ∀ i : Fin n, (Q *ᵥ c) i = if i.val = 1 then 1 else 0 := fun i => by
        have hi := i.isLt
        rw [hQ_mulVec_gen, cartanB_mulVec_apply ht, cartanA_mulVec_apply]
        have hcn1 : c ⟨n - 1, by omega⟩ = 1 := by
          have h0 : n - 1 ≠ 0 := by omega
          simp only [c, h0, ↓reduceIte]
        by_cases hi0 : i.val = 0
        · have hne1 : i.val ≠ 1 := by omega
          have hne2 : i.val ≠ n - 2 := by omega
          have hlt : ¬ 0 < i.val := by omega
          have hgt : i.val + 1 < n := by omega
          have hei : e i = 1 := by
            have h : i.val ≠ n - 1 := by omega
            simp only [e, h, ↓reduceIte]
          have hci : c i = 1 := by simp only [c, hi0, ↓reduceIte]
          have hcp : c ⟨i.val + 1, hgt⟩ = 2 := by
            have h1 : i.val + 1 ≠ 0 := by omega
            have h2 : i.val + 1 ≠ n - 1 := by omega
            simp only [c, h1, h2, ↓reduceIte]
          simp only [hlt, hgt, hne2, hne1, ↓reduceDIte, ↓reduceIte]
          rw [hei, hci, hcp]; ring
        · by_cases hin1 : i.val = n - 1
          · have hne1 : i.val ≠ 1 := by omega
            have hne2 : i.val ≠ n - 2 := by omega
            have hlt : 0 < i.val := by omega
            have hgt : ¬ i.val + 1 < n := by omega
            have hei : e i = 2 := by simp only [e, hin1, ↓reduceIte]
            have hci : c i = 1 := by simp only [c, hin1, ↓reduceIte, ite_self]
            have hcm : c ⟨i.val - 1, by omega⟩ = 2 := by
              have h1 : i.val - 1 ≠ 0 := by omega
              have h2 : i.val - 1 ≠ n - 1 := by omega
              simp only [c, h1, h2, ↓reduceIte]
            simp only [hlt, hgt, hne2, hne1, ↓reduceDIte, ↓reduceIte]
            rw [hei, hci, hcm]; ring
          · by_cases hin2 : i.val = n - 2
            · have hlt : 0 < i.val := by omega
              have hgt : i.val + 1 < n := by omega
              have hei : e i = 1 := by simp only [e, hin1, ↓reduceIte]
              have hci : c i = 2 := by simp only [c, hi0, hin1, ↓reduceIte]
              have hcp : c ⟨i.val + 1, hgt⟩ = 1 := by
                have h2 : i.val + 1 = n - 1 := by omega
                simp only [c, h2, ↓reduceIte, ite_self]
              have hiff2 : (i.val = n - 2) ↔ True := iff_true_intro hin2
              simp only [hlt, hgt, hiff2, ↓reduceDIte, ↓reduceIte]
              rw [hei, hci, hcp, hcn1]
              by_cases hi1 : i.val = 1
              · have hcm : c ⟨i.val - 1, by omega⟩ = 1 := by
                  have h1 : i.val - 1 = 0 := by omega
                  simp only [c, h1, ↓reduceIte]
                have hiff1 : (i.val = 1) ↔ True := iff_true_intro hi1
                rw [hcm]; simp only [hiff1, ↓reduceIte]; ring
              · have hcm : c ⟨i.val - 1, by omega⟩ = 2 := by
                  have h1 : i.val - 1 ≠ 0 := by omega
                  have h2 : i.val - 1 ≠ n - 1 := by omega
                  simp only [c, h1, h2, ↓reduceIte]
                rw [hcm]; simp only [hi1, ↓reduceIte]; ring
            · have hlt : 0 < i.val := by omega
              have hgt : i.val + 1 < n := by omega
              have hei : e i = 1 := by simp only [e, hin1, ↓reduceIte]
              have hci : c i = 2 := by simp only [c, hi0, hin1, ↓reduceIte]
              have hcp : c ⟨i.val + 1, hgt⟩ = 2 := by
                have h1 : i.val + 1 ≠ 0 := by omega
                have h2 : i.val + 1 ≠ n - 1 := by omega
                simp only [c, h1, h2, ↓reduceIte]
              simp only [hlt, hgt, hin2, ↓reduceDIte, ↓reduceIte]
              rw [hei, hci, hcp]
              by_cases hi1 : i.val = 1
              · have hcm : c ⟨i.val - 1, by omega⟩ = 1 := by
                  have h1 : i.val - 1 = 0 := by omega
                  simp only [c, h1, ↓reduceIte]
                have hiff1 : (i.val = 1) ↔ True := iff_true_intro hi1
                rw [hcm]; simp only [hiff1, ↓reduceIte]; ring
              · have hcm : c ⟨i.val - 1, by omega⟩ = 2 := by
                  have h1 : i.val - 1 ≠ 0 := by omega
                  have h2 : i.val - 1 ≠ n - 1 := by omega
                  simp only [c, h1, h2, ↓reduceIte]
                rw [hcm]; simp only [hi1, ↓reduceIte]; ring
      have hdot : ∀ v : Fin n → ℤ, v ⬝ᵥ Q *ᵥ c = v ⟨1, by omega⟩ := fun v => by
        simp only [dotProduct, hQc]
        rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin n)]
        · simp
        · intro i _ hi; have : i.val ≠ 1 := fun h => hi (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hdot c, hdot u]
      refine ⟨?_, ?_⟩
      · have h1 : (1 : ℕ) ≠ 0 := by omega
        have h2 : (1 : ℕ) ≠ n - 1 := by omega
        simp only [c, h1, h2, ↓reduceIte]
      by_contra hlt
      have hu1 : u ⟨1, by omega⟩ = 1 := by linarith [hu ⟨1, by omega⟩]
      have hflat : ∀ k (hk1 : 1 ≤ k) (hk2 : k ≤ n - 2), u ⟨k, by omega⟩ = 1 := by
        intro k hk1 hk2
        induction k with
        | zero => omega
        | succ k ih =>
          by_cases hk0 : k = 0
          · subst hk0; exact hu1
          · have hprev : u ⟨k, by omega⟩ = 1 := ih (by omega) (by omega)
            have hdom_k : 0 ≤ (CartanMatrix.B n *ᵥ u) ⟨k, by omega⟩ := hdom ⟨k, by omega⟩
            rw [cartanB_mulVec_apply ht, cartanA_mulVec_apply] at hdom_k
            have hkn2 : k ≠ n - 2 := by omega
            have hkp : 0 < k := by omega
            have hks : k + 1 < n := by omega
            simp only [hkn2, hkp, hks, ↓reduceIte, ↓reduceDIte] at hdom_k
            have hpos_m1 := hu ⟨k - 1, by omega⟩
            have hpos_p1 := hu ⟨k + 1, by omega⟩
            omega
      have hu_n2 : u ⟨n - 2, by omega⟩ = 1 := hflat (n - 2) (by omega) le_rfl
      have hdom_n2 : 0 ≤ (CartanMatrix.B n *ᵥ u) ⟨n - 2, by omega⟩ := hdom ⟨n - 2, by omega⟩
      rw [cartanB_mulVec_apply ht, cartanA_mulVec_apply] at hdom_n2
      have hp1 : 0 < n - 2 := by omega
      have hp2 : n - 2 + 1 < n := by omega
      simp only [hp1, hp2, ↓reduceIte, ↓reduceDIte] at hdom_n2
      have hpos_m := hu ⟨n - 2 - 1, by omega⟩
      have hpos_last := hu ⟨n - 1, by omega⟩
      have heq_last : (⟨n - 2 + 1, hp2⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq_last] at hdom_n2
      omega
  | C n =>
    dsimp only [IsCanonical, rank] at ht ⊢
    intro m' hpos _
    let u : Fin n → ℤ := fun i => (m' i : ℤ)
    have hu : ∀ j : Fin n, 1 ≤ u j := fun j => by have := hpos j; dsimp [u]; omega
    let c : Fin n → ℤ := fun _ => 1
    let e : Fin n → ℤ := fun i => if i.val = n - 1 then 1 else 2
    let Q : Matrix (Fin n) (Fin n) ℤ := diagonal e * CartanMatrix.C n
    have he_eq : (fun i : Fin n => ((C n).dualSymmetrizer i : ℤ)) = e := by
      funext i; dsimp [dualSymmetrizer, e]; split_ifs <;> rfl
    change c ⬝ᵥ (diagonal (fun i : Fin n => ((C n).dualSymmetrizer i : ℤ)) * CartanMatrix.C n) *ᵥ c = 2 ∧
      2 ≤ u ⬝ᵥ (diagonal (fun i : Fin n => ((C n).dualSymmetrizer i : ℤ)) * CartanMatrix.C n) *ᵥ c
    rw [he_eq]
    change c ⬝ᵥ Q *ᵥ c = 2 ∧ 2 ≤ u ⬝ᵥ Q *ᵥ c
    have hQc : ∀ i : Fin n, (Q *ᵥ c) i = if i.val = 0 then 2 else 0 := fun i => by
      have hi := i.isLt
      rw [hQ_mulVec_gen, cartanC_mulVec_apply (by omega), cartanA_mulVec_apply]
      dsimp only [e, c]; split_ifs <;> omega
    have hdot : ∀ v : Fin n → ℤ, v ⬝ᵥ Q *ᵥ c = 2 * v ⟨0, by omega⟩ := fun v => by
      simp only [dotProduct, hQc]
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)]
      · simp; ring
      · intro i _ hi; have : i.val ≠ 0 := fun h => hi (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hdot c, hdot u]
    exact ⟨by simp [c], by linarith [hu ⟨0, by omega⟩]⟩
  | D n =>
    dsimp only [IsCanonical, rank] at ht ⊢
    intro m' hpos hdom
    let u : Fin n → ℤ := fun i => (m' i : ℤ)
    have hu : ∀ j : Fin n, 1 ≤ u j := fun j => by have := hpos j; dsimp [u]; omega
    let c : Fin n → ℤ := fun i => (if i.val = 0 ∨ i.val = n - 2 ∨ i.val = n - 1 then 1 else 2 : ℤ)
    let Q : Matrix (Fin n) (Fin n) ℤ := diagonal (fun _ => 1) * CartanMatrix.D n
    have hc_eq : (fun i : Fin n => ((D n).highestCorootCoeff i : ℤ)) = c := by
      funext i; dsimp [highestCorootCoeff, c]; split_ifs <;> rfl
    change (fun i : Fin n => ((D n).highestCorootCoeff i : ℤ)) ⬝ᵥ Q *ᵥ
        (fun i : Fin n => ((D n).highestCorootCoeff i : ℤ)) = 2 ∧
      2 ≤ u ⬝ᵥ Q *ᵥ (fun i : Fin n => ((D n).highestCorootCoeff i : ℤ))
    rw [hc_eq]
    have hQc : ∀ i : Fin n, (Q *ᵥ c) i = if i.val = 1 then 1 else 0 := fun i => by
      have hi := i.isLt
      rw [hQ_mulVec_gen, one_mul, cartanD_mulVec_apply ht, cartanA_mulVec_apply]
      have hn2 : c ⟨n - 2, by omega⟩ = 1 := by dsimp only [c]; simp
      have hn1 : c ⟨n - 1, by omega⟩ = 1 := by dsimp only [c]; simp
      have hn3 : c ⟨n - 3, by omega⟩ = 2 := by
        have h : ¬ (n - 3 = 0 ∨ n - 3 = n - 2 ∨ n - 3 = n - 1) := by omega
        dsimp only [c]; simp only [h, ↓reduceIte]
      by_cases hi0 : i.val = 0
      · have hne1 : i.val ≠ 1 := by omega
        have hne2 : i.val ≠ n - 2 := by omega
        have hne3 : i.val ≠ n - 1 := by omega
        have hne4 : i.val ≠ n - 3 := by omega
        have hlt : ¬ 0 < i.val := by omega
        have hgt : i.val + 1 < n := by omega
        have hci : c i = 1 := by
          have h : i.val = 0 ∨ i.val = n - 2 ∨ i.val = n - 1 := Or.inl hi0
          dsimp only [c]; simp only [h, ↓reduceIte]
        have hc1 : c ⟨i.val + 1, hgt⟩ = 2 := by
          have h : ¬ (i.val + 1 = 0 ∨ i.val + 1 = n - 2 ∨ i.val + 1 = n - 1) := by omega
          dsimp only [c]; simp only [h, ↓reduceIte]
        simp only [hlt, hgt, hne2, hne3, hne4, hne1, ↓reduceDIte, ↓reduceIte]
        rw [hci, hc1]; ring
      · by_cases hin1 : i.val = n - 1
        · have hne1 : i.val ≠ 1 := by omega
          have hne2 : i.val ≠ n - 2 := by omega
          have hne4 : i.val ≠ n - 3 := by omega
          have hlt : 0 < i.val := by omega
          have hgt : ¬ i.val + 1 < n := by omega
          have hci : c i = 1 := by
            have h : i.val = 0 ∨ i.val = n - 2 ∨ i.val = n - 1 := Or.inr (Or.inr hin1)
            dsimp only [c]; simp only [h, ↓reduceIte]
          have hcm : c ⟨i.val - 1, by omega⟩ = 1 := by
            have h : i.val - 1 = 0 ∨ i.val - 1 = n - 2 ∨ i.val - 1 = n - 1 := Or.inr (Or.inl (by omega))
            dsimp only [c]; simp only [h, ↓reduceIte]
          simp only [hlt, hgt, hne2, hne4, hne1, ↓reduceDIte, ↓reduceIte]
          rw [hci, hcm, hn2, hn3]
          simp only [hin1, ↓reduceIte]; ring
        · by_cases hin2 : i.val = n - 2
          · have hne1 : i.val ≠ 1 := by omega
            have hne3 : i.val ≠ n - 1 := by omega
            have hne4 : i.val ≠ n - 3 := by omega
            have hlt : 0 < i.val := by omega
            have hgt : i.val + 1 < n := by omega
            have hci : c i = 1 := by
              have h : i.val = 0 ∨ i.val = n - 2 ∨ i.val = n - 1 := Or.inr (Or.inl hin2)
              dsimp only [c]; simp only [h, ↓reduceIte]
            have hcm : c ⟨i.val - 1, by omega⟩ = 2 := by
              have h : ¬ (i.val - 1 = 0 ∨ i.val - 1 = n - 2 ∨ i.val - 1 = n - 1) := by omega
              dsimp only [c]; simp only [h, ↓reduceIte]
            have hcp : c ⟨i.val + 1, hgt⟩ = 1 := by
              have h : i.val + 1 = 0 ∨ i.val + 1 = n - 2 ∨ i.val + 1 = n - 1 := Or.inr (Or.inr (by omega))
              dsimp only [c]; simp only [h, ↓reduceIte]
            simp only [hlt, hgt, hne3, hne4, hne1, ↓reduceDIte, ↓reduceIte]
            rw [hci, hcm, hcp, hn1]
            simp only [hin2, ↓reduceIte]; ring
          · by_cases hin3 : i.val = n - 3
            · have hne2 : i.val ≠ n - 2 := by omega
              have hne3 : i.val ≠ n - 1 := by omega
              have hlt : 0 < i.val := by omega
              have hgt : i.val + 1 < n := by omega
              have hci : c i = 2 := by
                have h : ¬ (i.val = 0 ∨ i.val = n - 2 ∨ i.val = n - 1) := by omega
                dsimp only [c]; simp only [h, ↓reduceIte]
              have hcp : c ⟨i.val + 1, hgt⟩ = 1 := by
                have h : i.val + 1 = 0 ∨ i.val + 1 = n - 2 ∨ i.val + 1 = n - 1 := Or.inr (Or.inl (by omega))
                dsimp only [c]; simp only [h, ↓reduceIte]
              simp only [hlt, hgt, hne2, hne3, ↓reduceDIte, ↓reduceIte]
              rw [hci, hcp, hn1]
              by_cases hi1 : i.val = 1
              · have hcm : c ⟨i.val - 1, by omega⟩ = 1 := by
                  have h : i.val - 1 = 0 ∨ i.val - 1 = n - 2 ∨ i.val - 1 = n - 1 := Or.inl (by omega)
                  dsimp only [c]; simp only [h, ↓reduceIte]
                have hiff1 : (i.val = 1) ↔ True := iff_true_intro hi1
                have hiff3 : (i.val = n - 3) ↔ True := iff_true_intro hin3
                rw [hcm]; simp only [hiff1, hiff3, ↓reduceIte]; ring
              · have hcm : c ⟨i.val - 1, by omega⟩ = 2 := by
                  have h : ¬ (i.val - 1 = 0 ∨ i.val - 1 = n - 2 ∨ i.val - 1 = n - 1) := by omega
                  dsimp only [c]; simp only [h, ↓reduceIte]
                have hiff3 : (i.val = n - 3) ↔ True := iff_true_intro hin3
                rw [hcm]; simp only [hi1, hiff3, ↓reduceIte]; ring
            · have hlt : 0 < i.val := by omega
              have hgt : i.val + 1 < n := by omega
              have hci : c i = 2 := by
                have h : ¬ (i.val = 0 ∨ i.val = n - 2 ∨ i.val = n - 1) := by omega
                dsimp only [c]; simp only [h, ↓reduceIte]
              have hcp : c ⟨i.val + 1, hgt⟩ = 2 := by
                have h : ¬ (i.val + 1 = 0 ∨ i.val + 1 = n - 2 ∨ i.val + 1 = n - 1) := by omega
                dsimp only [c]; simp only [h, ↓reduceIte]
              simp only [hlt, hgt, hin2, hin1, hin3, ↓reduceDIte, ↓reduceIte]
              rw [hci, hcp]
              by_cases hi1 : i.val = 1
              · have hcm : c ⟨i.val - 1, by omega⟩ = 1 := by
                  have h : i.val - 1 = 0 ∨ i.val - 1 = n - 2 ∨ i.val - 1 = n - 1 := Or.inl (by omega)
                  dsimp only [c]; simp only [h, ↓reduceIte]
                rw [hcm]; simp only [hi1, ↓reduceIte]; ring
              · have hcm : c ⟨i.val - 1, by omega⟩ = 2 := by
                  have h : ¬ (i.val - 1 = 0 ∨ i.val - 1 = n - 2 ∨ i.val - 1 = n - 1) := by omega
                  dsimp only [c]; simp only [h, ↓reduceIte]
                rw [hcm]; simp only [hi1, ↓reduceIte]; ring
    have hdot : ∀ v : Fin n → ℤ, v ⬝ᵥ Q *ᵥ c = v ⟨1, by omega⟩ := fun v => by
      simp only [dotProduct, hQc]
      rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin n)]
      · simp
      · intro i _ hi; have : i.val ≠ 1 := fun h => hi (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hdot c, hdot u]
    refine ⟨?_, ?_⟩
    · have h : ¬ (1 = 0 ∨ 1 = n - 2 ∨ 1 = n - 1) := by omega
      dsimp only [c]; simp only [h, ↓reduceIte]
    by_contra hlt
    have hu1 : u ⟨1, by omega⟩ = 1 := by linarith [hu ⟨1, by omega⟩]
    have hflat : ∀ k (hk1 : 1 ≤ k) (hk2 : k ≤ n - 3), u ⟨k, by omega⟩ = 1 := by
      intro k hk1 hk2
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0; exact hu1
        · have hprev : u ⟨k, by omega⟩ = 1 := ih (by omega) (by omega)
          have hdom_k : 0 ≤ (CartanMatrix.D n *ᵥ u) ⟨k, by omega⟩ := hdom ⟨k, by omega⟩
          rw [cartanD_mulVec_apply ht, cartanA_mulVec_apply] at hdom_k
          have hk1' : 0 < k := by omega
          have hk2' : k + 1 < n := by omega
          have hkn3 : k ≠ n - 3 := by omega
          have hkn2 : k ≠ n - 2 := by omega
          have hkn1 : k ≠ n - 1 := by omega
          simp only [hk1', hk2', hkn3, hkn2, hkn1, ↓reduceIte, ↓reduceDIte] at hdom_k
          have hpos_m1 := hu ⟨k - 1, by omega⟩
          have hpos_p1 := hu ⟨k + 1, hk2'⟩
          omega
    have hu_n3 : u ⟨n - 3, by omega⟩ = 1 := hflat (n - 3) (by omega) le_rfl
    have hdom_n3 : 0 ≤ (CartanMatrix.D n *ᵥ u) ⟨n - 3, by omega⟩ := hdom ⟨n - 3, by omega⟩
    rw [cartanD_mulVec_apply ht, cartanA_mulVec_apply] at hdom_n3
    have hp1 : 0 < n - 3 := by omega
    have hp2 : n - 3 + 1 < n := by omega
    have hne2 : n - 3 ≠ n - 2 := by omega
    have hne1 : n - 3 ≠ n - 1 := by omega
    simp only [hp1, hp2, hne2, hne1, ↓reduceIte, ↓reduceDIte] at hdom_n3
    have hpos_m := hu ⟨n - 3 - 1, by omega⟩
    have hpos_n2 := hu ⟨n - 3 + 1, hp2⟩
    have hpos_n1 := hu ⟨n - 1, by omega⟩
    omega
  | G2 =>
    dsimp only [rank]
    intro m' hpos hdom
    have h0 : 0 ≤ (CartanMatrix.G₂ *ᵥ fun j : Fin 2 => (m' j : ℤ)) 0 := hdom 0
    have h1 : 0 ≤ (CartanMatrix.G₂ *ᵥ fun j : Fin 2 => (m' j : ℤ)) 1 := hdom 1
    simp only [CartanMatrix.G₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    have hp0 : 1 ≤ (m' 0 : ℤ) := by have := hpos 0; omega
    have hp1 : 1 ≤ (m' 1 : ℤ) := by have := hpos 1; omega
    have hQc : (fun i : Fin 2 => (m' i : ℤ)) ⬝ᵥ
        (diagonal (fun i : Fin 2 => (G2.dualSymmetrizer i : ℤ)) * CartanMatrix.G₂) *ᵥ
          (fun i : Fin 2 => (G2.highestCorootCoeff i : ℤ)) = (m' 0 : ℤ) := by
      simp only [dotProduct, dualSymmetrizer, highestCorootCoeff, CartanMatrix.G₂,
        Matrix.mulVec, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]
      norm_num
    refine ⟨by decide, ?_⟩
    change 2 ≤ (fun i : Fin 2 => (m' i : ℤ)) ⬝ᵥ
      (diagonal (fun i : Fin 2 => (G2.dualSymmetrizer i : ℤ)) * CartanMatrix.G₂) *ᵥ
        (fun i : Fin 2 => (G2.highestCorootCoeff i : ℤ))
    rw [hQc]; norm_num at h0 h1; omega
  | F4 =>
    dsimp only [rank]
    intro m' hpos hdom
    have h0 : 0 ≤ (CartanMatrix.F₄ *ᵥ fun j : Fin 4 => (m' j : ℤ)) 0 := hdom 0
    have h1 : 0 ≤ (CartanMatrix.F₄ *ᵥ fun j : Fin 4 => (m' j : ℤ)) 1 := hdom 1
    have h2 : 0 ≤ (CartanMatrix.F₄ *ᵥ fun j : Fin 4 => (m' j : ℤ)) 2 := hdom 2
    have h3 : 0 ≤ (CartanMatrix.F₄ *ᵥ fun j : Fin 4 => (m' j : ℤ)) 3 := hdom 3
    simp only [CartanMatrix.F₄, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0 h1 h2 h3
    have hp0 : 1 ≤ (m' 0 : ℤ) := by have := hpos 0; omega
    have hp1 : 1 ≤ (m' 1 : ℤ) := by have := hpos 1; omega
    have hp2 : 1 ≤ (m' 2 : ℤ) := by have := hpos 2; omega
    have hp3 : 1 ≤ (m' 3 : ℤ) := by have := hpos 3; omega
    have hQc : (fun i : Fin 4 => (m' i : ℤ)) ⬝ᵥ
        (diagonal (fun i : Fin 4 => (F4.dualSymmetrizer i : ℤ)) * CartanMatrix.F₄) *ᵥ
          (fun i : Fin 4 => (F4.highestCorootCoeff i : ℤ)) = (m' 0 : ℤ) := by
      simp only [dotProduct, dualSymmetrizer, highestCorootCoeff, CartanMatrix.F₄,
        Matrix.mulVec, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_four]
      norm_num
    refine ⟨by decide, ?_⟩
    change 2 ≤ (fun i : Fin 4 => (m' i : ℤ)) ⬝ᵥ
      (diagonal (fun i : Fin 4 => (F4.dualSymmetrizer i : ℤ)) * CartanMatrix.F₄) *ᵥ
        (fun i : Fin 4 => (F4.highestCorootCoeff i : ℤ))
    rw [hQc]; norm_num at h0 h1 h2 h3; omega
  | E6 =>
    dsimp only [rank]
    intro m' hpos hdom
    have h0 : 0 ≤ (CartanMatrix.E 6 *ᵥ fun j : Fin 6 => (m' j : ℤ)) 0 := hdom 0
    have h1 : 0 ≤ (CartanMatrix.E 6 *ᵥ fun j : Fin 6 => (m' j : ℤ)) 1 := hdom 1
    have h2 : 0 ≤ (CartanMatrix.E 6 *ᵥ fun j : Fin 6 => (m' j : ℤ)) 2 := hdom 2
    have h3 : 0 ≤ (CartanMatrix.E 6 *ᵥ fun j : Fin 6 => (m' j : ℤ)) 3 := hdom 3
    have h4 : 0 ≤ (CartanMatrix.E 6 *ᵥ fun j : Fin 6 => (m' j : ℤ)) 4 := hdom 4
    have h5 : 0 ≤ (CartanMatrix.E 6 *ᵥ fun j : Fin 6 => (m' j : ℤ)) 5 := hdom 5
    simp only [CartanMatrix.E, Matrix.of_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_six] at h0 h1 h2 h3 h4 h5
    have hp0 : 1 ≤ (m' 0 : ℤ) := by have := hpos 0; omega
    have hp1 : 1 ≤ (m' 1 : ℤ) := by have := hpos 1; omega
    have hp2 : 1 ≤ (m' 2 : ℤ) := by have := hpos 2; omega
    have hp3 : 1 ≤ (m' 3 : ℤ) := by have := hpos 3; omega
    have hp4 : 1 ≤ (m' 4 : ℤ) := by have := hpos 4; omega
    have hp5 : 1 ≤ (m' 5 : ℤ) := by have := hpos 5; omega
    have hQc : (fun i : Fin 6 => (m' i : ℤ)) ⬝ᵥ
        (diagonal (fun i : Fin 6 => (E6.dualSymmetrizer i : ℤ)) * CartanMatrix.E 6) *ᵥ
          (fun i : Fin 6 => (E6.highestCorootCoeff i : ℤ)) = (m' 1 : ℤ) := by
      simp only [dotProduct, dualSymmetrizer, highestCorootCoeff, CartanMatrix.E,
        Matrix.mulVec, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_six]
      norm_num
    refine ⟨by decide, ?_⟩
    change 2 ≤ (fun i : Fin 6 => (m' i : ℤ)) ⬝ᵥ
      (diagonal (fun i : Fin 6 => (E6.dualSymmetrizer i : ℤ)) * CartanMatrix.E 6) *ᵥ
        (fun i : Fin 6 => (E6.highestCorootCoeff i : ℤ))
    rw [hQc]; norm_num at h0 h1 h2 h3 h4 h5
    by_contra hlt
    have hm1 : (m' 1 : ℤ) = 1 := by omega
    have hm3 : (m' 3 : ℤ) = 2 := by omega
    have hm2 : 2 ≤ (m' 2 : ℤ) := by omega
    have hm4 : 2 ≤ (m' 4 : ℤ) := by omega
    omega
  | E7 =>
    dsimp only [rank]
    intro m' hpos hdom
    have h0 : 0 ≤ (CartanMatrix.E 7 *ᵥ fun j : Fin 7 => (m' j : ℤ)) 0 := hdom 0
    have h1 : 0 ≤ (CartanMatrix.E 7 *ᵥ fun j : Fin 7 => (m' j : ℤ)) 1 := hdom 1
    have h2 : 0 ≤ (CartanMatrix.E 7 *ᵥ fun j : Fin 7 => (m' j : ℤ)) 2 := hdom 2
    have h3 : 0 ≤ (CartanMatrix.E 7 *ᵥ fun j : Fin 7 => (m' j : ℤ)) 3 := hdom 3
    have h4 : 0 ≤ (CartanMatrix.E 7 *ᵥ fun j : Fin 7 => (m' j : ℤ)) 4 := hdom 4
    have h5 : 0 ≤ (CartanMatrix.E 7 *ᵥ fun j : Fin 7 => (m' j : ℤ)) 5 := hdom 5
    have h6 : 0 ≤ (CartanMatrix.E 7 *ᵥ fun j : Fin 7 => (m' j : ℤ)) 6 := hdom 6
    simp only [CartanMatrix.E, Matrix.of_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_seven] at h0 h1 h2 h3 h4 h5 h6
    have hp0 : 1 ≤ (m' 0 : ℤ) := by have := hpos 0; omega
    have hp1 : 1 ≤ (m' 1 : ℤ) := by have := hpos 1; omega
    have hp2 : 1 ≤ (m' 2 : ℤ) := by have := hpos 2; omega
    have hp3 : 1 ≤ (m' 3 : ℤ) := by have := hpos 3; omega
    have hp4 : 1 ≤ (m' 4 : ℤ) := by have := hpos 4; omega
    have hp5 : 1 ≤ (m' 5 : ℤ) := by have := hpos 5; omega
    have hp6 : 1 ≤ (m' 6 : ℤ) := by have := hpos 6; omega
    have hQc : (fun i : Fin 7 => (m' i : ℤ)) ⬝ᵥ
        (diagonal (fun i : Fin 7 => (E7.dualSymmetrizer i : ℤ)) * CartanMatrix.E 7) *ᵥ
          (fun i : Fin 7 => (E7.highestCorootCoeff i : ℤ)) = (m' 0 : ℤ) := by
      simp only [dotProduct, dualSymmetrizer, highestCorootCoeff, CartanMatrix.E,
        Matrix.mulVec, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_seven]
      norm_num
    refine ⟨by decide, ?_⟩
    change 2 ≤ (fun i : Fin 7 => (m' i : ℤ)) ⬝ᵥ
      (diagonal (fun i : Fin 7 => (E7.dualSymmetrizer i : ℤ)) * CartanMatrix.E 7) *ᵥ
        (fun i : Fin 7 => (E7.highestCorootCoeff i : ℤ))
    rw [hQc]; norm_num at h0 h1 h2 h3 h4 h5 h6; omega
  | E8 =>
    dsimp only [rank]
    intro m' hpos hdom
    have h0 : 0 ≤ (CartanMatrix.E 8 *ᵥ fun j : Fin 8 => (m' j : ℤ)) 0 := hdom 0
    have h1 : 0 ≤ (CartanMatrix.E 8 *ᵥ fun j : Fin 8 => (m' j : ℤ)) 1 := hdom 1
    have h2 : 0 ≤ (CartanMatrix.E 8 *ᵥ fun j : Fin 8 => (m' j : ℤ)) 2 := hdom 2
    have h3 : 0 ≤ (CartanMatrix.E 8 *ᵥ fun j : Fin 8 => (m' j : ℤ)) 3 := hdom 3
    have h4 : 0 ≤ (CartanMatrix.E 8 *ᵥ fun j : Fin 8 => (m' j : ℤ)) 4 := hdom 4
    have h5 : 0 ≤ (CartanMatrix.E 8 *ᵥ fun j : Fin 8 => (m' j : ℤ)) 5 := hdom 5
    have h6 : 0 ≤ (CartanMatrix.E 8 *ᵥ fun j : Fin 8 => (m' j : ℤ)) 6 := hdom 6
    have h7 : 0 ≤ (CartanMatrix.E 8 *ᵥ fun j : Fin 8 => (m' j : ℤ)) 7 := hdom 7
    simp only [CartanMatrix.E, Matrix.of_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_eight] at h0 h1 h2 h3 h4 h5 h6 h7
    have hp0 : 1 ≤ (m' 0 : ℤ) := by have := hpos 0; omega
    have hp1 : 1 ≤ (m' 1 : ℤ) := by have := hpos 1; omega
    have hp2 : 1 ≤ (m' 2 : ℤ) := by have := hpos 2; omega
    have hp3 : 1 ≤ (m' 3 : ℤ) := by have := hpos 3; omega
    have hp4 : 1 ≤ (m' 4 : ℤ) := by have := hpos 4; omega
    have hp5 : 1 ≤ (m' 5 : ℤ) := by have := hpos 5; omega
    have hp6 : 1 ≤ (m' 6 : ℤ) := by have := hpos 6; omega
    have hp7 : 1 ≤ (m' 7 : ℤ) := by have := hpos 7; omega
    have hQc : (fun i : Fin 8 => (m' i : ℤ)) ⬝ᵥ
        (diagonal (fun i : Fin 8 => (E8.dualSymmetrizer i : ℤ)) * CartanMatrix.E 8) *ᵥ
          (fun i : Fin 8 => (E8.highestCorootCoeff i : ℤ)) = (m' 7 : ℤ) := by
      have hvec : (diagonal (fun i : Fin 8 => (E8.dualSymmetrizer i : ℤ)) * CartanMatrix.E 8) *ᵥ
          (fun i : Fin 8 => (E8.highestCorootCoeff i : ℤ)) = ![0, 0, 0, 0, 0, 0, 0, 1] := by
        decide
      rw [hvec]; simp [dotProduct, Fin.sum_univ_eight]
    refine ⟨by decide, ?_⟩
    change 2 ≤ (fun i : Fin 8 => (m' i : ℤ)) ⬝ᵥ
      (diagonal (fun i : Fin 8 => (E8.dualSymmetrizer i : ℤ)) * CartanMatrix.E 8) *ᵥ
        (fun i : Fin 8 => (E8.highestCorootCoeff i : ℤ))
    rw [hQc]; norm_num at h0 h1 h2 h3 h4 h5 h6 h7
    by_contra hlt
    have hm7 : (m' 7 : ℤ) = 1 := by omega
    have hm3_le : (m' 3 : ℤ) ≤ 5 := by omega
    have hcases : (m' 3 : ℤ) = 1 ∨ (m' 3 : ℤ) = 2 ∨ (m' 3 : ℤ) = 3 ∨
        (m' 3 : ℤ) = 4 ∨ (m' 3 : ℤ) = 5 := by omega
    rcases hcases with h | h | h | h | h <;> omega

end SimpleDynkinType

end RootPairingAndPrimes

end GroupScheme
end AlgebraicGeometry
