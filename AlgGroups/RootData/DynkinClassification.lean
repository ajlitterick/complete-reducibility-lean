/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.RootData.DynkinUniqueness

/-!
# Classification of Indecomposable Finite-Type Cartan Matrices (Dynkin Classification)

We classify all nonempty indecomposable finite-type Cartan matrices `M : Matrix ι ι ℤ`
(`M.IsFiniteCartan` and `M.IsIndecomposable`) up to simultaneous permutation of rows and columns
(`Matrix.submatrix e e` / `Matrix.reindex e e`): every such matrix is equivalent to the Cartan
matrix of a unique canonical simple Dynkin type (`A_n` for `n ≥ 1`, `B_n` for `n ≥ 2`, `C_n` for
`n ≥ 3`, `D_n` for `n ≥ 4`, `G₂`, `F₄`, `E₆`, `E₇`, `E₈`).

The proof is in `DynkinFamilies` (the standard families), `DynkinTheorem` (every matrix is one of them) and
`DynkinUniqueness`. This file has the determinants and the highest roots.
-/

open Matrix Function Relation

namespace AlgebraicGeometry

namespace GroupScheme

/-! ### Corollary for Mathlib's `RootPairing` and agreement with prime tables -/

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

/-! #### Symmetriser and Unique Characterisation of Highest Root / Coroot Coefficients -/

/-- The dual symmetriser `e_i = ‖α̃‖² / ‖α_i‖² ∈ {1, 2, 3}` for each canonical Dynkin type,
satisfying `e_i * C_{ij} = e_j * C_{ji}` and `e_i * c_i^∨ = c_i`. -/
def dualSymmetriser : (t : SimpleDynkinType) → Fin t.rank → ℕ
  | A _ | D _ | E6 | E7 | E8 => fun _ => 1
  | B n => fun i => if i.val = n - 1 then 2 else 1
  | C n => fun i => if i.val = n - 1 then 1 else 2
  | G2 => ![1, 3]
  | F4 => ![1, 1, 2, 2]

lemma dualSymmetriser_pos (t : SimpleDynkinType) (i : Fin t.rank) :
    0 < t.dualSymmetriser i := by
  cases t with
  | A _ | D _ | E6 | E7 | E8 => exact Nat.zero_lt_one
  | B _ | C _ => dsimp [dualSymmetriser]; split_ifs <;> omega
  | G2 | F4 => fin_cases i <;> decide

lemma dualSymmetriser_mul_highestCorootCoeff {t : SimpleDynkinType} (ht : t.IsCanonical)
    (i : Fin t.rank) :
    t.dualSymmetriser i * t.highestCorootCoeff i = t.highestRootCoeff i := by
  cases t with
  | A _ | D _ => simp [dualSymmetriser, highestCorootCoeff, highestRootCoeff]
  | B n =>
    dsimp [IsCanonical] at ht
    dsimp [dualSymmetriser, highestCorootCoeff, highestRootCoeff]
    split_ifs <;> omega
  | C n =>
    dsimp [IsCanonical] at ht
    dsimp [dualSymmetriser, highestCorootCoeff, highestRootCoeff]
    split_ifs <;> omega
  | G2 | F4 | E6 | E7 | E8 => fin_cases i <;> decide

lemma dualSymmetriser_mul_cartanMatrix_symm {t : SimpleDynkinType} (ht : t.IsCanonical)
    (i j : Fin t.rank) :
    (t.dualSymmetriser i : ℤ) * t.cartanMatrix i j =
      (t.dualSymmetriser j : ℤ) * t.cartanMatrix j i := by
  revert i j
  cases t with
  | A n =>
    intro i j
    simp only [dualSymmetriser, Nat.cast_one, one_mul, cartanMatrix]
    exact (CartanMatrix.A_isSymm n).apply j i
  | D n =>
    intro i j
    simp only [dualSymmetriser, Nat.cast_one, one_mul, cartanMatrix]
    exact (CartanMatrix.DBourbaki_isSymm n).apply j i
  | B n =>
    dsimp only [IsCanonical, rank] at ht ⊢
    intro i j
    have hi := i.isLt; have hj := j.isLt
    dsimp only [dualSymmetriser, cartanMatrix]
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
    dsimp only [dualSymmetriser, cartanMatrix]
    simp only [CartanMatrix.C, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte]
      split_ifs <;> first | (norm_num; done) | omega
  | G2 | F4 | E6 | E7 | E8 => intro i j; fin_cases i <;> fin_cases j <;> decide

/-- Any positive symmetriser `e` of an indecomposable finite-type Cartan matrix `M` gives a
positive-definite symmetric bilinear form `diagonal e * M`. -/
lemma posDef_of_symmetriser {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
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

/-- Helper: evaluate a row sum of `CartanMatrix.DBourbaki n` (`n ≥ 4`) relative to `CartanMatrix.A n`. -/
private lemma cartanD_mulVec_apply {n : ℕ} (hn : 4 ≤ n) (v : Fin n → ℤ) (i : Fin n) :
    (CartanMatrix.DBourbaki n *ᵥ v) i =
      (CartanMatrix.A n *ᵥ v) i +
        (if i.val = n - 2 then v ⟨n - 1, by omega⟩ else 0) +
        (if i.val = n - 1 then v ⟨n - 2, by omega⟩ else 0) -
        (if i.val = n - 3 then v ⟨n - 1, by omega⟩ else 0) -
        (if i.val = n - 1 then v ⟨n - 3, by omega⟩ else 0) := by
  have hi := i.isLt
  have hnotle2 : ¬ n ≤ 2 := by omega
  have hsum : (CartanMatrix.DBourbaki n *ᵥ v) i - (CartanMatrix.A n *ᵥ v) i =
      ∑ j : Fin n, (CartanMatrix.DBourbaki n i j - CartanMatrix.A n i j) * v j := by
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, sub_mul]
  have hentry : ∀ j : Fin n,
      (¬ (i.val = n - 2 ∧ j.val = n - 1)) →
      (¬ (i.val = n - 1 ∧ j.val = n - 2)) →
      (¬ (i.val = n - 3 ∧ j.val = n - 1)) →
      (¬ (i.val = n - 1 ∧ j.val = n - 3)) →
      CartanMatrix.DBourbaki n i j = CartanMatrix.A n i j := by
    intro j h1 h2 h3 h4
    have hj := j.isLt
    simp only [CartanMatrix.DBourbaki, CartanMatrix.A, Matrix.of_apply, hnotle2, ↓reduceIte]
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
    have hD1 : CartanMatrix.DBourbaki n i ⟨n - 1, by omega⟩ - CartanMatrix.A n i ⟨n - 1, by omega⟩ = -1 := by
      have hij : i ≠ ⟨n - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hd1 : ¬ (i.val + 1 = n - 1 ∧ n - 1 + 2 < n) := by omega
      have hd2 : ¬ (n - 1 + 1 = i.val ∧ i.val + 2 < n) := by omega
      have hd3 : i.val + 3 = n ∧ (n - 1 + 2 = n ∨ n - 1 + 1 = n) := ⟨by omega, Or.inr (by omega)⟩
      have ha : ¬ (i.val + 1 = n - 1 ∨ n - 1 + 1 = i.val) := by omega
      simp only [CartanMatrix.DBourbaki, CartanMatrix.A, Matrix.of_apply, hnotle2, hij,
        hd1, hd2, hd3, ha, and_self, ↓reduceIte]; ring
    have hrhs : ∑ j : Fin n, (CartanMatrix.DBourbaki n i j - CartanMatrix.A n i j) * v j =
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
      have hD1 : CartanMatrix.DBourbaki n i ⟨n - 1, by omega⟩ - CartanMatrix.A n i ⟨n - 1, by omega⟩ = 1 := by
        have hij : i ≠ ⟨n - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have hd1 : ¬ (i.val + 1 = n - 1 ∧ n - 1 + 2 < n) := by omega
        have hd2 : ¬ (n - 1 + 1 = i.val ∧ i.val + 2 < n) := by omega
        have hd3 : ¬ (i.val + 3 = n ∧ (n - 1 + 2 = n ∨ n - 1 + 1 = n)) := by omega
        have hd4 : ¬ (n - 1 + 3 = n ∧ (i.val + 2 = n ∨ i.val + 1 = n)) := by omega
        have ha : i.val + 1 = n - 1 ∨ n - 1 + 1 = i.val := Or.inl (by omega)
        simp only [CartanMatrix.DBourbaki, CartanMatrix.A, Matrix.of_apply, hnotle2, hij,
          hd1, hd2, hd3, hd4, ha, ↓reduceIte]; ring
      have hrhs : ∑ j : Fin n, (CartanMatrix.DBourbaki n i j - CartanMatrix.A n i j) * v j =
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
        have hD2 : CartanMatrix.DBourbaki n i ⟨n - 2, by omega⟩ - CartanMatrix.A n i ⟨n - 2, by omega⟩ = 1 := by
          have hij : i ≠ ⟨n - 2, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hd1 : ¬ (i.val + 1 = n - 2 ∧ n - 2 + 2 < n) := by omega
          have hd2 : ¬ (n - 2 + 1 = i.val ∧ i.val + 2 < n) := by omega
          have hd3 : ¬ (i.val + 3 = n ∧ (n - 2 + 2 = n ∨ n - 2 + 1 = n)) := by omega
          have hd4 : ¬ (n - 2 + 3 = n ∧ (i.val + 2 = n ∨ i.val + 1 = n)) := by omega
          have ha : i.val + 1 = n - 2 ∨ n - 2 + 1 = i.val := Or.inr (by omega)
          simp only [CartanMatrix.DBourbaki, CartanMatrix.A, Matrix.of_apply, hnotle2, hij,
            hd1, hd2, hd3, hd4, ha, ↓reduceIte]; ring
        have hD3 : CartanMatrix.DBourbaki n i ⟨n - 3, by omega⟩ - CartanMatrix.A n i ⟨n - 3, by omega⟩ = -1 := by
          have hij : i ≠ ⟨n - 3, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hd1 : ¬ (i.val + 1 = n - 3 ∧ n - 3 + 2 < n) := by omega
          have hd2 : ¬ (n - 3 + 1 = i.val ∧ i.val + 2 < n) := by omega
          have hd3 : ¬ (i.val + 3 = n ∧ (n - 3 + 2 = n ∨ n - 3 + 1 = n)) := by omega
          have hd4 : n - 3 + 3 = n ∧ (i.val + 2 = n ∨ i.val + 1 = n) := ⟨by omega, Or.inr (by omega)⟩
          have ha : ¬ (i.val + 1 = n - 3 ∨ n - 3 + 1 = i.val) := by omega
          simp only [CartanMatrix.DBourbaki, CartanMatrix.A, Matrix.of_apply, hnotle2, hij,
            hd1, hd2, hd3, hd4, ha, and_self, ↓reduceIte]; ring
        have hne23 : (⟨n - 2, by omega⟩ : Fin n) ≠ ⟨n - 3, by omega⟩ :=
          fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have hrhs : ∑ j : Fin n, (CartanMatrix.DBourbaki n i j - CartanMatrix.A n i j) * v j =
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
        have hrhs : ∑ j : Fin n, (CartanMatrix.DBourbaki n i j - CartanMatrix.A n i j) * v j = 0 :=
          Finset.sum_eq_zero fun j _ => by
            rw [hentry j (by omega) (by omega) (by omega) (by omega), sub_self, zero_mul]
        linarith

set_option maxHeartbeats 400000 in
-- The proof is long and does not elaborate within the default limit.
/-- **Unique characterisation of highest coroot (and highest root) coefficients**: for any
canonical simple Dynkin type `t`, if `m' : Fin t.rank → ℕ` has positive entries, is dominant for
`t.cartanMatrix` (`0 ≤ (C *ᵥ m') i`), and has squared length `2` under the symmetrised Cartan form
`diagonal t.dualSymmetriser * t.cartanMatrix`, then `m' = t.highestCorootCoeff` (and therefore
`fun i => t.dualSymmetriser i * m' i = t.highestRootCoeff`). -/
theorem eq_highestCorootCoeff_of_dominant {t : SimpleDynkinType} (ht : t.IsCanonical)
    (m' : Fin t.rank → ℕ) (hpos : ∀ i, 0 < m' i)
    (hdom : ∀ i, 0 ≤ (t.cartanMatrix *ᵥ fun j => (m' j : ℤ)) i)
    (hnorm : (fun i => (m' i : ℤ)) ⬝ᵥ
      (diagonal (fun i => (t.dualSymmetriser i : ℤ)) * t.cartanMatrix) *ᵥ
        (fun i => (m' i : ℤ)) = 2) :
    m' = t.highestCorootCoeff := by
  -- Reduce to verifying `c ⬝ᵥ Q *ᵥ c = 2` and `2 ≤ u ⬝ᵥ Q *ᵥ c` for the concrete rank.
  suffices hpair :
      (fun i => (t.highestCorootCoeff i : ℤ)) ⬝ᵥ
        (diagonal (fun i => (t.dualSymmetriser i : ℤ)) * t.cartanMatrix) *ᵥ
          (fun i => (t.highestCorootCoeff i : ℤ)) = 2 ∧
      2 ≤ (fun i => (m' i : ℤ)) ⬝ᵥ
        (diagonal (fun i => (t.dualSymmetriser i : ℤ)) * t.cartanMatrix) *ᵥ
          (fun i => (t.highestCorootCoeff i : ℤ)) by
    let Q : Matrix (Fin t.rank) (Fin t.rank) ℤ :=
      diagonal (fun i => (t.dualSymmetriser i : ℤ)) * t.cartanMatrix
    let u : Fin t.rank → ℤ := fun i => (m' i : ℤ)
    let c : Fin t.rank → ℤ := fun i => (t.highestCorootCoeff i : ℤ)
    have hQ_symm : ∀ i j, Q i j = Q j i := fun i j => by
      simp only [Q, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      exact dualSymmetriser_mul_cartanMatrix_symm ht i j
    have hQ_posDef : ∀ x : Fin t.rank → ℤ, x ≠ 0 → 0 < x ⬝ᵥ Q *ᵥ x := by
      have : Nonempty (Fin t.rank) := ⟨⟨0, by cases t <;> dsimp [IsCanonical, rank] at ht ⊢ <;> omega⟩⟩
      exact posDef_of_symmetriser (isFiniteCartan_cartanMatrix t)
        (isIndecomposable_cartanMatrix ht)
        (fun i => Nat.cast_pos.mpr (dualSymmetriser_pos t i))
        (dualSymmetriser_mul_cartanMatrix_symm ht)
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
  -- Case-split on `t` before introducing `m', hpos, hdom` so `Fin t.rank` reduces cleanly.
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
    have he_eq : (fun i : Fin n => ((B n).dualSymmetriser i : ℤ)) = e := by
      funext i; dsimp [dualSymmetriser, e]; split_ifs <;> rfl
    change (fun i : Fin n => ((B n).highestCorootCoeff i : ℤ)) ⬝ᵥ
        (diagonal (fun i : Fin n => ((B n).dualSymmetriser i : ℤ)) * CartanMatrix.B n) *ᵥ
          (fun i : Fin n => ((B n).highestCorootCoeff i : ℤ)) = 2 ∧
      2 ≤ u ⬝ᵥ (diagonal (fun i : Fin n => ((B n).dualSymmetriser i : ℤ)) * CartanMatrix.B n) *ᵥ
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
    have he_eq : (fun i : Fin n => ((C n).dualSymmetriser i : ℤ)) = e := by
      funext i; dsimp [dualSymmetriser, e]; split_ifs <;> rfl
    change c ⬝ᵥ (diagonal (fun i : Fin n => ((C n).dualSymmetriser i : ℤ)) * CartanMatrix.C n) *ᵥ c = 2 ∧
      2 ≤ u ⬝ᵥ (diagonal (fun i : Fin n => ((C n).dualSymmetriser i : ℤ)) * CartanMatrix.C n) *ᵥ c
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
    let Q : Matrix (Fin n) (Fin n) ℤ := diagonal (fun _ => 1) * CartanMatrix.DBourbaki n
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
          have hdom_k : 0 ≤ (CartanMatrix.DBourbaki n *ᵥ u) ⟨k, by omega⟩ := hdom ⟨k, by omega⟩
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
    have hdom_n3 : 0 ≤ (CartanMatrix.DBourbaki n *ᵥ u) ⟨n - 3, by omega⟩ := hdom ⟨n - 3, by omega⟩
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
        (diagonal (fun i : Fin 2 => (G2.dualSymmetriser i : ℤ)) * CartanMatrix.G₂) *ᵥ
          (fun i : Fin 2 => (G2.highestCorootCoeff i : ℤ)) = (m' 0 : ℤ) := by
      simp only [dotProduct, dualSymmetriser, highestCorootCoeff, CartanMatrix.G₂,
        Matrix.mulVec, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]
      norm_num
    refine ⟨by decide, ?_⟩
    change 2 ≤ (fun i : Fin 2 => (m' i : ℤ)) ⬝ᵥ
      (diagonal (fun i : Fin 2 => (G2.dualSymmetriser i : ℤ)) * CartanMatrix.G₂) *ᵥ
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
        (diagonal (fun i : Fin 4 => (F4.dualSymmetriser i : ℤ)) * CartanMatrix.F₄) *ᵥ
          (fun i : Fin 4 => (F4.highestCorootCoeff i : ℤ)) = (m' 0 : ℤ) := by
      simp only [dotProduct, dualSymmetriser, highestCorootCoeff, CartanMatrix.F₄,
        Matrix.mulVec, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_four]
      norm_num
    refine ⟨by decide, ?_⟩
    change 2 ≤ (fun i : Fin 4 => (m' i : ℤ)) ⬝ᵥ
      (diagonal (fun i : Fin 4 => (F4.dualSymmetriser i : ℤ)) * CartanMatrix.F₄) *ᵥ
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
        (diagonal (fun i : Fin 6 => (E6.dualSymmetriser i : ℤ)) * CartanMatrix.E 6) *ᵥ
          (fun i : Fin 6 => (E6.highestCorootCoeff i : ℤ)) = (m' 1 : ℤ) := by
      simp only [dotProduct, dualSymmetriser, highestCorootCoeff, CartanMatrix.E,
        Matrix.mulVec, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_six]
      norm_num
    refine ⟨by decide, ?_⟩
    change 2 ≤ (fun i : Fin 6 => (m' i : ℤ)) ⬝ᵥ
      (diagonal (fun i : Fin 6 => (E6.dualSymmetriser i : ℤ)) * CartanMatrix.E 6) *ᵥ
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
        (diagonal (fun i : Fin 7 => (E7.dualSymmetriser i : ℤ)) * CartanMatrix.E 7) *ᵥ
          (fun i : Fin 7 => (E7.highestCorootCoeff i : ℤ)) = (m' 0 : ℤ) := by
      simp only [dotProduct, dualSymmetriser, highestCorootCoeff, CartanMatrix.E,
        Matrix.mulVec, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_seven]
      norm_num
    refine ⟨by decide, ?_⟩
    change 2 ≤ (fun i : Fin 7 => (m' i : ℤ)) ⬝ᵥ
      (diagonal (fun i : Fin 7 => (E7.dualSymmetriser i : ℤ)) * CartanMatrix.E 7) *ᵥ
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
        (diagonal (fun i : Fin 8 => (E8.dualSymmetriser i : ℤ)) * CartanMatrix.E 8) *ᵥ
          (fun i : Fin 8 => (E8.highestCorootCoeff i : ℤ)) = (m' 7 : ℤ) := by
      have hvec : (diagonal (fun i : Fin 8 => (E8.dualSymmetriser i : ℤ)) * CartanMatrix.E 8) *ᵥ
          (fun i : Fin 8 => (E8.highestCorootCoeff i : ℤ)) = ![0, 0, 0, 0, 0, 0, 0, 1] := by
        decide
      rw [hvec]; simp [dotProduct, Fin.sum_univ_eight]
    refine ⟨by decide, ?_⟩
    change 2 ≤ (fun i : Fin 8 => (m' i : ℤ)) ⬝ᵥ
      (diagonal (fun i : Fin 8 => (E8.dualSymmetriser i : ℤ)) * CartanMatrix.E 8) *ᵥ
        (fun i : Fin 8 => (E8.highestCorootCoeff i : ℤ))
    rw [hQc]; norm_num at h0 h1 h2 h3 h4 h5 h6 h7
    by_contra hlt
    have hm7 : (m' 7 : ℤ) = 1 := by omega
    have hm3_le : (m' 3 : ℤ) ≤ 5 := by omega
    have hcases : (m' 3 : ℤ) = 1 ∨ (m' 3 : ℤ) = 2 ∨ (m' 3 : ℤ) = 3 ∨
        (m' 3 : ℤ) = 4 ∨ (m' 3 : ℤ) = 5 := by omega
    rcases hcases with h | h | h | h | h <;> omega

/-- Every coefficient of the highest root is at most `6`. -/
theorem highestRootCoeff_le_six (t : SimpleDynkinType) (i : Fin t.rank) :
    t.highestRootCoeff i ≤ 6 := by
  cases t with
  | A _ => simp [highestRootCoeff]
  | B _ | C _ | D _ => dsimp [highestRootCoeff]; split_ifs <;> omega
  | G2 | F4 | E6 | E7 | E8 => fin_cases i <;> decide

/-- If `p > 0` is a good prime for a canonical type `t`, then `p` exceeds every coefficient of the
highest root of `t`. -/
theorem highestRootCoeff_lt_of_isGoodChar {t : SimpleDynkinType} {p : ℕ} (hp : p.Prime)
    (hg : t.IsGoodChar p) (i : Fin t.rank) : t.highestRootCoeff i < p := by
  have h2 := hp.two_le
  have h4 : p ≠ 4 := by rintro rfl; exact absurd hp (by decide)
  have h6 : p ≠ 6 := by rintro rfl; exact absurd hp (by decide)
  cases t with
  | A _ => simp only [highestRootCoeff]; omega
  | B _ | C _ | D _ =>
    have h : p ≠ 2 := hg
    simp only [highestRootCoeff]; split_ifs <;> omega
  | G2 | F4 | E6 | E7 =>
    have h : ¬ (p = 2 ∨ p = 3) := hg
    refine lt_of_le_of_lt (b := 4) ?_ (by omega)
    fin_cases i <;> decide
  | E8 =>
    have h : ¬ (p = 2 ∨ p = 3 ∨ p = 5) := hg
    refine lt_of_le_of_lt (highestRootCoeff_le_six _ i) (by omega)

end SimpleDynkinType

end RootPairingAndPrimes

end GroupScheme
end AlgebraicGeometry
