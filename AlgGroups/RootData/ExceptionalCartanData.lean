/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.RootData.DynkinClassification
import AlgGroups.RootData.InvariantForm

/-!
# Cartan data of the exceptional simple types

For each exceptional simple type `G₂, F₄, E₆, E₇, E₈` this file records the explicit Cartan
matrix, the coefficients of the highest root, the normalised symmetriser `s` (long roots have
`s = 1`, i.e. `(α, α) = 2`), and the inverse Gram matrix of the fundamental coweights
(`coweightGramMatrix_X`), together with the verification that `gramOfCartan K s` times that matrix
is the identity and that every positive symmetriser is a positive multiple of the normalised one
(so that the coweight Gram matrix of any invariant form is a positive multiple of it).

Conventions: `K = t.cartanMatrix` has `K i j = ⟨α_i, α_j^∨⟩` (Mathlib `CartanMatrix`, Bourbaki
order; for `G₂` index `0` is the long root, index `1` the short root, i.e. the transpose of
Bourbaki's matrix). The abstract notions (`gramOfCartan`, `IsCartanSymmetriser`, `coweightGram`)
are in `AlgGroups.RootData.InvariantForm`.
-/

open Matrix

namespace AlgebraicGeometry
namespace GroupScheme
namespace SimpleDynkinType

/-! ### Type G2 -/

/-- The Cartan matrix of `G2`, indexed by `Fin 2`. -/
def cartanMatrixG2 : Matrix (Fin 2) (Fin 2) ℤ := G2.cartanMatrix

lemma cartanMatrixG2_eq : cartanMatrixG2 = (!![2, -3;
    -1, 2] : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The coefficients of the highest root of type `G₂` in the simple roots. -/
def highestRootCoeffDataG2 : Fin 2 → ℕ := ![2, 3]

lemma highestRootCoeff_eq_highestRootCoeffDataG2 : G2.highestRootCoeff = highestRootCoeffDataG2 := rfl

/-- The normalised symmetriser for G2: long roots have `s = 1`. -/
def normalisedSymmetriserG2 : Fin 2 → ℚ := ![1, (1/3 : ℚ)]

lemma isCartanSymmetriser_normalisedSymmetriserG2 : IsCartanSymmetriser cartanMatrixG2 normalisedSymmetriserG2 := by
  refine ⟨?_, ?_⟩
  · intro i; fin_cases i <;> simp [normalisedSymmetriserG2]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [normalisedSymmetriserG2, cartanMatrixG2_eq] <;> norm_num

lemma exists_eq_smul_normalisedSymmetriserG2 (s : Fin 2 → ℚ) (hs : IsCartanSymmetriser cartanMatrixG2 s) :
    ∃ c : ℚ, 0 < c ∧ s = c • normalisedSymmetriserG2 := by
  obtain ⟨hpos, hsym⟩ := hs
  refine ⟨s 0, hpos _, ?_⟩
  have e0_1 := hsym 0 1
  simp [cartanMatrixG2_eq] at e0_1
  funext i
  fin_cases i <;> simp [normalisedSymmetriserG2] <;> linarith

/-- The matrix of inner products of the fundamental coweights in type `G₂`, for the normalised form. -/
def coweightGramMatrixG2 : Matrix (Fin 2) (Fin 2) ℚ := !![2, 3;
    3, 6]

lemma gramOfCartan_normalisedSymmetriser_mul_coweightGramMatrixG2 : gramOfCartan cartanMatrixG2 normalisedSymmetriserG2 * coweightGramMatrixG2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gramOfCartan, Matrix.mul_apply, Fin.sum_univ_succ, normalisedSymmetriserG2, coweightGramMatrixG2, cartanMatrixG2_eq] <;> norm_num

lemma exists_coweightGram_eq_smul_coweightGramMatrixG2 (s : Fin 2 → ℚ) (hs : IsCartanSymmetriser cartanMatrixG2 s) :
    ∃ c : ℚ, 0 < c ∧ coweightGram cartanMatrixG2 s = c • coweightGramMatrixG2 :=
  coweightGram_eq_smul cartanMatrixG2 normalisedSymmetriserG2 coweightGramMatrixG2 gramOfCartan_normalisedSymmetriser_mul_coweightGramMatrixG2 exists_eq_smul_normalisedSymmetriserG2 s hs

/-- With the normalised symmetriser the Gram matrix of fundamental coweights is `coweightGramMatrixG2`. -/
lemma coweightGram_normalisedSymmetriser_eq_G2 : coweightGram cartanMatrixG2 normalisedSymmetriserG2 = coweightGramMatrixG2 :=
  coweightGram_eq_of_gramOfCartan_mul_eq_one cartanMatrixG2 normalisedSymmetriserG2 coweightGramMatrixG2 gramOfCartan_normalisedSymmetriser_mul_coweightGramMatrixG2

/-! ### Type F4 -/

/-- The Cartan matrix of `F4`, indexed by `Fin 4`. -/
def cartanMatrixF4 : Matrix (Fin 4) (Fin 4) ℤ := F4.cartanMatrix

lemma cartanMatrixF4_eq : cartanMatrixF4 = (!![2, -1, 0, 0;
    -1, 2, -2, 0;
    0, -1, 2, -1;
    0, 0, -1, 2] : Matrix (Fin 4) (Fin 4) ℤ) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The coefficients of the highest root of type `F₄` in the simple roots. -/
def highestRootCoeffDataF4 : Fin 4 → ℕ := ![2, 3, 4, 2]

lemma highestRootCoeff_eq_highestRootCoeffDataF4 : F4.highestRootCoeff = highestRootCoeffDataF4 := rfl

/-- The normalised symmetriser for F4: long roots have `s = 1`. -/
def normalisedSymmetriserF4 : Fin 4 → ℚ := ![1, 1, (1/2 : ℚ), (1/2 : ℚ)]

lemma isCartanSymmetriser_normalisedSymmetriserF4 : IsCartanSymmetriser cartanMatrixF4 normalisedSymmetriserF4 := by
  refine ⟨?_, ?_⟩
  · intro i; fin_cases i <;> simp [normalisedSymmetriserF4]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [normalisedSymmetriserF4, cartanMatrixF4_eq] <;> norm_num

lemma exists_eq_smul_normalisedSymmetriserF4 (s : Fin 4 → ℚ) (hs : IsCartanSymmetriser cartanMatrixF4 s) :
    ∃ c : ℚ, 0 < c ∧ s = c • normalisedSymmetriserF4 := by
  obtain ⟨hpos, hsym⟩ := hs
  refine ⟨s 0, hpos _, ?_⟩
  have e0_1 := hsym 0 1
  simp [cartanMatrixF4_eq] at e0_1
  have e1_2 := hsym 1 2
  simp [cartanMatrixF4_eq] at e1_2
  have e2_3 := hsym 2 3
  simp [cartanMatrixF4_eq] at e2_3
  funext i
  fin_cases i <;> simp [normalisedSymmetriserF4] <;> linarith

/-- The matrix of inner products of the fundamental coweights in type `F₄`, for the normalised form. -/
def coweightGramMatrixF4 : Matrix (Fin 4) (Fin 4) ℚ := !![2, 3, 4, 2;
    3, 6, 8, 4;
    4, 8, 12, 6;
    2, 4, 6, 4]

lemma gramOfCartan_normalisedSymmetriser_mul_coweightGramMatrixF4 : gramOfCartan cartanMatrixF4 normalisedSymmetriserF4 * coweightGramMatrixF4 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gramOfCartan, Matrix.mul_apply, Fin.sum_univ_succ, normalisedSymmetriserF4, coweightGramMatrixF4, cartanMatrixF4_eq] <;> norm_num

lemma exists_coweightGram_eq_smul_coweightGramMatrixF4 (s : Fin 4 → ℚ) (hs : IsCartanSymmetriser cartanMatrixF4 s) :
    ∃ c : ℚ, 0 < c ∧ coweightGram cartanMatrixF4 s = c • coweightGramMatrixF4 :=
  coweightGram_eq_smul cartanMatrixF4 normalisedSymmetriserF4 coweightGramMatrixF4 gramOfCartan_normalisedSymmetriser_mul_coweightGramMatrixF4 exists_eq_smul_normalisedSymmetriserF4 s hs

/-- With the normalised symmetriser the Gram matrix of fundamental coweights is `coweightGramMatrixF4`. -/
lemma coweightGram_normalisedSymmetriser_eq_F4 : coweightGram cartanMatrixF4 normalisedSymmetriserF4 = coweightGramMatrixF4 :=
  coweightGram_eq_of_gramOfCartan_mul_eq_one cartanMatrixF4 normalisedSymmetriserF4 coweightGramMatrixF4 gramOfCartan_normalisedSymmetriser_mul_coweightGramMatrixF4

/-! ### Type E6 -/

/-- The Cartan matrix of `E6`, indexed by `Fin 6`. -/
def cartanMatrixE6 : Matrix (Fin 6) (Fin 6) ℤ := CartanMatrix.E 6

lemma cartanMatrixE6_eq : cartanMatrixE6 = (!![2, 0, -1, 0, 0, 0;
    0, 2, 0, -1, 0, 0;
    -1, 0, 2, -1, 0, 0;
    0, -1, -1, 2, -1, 0;
    0, 0, 0, -1, 2, -1;
    0, 0, 0, 0, -1, 2] : Matrix (Fin 6) (Fin 6) ℤ) := by
  exact CartanMatrix.E_six_eq

/-- The coefficients of the highest root of type `E₆` in the simple roots. -/
def highestRootCoeffDataE6 : Fin 6 → ℕ := ![1, 2, 2, 3, 2, 1]

lemma highestRootCoeff_eq_highestRootCoeffDataE6 : E6.highestRootCoeff = highestRootCoeffDataE6 := rfl

/-- The normalised symmetriser for E6: long roots have `s = 1`. -/
def normalisedSymmetriserE6 : Fin 6 → ℚ := fun _ => 1

lemma isCartanSymmetriser_normalisedSymmetriserE6 : IsCartanSymmetriser cartanMatrixE6 normalisedSymmetriserE6 := by
  refine ⟨?_, ?_⟩
  · intro i; fin_cases i <;> simp [normalisedSymmetriserE6]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [normalisedSymmetriserE6, cartanMatrixE6_eq] <;> norm_num

lemma exists_eq_smul_normalisedSymmetriserE6 (s : Fin 6 → ℚ) (hs : IsCartanSymmetriser cartanMatrixE6 s) :
    ∃ c : ℚ, 0 < c ∧ s = c • normalisedSymmetriserE6 := by
  obtain ⟨hpos, hsym⟩ := hs
  refine ⟨s 0, hpos _, ?_⟩
  have e0_2 := hsym 0 2
  simp [cartanMatrixE6_eq] at e0_2
  have e1_3 := hsym 1 3
  simp [cartanMatrixE6_eq] at e1_3
  have e2_3 := hsym 2 3
  simp [cartanMatrixE6_eq] at e2_3
  have e3_4 := hsym 3 4
  simp [cartanMatrixE6_eq] at e3_4
  have e4_5 := hsym 4 5
  simp [cartanMatrixE6_eq] at e4_5
  funext i
  fin_cases i <;> simp [normalisedSymmetriserE6] <;> linarith

/-- The matrix of inner products of the fundamental coweights in type `E₆`, for the normalised form. -/
def coweightGramMatrixE6 : Matrix (Fin 6) (Fin 6) ℚ := !![(4/3 : ℚ), 1, (5/3 : ℚ), 2, (4/3 : ℚ), (2/3 : ℚ);
    1, 2, 2, 3, 2, 1;
    (5/3 : ℚ), 2, (10/3 : ℚ), 4, (8/3 : ℚ), (4/3 : ℚ);
    2, 3, 4, 6, 4, 2;
    (4/3 : ℚ), 2, (8/3 : ℚ), 4, (10/3 : ℚ), (5/3 : ℚ);
    (2/3 : ℚ), 1, (4/3 : ℚ), 2, (5/3 : ℚ), (4/3 : ℚ)]

lemma gramOfCartan_normalisedSymmetriser_mul_coweightGramMatrixE6 : gramOfCartan cartanMatrixE6 normalisedSymmetriserE6 * coweightGramMatrixE6 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gramOfCartan, Matrix.mul_apply, Fin.sum_univ_succ, normalisedSymmetriserE6, coweightGramMatrixE6, cartanMatrixE6_eq] <;> norm_num

lemma exists_coweightGram_eq_smul_coweightGramMatrixE6 (s : Fin 6 → ℚ) (hs : IsCartanSymmetriser cartanMatrixE6 s) :
    ∃ c : ℚ, 0 < c ∧ coweightGram cartanMatrixE6 s = c • coweightGramMatrixE6 :=
  coweightGram_eq_smul cartanMatrixE6 normalisedSymmetriserE6 coweightGramMatrixE6 gramOfCartan_normalisedSymmetriser_mul_coweightGramMatrixE6 exists_eq_smul_normalisedSymmetriserE6 s hs

/-- With the normalised symmetriser the Gram matrix of fundamental coweights is `coweightGramMatrixE6`. -/
lemma coweightGram_normalisedSymmetriser_eq_E6 : coweightGram cartanMatrixE6 normalisedSymmetriserE6 = coweightGramMatrixE6 :=
  coweightGram_eq_of_gramOfCartan_mul_eq_one cartanMatrixE6 normalisedSymmetriserE6 coweightGramMatrixE6 gramOfCartan_normalisedSymmetriser_mul_coweightGramMatrixE6

/-! ### Type E7 -/

/-- The Cartan matrix of `E7`, indexed by `Fin 7`. -/
def cartanMatrixE7 : Matrix (Fin 7) (Fin 7) ℤ := CartanMatrix.E 7

lemma cartanMatrixE7_eq : cartanMatrixE7 = (!![2, 0, -1, 0, 0, 0, 0;
    0, 2, 0, -1, 0, 0, 0;
    -1, 0, 2, -1, 0, 0, 0;
    0, -1, -1, 2, -1, 0, 0;
    0, 0, 0, -1, 2, -1, 0;
    0, 0, 0, 0, -1, 2, -1;
    0, 0, 0, 0, 0, -1, 2] : Matrix (Fin 7) (Fin 7) ℤ) := by
  exact CartanMatrix.E_seven_eq

/-- The coefficients of the highest root of type `E₇` in the simple roots. -/
def highestRootCoeffDataE7 : Fin 7 → ℕ := ![2, 2, 3, 4, 3, 2, 1]

lemma highestRootCoeff_eq_highestRootCoeffDataE7 : E7.highestRootCoeff = highestRootCoeffDataE7 := rfl

/-- The normalised symmetriser for E7: long roots have `s = 1`. -/
def normalisedSymmetriserE7 : Fin 7 → ℚ := fun _ => 1

lemma isCartanSymmetriser_normalisedSymmetriserE7 : IsCartanSymmetriser cartanMatrixE7 normalisedSymmetriserE7 := by
  refine ⟨?_, ?_⟩
  · intro i; fin_cases i <;> simp [normalisedSymmetriserE7]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [normalisedSymmetriserE7, cartanMatrixE7_eq] <;> norm_num

lemma exists_eq_smul_normalisedSymmetriserE7 (s : Fin 7 → ℚ) (hs : IsCartanSymmetriser cartanMatrixE7 s) :
    ∃ c : ℚ, 0 < c ∧ s = c • normalisedSymmetriserE7 := by
  obtain ⟨hpos, hsym⟩ := hs
  refine ⟨s 0, hpos _, ?_⟩
  have e0_2 := hsym 0 2
  simp [cartanMatrixE7_eq] at e0_2
  have e1_3 := hsym 1 3
  simp [cartanMatrixE7_eq] at e1_3
  have e2_3 := hsym 2 3
  simp [cartanMatrixE7_eq] at e2_3
  have e3_4 := hsym 3 4
  simp [cartanMatrixE7_eq] at e3_4
  have e4_5 := hsym 4 5
  simp [cartanMatrixE7_eq] at e4_5
  have e5_6 := hsym 5 6
  simp [cartanMatrixE7_eq] at e5_6
  funext i
  fin_cases i <;> simp [normalisedSymmetriserE7] <;> linarith

/-- The matrix of inner products of the fundamental coweights in type `E₇`, for the normalised form. -/
def coweightGramMatrixE7 : Matrix (Fin 7) (Fin 7) ℚ := !![2, 2, 3, 4, 3, 2, 1;
    2, (7/2 : ℚ), 4, 6, (9/2 : ℚ), 3, (3/2 : ℚ);
    3, 4, 6, 8, 6, 4, 2;
    4, 6, 8, 12, 9, 6, 3;
    3, (9/2 : ℚ), 6, 9, (15/2 : ℚ), 5, (5/2 : ℚ);
    2, 3, 4, 6, 5, 4, 2;
    1, (3/2 : ℚ), 2, 3, (5/2 : ℚ), 2, (3/2 : ℚ)]

lemma gramOfCartan_normalisedSymmetriser_mul_coweightGramMatrixE7 : gramOfCartan cartanMatrixE7 normalisedSymmetriserE7 * coweightGramMatrixE7 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gramOfCartan, Matrix.mul_apply, Fin.sum_univ_succ, normalisedSymmetriserE7, coweightGramMatrixE7, cartanMatrixE7_eq] <;> norm_num

lemma exists_coweightGram_eq_smul_coweightGramMatrixE7 (s : Fin 7 → ℚ) (hs : IsCartanSymmetriser cartanMatrixE7 s) :
    ∃ c : ℚ, 0 < c ∧ coweightGram cartanMatrixE7 s = c • coweightGramMatrixE7 :=
  coweightGram_eq_smul cartanMatrixE7 normalisedSymmetriserE7 coweightGramMatrixE7 gramOfCartan_normalisedSymmetriser_mul_coweightGramMatrixE7 exists_eq_smul_normalisedSymmetriserE7 s hs

/-- With the normalised symmetriser the Gram matrix of fundamental coweights is `coweightGramMatrixE7`. -/
lemma coweightGram_normalisedSymmetriser_eq_E7 : coweightGram cartanMatrixE7 normalisedSymmetriserE7 = coweightGramMatrixE7 :=
  coweightGram_eq_of_gramOfCartan_mul_eq_one cartanMatrixE7 normalisedSymmetriserE7 coweightGramMatrixE7 gramOfCartan_normalisedSymmetriser_mul_coweightGramMatrixE7

/-! ### Type E8 -/

/-- The Cartan matrix of `E8`, indexed by `Fin 8`. -/
def cartanMatrixE8 : Matrix (Fin 8) (Fin 8) ℤ := CartanMatrix.E 8

lemma cartanMatrixE8_eq : cartanMatrixE8 = (!![2, 0, -1, 0, 0, 0, 0, 0;
    0, 2, 0, -1, 0, 0, 0, 0;
    -1, 0, 2, -1, 0, 0, 0, 0;
    0, -1, -1, 2, -1, 0, 0, 0;
    0, 0, 0, -1, 2, -1, 0, 0;
    0, 0, 0, 0, -1, 2, -1, 0;
    0, 0, 0, 0, 0, -1, 2, -1;
    0, 0, 0, 0, 0, 0, -1, 2] : Matrix (Fin 8) (Fin 8) ℤ) := by
  exact CartanMatrix.E_eight_eq

/-- The coefficients of the highest root of type `E₈` in the simple roots. -/
def highestRootCoeffDataE8 : Fin 8 → ℕ := ![2, 3, 4, 6, 5, 4, 3, 2]

lemma highestRootCoeff_eq_highestRootCoeffDataE8 : E8.highestRootCoeff = highestRootCoeffDataE8 := rfl

/-- The normalised symmetriser for E8: long roots have `s = 1`. -/
def normalisedSymmetriserE8 : Fin 8 → ℚ := fun _ => 1

lemma isCartanSymmetriser_normalisedSymmetriserE8 : IsCartanSymmetriser cartanMatrixE8 normalisedSymmetriserE8 := by
  refine ⟨?_, ?_⟩
  · intro i; fin_cases i <;> simp [normalisedSymmetriserE8]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [normalisedSymmetriserE8, cartanMatrixE8_eq] <;> norm_num

lemma exists_eq_smul_normalisedSymmetriserE8 (s : Fin 8 → ℚ) (hs : IsCartanSymmetriser cartanMatrixE8 s) :
    ∃ c : ℚ, 0 < c ∧ s = c • normalisedSymmetriserE8 := by
  obtain ⟨hpos, hsym⟩ := hs
  refine ⟨s 0, hpos _, ?_⟩
  have e0_2 := hsym 0 2
  simp [cartanMatrixE8_eq] at e0_2
  have e1_3 := hsym 1 3
  simp [cartanMatrixE8_eq] at e1_3
  have e2_3 := hsym 2 3
  simp [cartanMatrixE8_eq] at e2_3
  have e3_4 := hsym 3 4
  simp [cartanMatrixE8_eq] at e3_4
  have e4_5 := hsym 4 5
  simp [cartanMatrixE8_eq] at e4_5
  have e5_6 := hsym 5 6
  simp [cartanMatrixE8_eq] at e5_6
  have e6_7 := hsym 6 7
  simp [cartanMatrixE8_eq] at e6_7
  funext i
  fin_cases i <;> simp [normalisedSymmetriserE8] <;> linarith

/-- The matrix of inner products of the fundamental coweights in type `E₈`, for the normalised form. -/
def coweightGramMatrixE8 : Matrix (Fin 8) (Fin 8) ℚ := !![4, 5, 7, 10, 8, 6, 4, 2;
    5, 8, 10, 15, 12, 9, 6, 3;
    7, 10, 14, 20, 16, 12, 8, 4;
    10, 15, 20, 30, 24, 18, 12, 6;
    8, 12, 16, 24, 20, 15, 10, 5;
    6, 9, 12, 18, 15, 12, 8, 4;
    4, 6, 8, 12, 10, 8, 6, 3;
    2, 3, 4, 6, 5, 4, 3, 2]

lemma gramOfCartan_normalisedSymmetriser_mul_coweightGramMatrixE8 : gramOfCartan cartanMatrixE8 normalisedSymmetriserE8 * coweightGramMatrixE8 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gramOfCartan, Matrix.mul_apply, Fin.sum_univ_succ, normalisedSymmetriserE8, coweightGramMatrixE8, cartanMatrixE8_eq] <;> norm_num

lemma exists_coweightGram_eq_smul_coweightGramMatrixE8 (s : Fin 8 → ℚ) (hs : IsCartanSymmetriser cartanMatrixE8 s) :
    ∃ c : ℚ, 0 < c ∧ coweightGram cartanMatrixE8 s = c • coweightGramMatrixE8 :=
  coweightGram_eq_smul cartanMatrixE8 normalisedSymmetriserE8 coweightGramMatrixE8 gramOfCartan_normalisedSymmetriser_mul_coweightGramMatrixE8 exists_eq_smul_normalisedSymmetriserE8 s hs

/-- With the normalised symmetriser the Gram matrix of fundamental coweights is `coweightGramMatrixE8`. -/
lemma coweightGram_normalisedSymmetriser_eq_E8 : coweightGram cartanMatrixE8 normalisedSymmetriserE8 = coweightGramMatrixE8 :=
  coweightGram_eq_of_gramOfCartan_mul_eq_one cartanMatrixE8 normalisedSymmetriserE8 coweightGramMatrixE8 gramOfCartan_normalisedSymmetriser_mul_coweightGramMatrixE8

end SimpleDynkinType
end GroupScheme
end AlgebraicGeometry
