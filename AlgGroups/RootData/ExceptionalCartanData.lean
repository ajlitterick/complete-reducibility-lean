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
def cartanMatrix_G2 : Matrix (Fin 2) (Fin 2) ℤ := G2.cartanMatrix

lemma cartanMatrix_G2_eq : cartanMatrix_G2 = (!![2, -3;
    -1, 2] : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

def highestRootCoeffData_G2 : Fin 2 → ℕ := ![2, 3]

lemma highestRootCoeff_eq_highestRootCoeffData_G2 : G2.highestRootCoeff = highestRootCoeffData_G2 := rfl

/-- The normalised symmetriser for G2: long roots have `s = 1`. -/
def normalisedSymmetriser_G2 : Fin 2 → ℚ := ![1, (1/3 : ℚ)]

lemma isCartanSymmetriser_normalisedSymmetriser_G2 : IsCartanSymmetriser cartanMatrix_G2 normalisedSymmetriser_G2 := by
  refine ⟨?_, ?_⟩
  · intro i; fin_cases i <;> simp [normalisedSymmetriser_G2]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [normalisedSymmetriser_G2, cartanMatrix_G2_eq] <;> norm_num

lemma exists_eq_smul_normalisedSymmetriser_G2 (s : Fin 2 → ℚ) (hs : IsCartanSymmetriser cartanMatrix_G2 s) :
    ∃ c : ℚ, 0 < c ∧ s = c • normalisedSymmetriser_G2 := by
  obtain ⟨hpos, hsym⟩ := hs
  refine ⟨s 0, hpos _, ?_⟩
  have e0_1 := hsym 0 1
  simp [cartanMatrix_G2_eq] at e0_1
  funext i
  fin_cases i <;> simp [normalisedSymmetriser_G2] <;> linarith

def coweightGramMatrix_G2 : Matrix (Fin 2) (Fin 2) ℚ := !![2, 3;
    3, 6]

lemma gramOfCartan_normalisedSymmetriser_mul_coweightGramMatrix_G2 : gramOfCartan cartanMatrix_G2 normalisedSymmetriser_G2 * coweightGramMatrix_G2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gramOfCartan, Matrix.mul_apply, Fin.sum_univ_succ, normalisedSymmetriser_G2, coweightGramMatrix_G2, cartanMatrix_G2_eq] <;> norm_num

lemma exists_coweightGram_eq_smul_coweightGramMatrix_G2 (s : Fin 2 → ℚ) (hs : IsCartanSymmetriser cartanMatrix_G2 s) :
    ∃ c : ℚ, 0 < c ∧ coweightGram cartanMatrix_G2 s = c • coweightGramMatrix_G2 :=
  coweightGram_eq_smul cartanMatrix_G2 normalisedSymmetriser_G2 coweightGramMatrix_G2 gramOfCartan_normalisedSymmetriser_mul_coweightGramMatrix_G2 exists_eq_smul_normalisedSymmetriser_G2 s hs

/-- With the normalised symmetriser the Gram matrix of fundamental coweights is `coweightGramMatrix_G2`. -/
lemma coweightGram_normalisedSymmetriser_eq_G2 : coweightGram cartanMatrix_G2 normalisedSymmetriser_G2 = coweightGramMatrix_G2 :=
  coweightGram_eq_of_gramOfCartan_mul_eq_one cartanMatrix_G2 normalisedSymmetriser_G2 coweightGramMatrix_G2 gramOfCartan_normalisedSymmetriser_mul_coweightGramMatrix_G2

/-! ### Type F4 -/

/-- The Cartan matrix of `F4`, indexed by `Fin 4`. -/
def cartanMatrix_F4 : Matrix (Fin 4) (Fin 4) ℤ := F4.cartanMatrix

lemma cartanMatrix_F4_eq : cartanMatrix_F4 = (!![2, -1, 0, 0;
    -1, 2, -2, 0;
    0, -1, 2, -1;
    0, 0, -1, 2] : Matrix (Fin 4) (Fin 4) ℤ) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

def highestRootCoeffData_F4 : Fin 4 → ℕ := ![2, 3, 4, 2]

lemma highestRootCoeff_eq_highestRootCoeffData_F4 : F4.highestRootCoeff = highestRootCoeffData_F4 := rfl

/-- The normalised symmetriser for F4: long roots have `s = 1`. -/
def normalisedSymmetriser_F4 : Fin 4 → ℚ := ![1, 1, (1/2 : ℚ), (1/2 : ℚ)]

lemma isCartanSymmetriser_normalisedSymmetriser_F4 : IsCartanSymmetriser cartanMatrix_F4 normalisedSymmetriser_F4 := by
  refine ⟨?_, ?_⟩
  · intro i; fin_cases i <;> simp [normalisedSymmetriser_F4]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [normalisedSymmetriser_F4, cartanMatrix_F4_eq] <;> norm_num

lemma exists_eq_smul_normalisedSymmetriser_F4 (s : Fin 4 → ℚ) (hs : IsCartanSymmetriser cartanMatrix_F4 s) :
    ∃ c : ℚ, 0 < c ∧ s = c • normalisedSymmetriser_F4 := by
  obtain ⟨hpos, hsym⟩ := hs
  refine ⟨s 0, hpos _, ?_⟩
  have e0_1 := hsym 0 1
  simp [cartanMatrix_F4_eq] at e0_1
  have e1_2 := hsym 1 2
  simp [cartanMatrix_F4_eq] at e1_2
  have e2_3 := hsym 2 3
  simp [cartanMatrix_F4_eq] at e2_3
  funext i
  fin_cases i <;> simp [normalisedSymmetriser_F4] <;> linarith

def coweightGramMatrix_F4 : Matrix (Fin 4) (Fin 4) ℚ := !![2, 3, 4, 2;
    3, 6, 8, 4;
    4, 8, 12, 6;
    2, 4, 6, 4]

lemma gramOfCartan_normalisedSymmetriser_mul_coweightGramMatrix_F4 : gramOfCartan cartanMatrix_F4 normalisedSymmetriser_F4 * coweightGramMatrix_F4 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gramOfCartan, Matrix.mul_apply, Fin.sum_univ_succ, normalisedSymmetriser_F4, coweightGramMatrix_F4, cartanMatrix_F4_eq] <;> norm_num

lemma exists_coweightGram_eq_smul_coweightGramMatrix_F4 (s : Fin 4 → ℚ) (hs : IsCartanSymmetriser cartanMatrix_F4 s) :
    ∃ c : ℚ, 0 < c ∧ coweightGram cartanMatrix_F4 s = c • coweightGramMatrix_F4 :=
  coweightGram_eq_smul cartanMatrix_F4 normalisedSymmetriser_F4 coweightGramMatrix_F4 gramOfCartan_normalisedSymmetriser_mul_coweightGramMatrix_F4 exists_eq_smul_normalisedSymmetriser_F4 s hs

/-- With the normalised symmetriser the Gram matrix of fundamental coweights is `coweightGramMatrix_F4`. -/
lemma coweightGram_normalisedSymmetriser_eq_F4 : coweightGram cartanMatrix_F4 normalisedSymmetriser_F4 = coweightGramMatrix_F4 :=
  coweightGram_eq_of_gramOfCartan_mul_eq_one cartanMatrix_F4 normalisedSymmetriser_F4 coweightGramMatrix_F4 gramOfCartan_normalisedSymmetriser_mul_coweightGramMatrix_F4

/-! ### Type E6 -/

/-- The Cartan matrix of `E6`, indexed by `Fin 6`. -/
def cartanMatrix_E6 : Matrix (Fin 6) (Fin 6) ℤ := CartanMatrix.E 6

lemma cartanMatrix_E6_eq : cartanMatrix_E6 = (!![2, 0, -1, 0, 0, 0;
    0, 2, 0, -1, 0, 0;
    -1, 0, 2, -1, 0, 0;
    0, -1, -1, 2, -1, 0;
    0, 0, 0, -1, 2, -1;
    0, 0, 0, 0, -1, 2] : Matrix (Fin 6) (Fin 6) ℤ) := by
  exact CartanMatrix.E_six_eq

def highestRootCoeffData_E6 : Fin 6 → ℕ := ![1, 2, 2, 3, 2, 1]

lemma highestRootCoeff_eq_highestRootCoeffData_E6 : E6.highestRootCoeff = highestRootCoeffData_E6 := rfl

/-- The normalised symmetriser for E6: long roots have `s = 1`. -/
def normalisedSymmetriser_E6 : Fin 6 → ℚ := fun _ => 1

lemma isCartanSymmetriser_normalisedSymmetriser_E6 : IsCartanSymmetriser cartanMatrix_E6 normalisedSymmetriser_E6 := by
  refine ⟨?_, ?_⟩
  · intro i; fin_cases i <;> simp [normalisedSymmetriser_E6]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [normalisedSymmetriser_E6, cartanMatrix_E6_eq] <;> norm_num

lemma exists_eq_smul_normalisedSymmetriser_E6 (s : Fin 6 → ℚ) (hs : IsCartanSymmetriser cartanMatrix_E6 s) :
    ∃ c : ℚ, 0 < c ∧ s = c • normalisedSymmetriser_E6 := by
  obtain ⟨hpos, hsym⟩ := hs
  refine ⟨s 0, hpos _, ?_⟩
  have e0_2 := hsym 0 2
  simp [cartanMatrix_E6_eq] at e0_2
  have e1_3 := hsym 1 3
  simp [cartanMatrix_E6_eq] at e1_3
  have e2_3 := hsym 2 3
  simp [cartanMatrix_E6_eq] at e2_3
  have e3_4 := hsym 3 4
  simp [cartanMatrix_E6_eq] at e3_4
  have e4_5 := hsym 4 5
  simp [cartanMatrix_E6_eq] at e4_5
  funext i
  fin_cases i <;> simp [normalisedSymmetriser_E6] <;> linarith

def coweightGramMatrix_E6 : Matrix (Fin 6) (Fin 6) ℚ := !![(4/3 : ℚ), 1, (5/3 : ℚ), 2, (4/3 : ℚ), (2/3 : ℚ);
    1, 2, 2, 3, 2, 1;
    (5/3 : ℚ), 2, (10/3 : ℚ), 4, (8/3 : ℚ), (4/3 : ℚ);
    2, 3, 4, 6, 4, 2;
    (4/3 : ℚ), 2, (8/3 : ℚ), 4, (10/3 : ℚ), (5/3 : ℚ);
    (2/3 : ℚ), 1, (4/3 : ℚ), 2, (5/3 : ℚ), (4/3 : ℚ)]

lemma gramOfCartan_normalisedSymmetriser_mul_coweightGramMatrix_E6 : gramOfCartan cartanMatrix_E6 normalisedSymmetriser_E6 * coweightGramMatrix_E6 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gramOfCartan, Matrix.mul_apply, Fin.sum_univ_succ, normalisedSymmetriser_E6, coweightGramMatrix_E6, cartanMatrix_E6_eq] <;> norm_num

lemma exists_coweightGram_eq_smul_coweightGramMatrix_E6 (s : Fin 6 → ℚ) (hs : IsCartanSymmetriser cartanMatrix_E6 s) :
    ∃ c : ℚ, 0 < c ∧ coweightGram cartanMatrix_E6 s = c • coweightGramMatrix_E6 :=
  coweightGram_eq_smul cartanMatrix_E6 normalisedSymmetriser_E6 coweightGramMatrix_E6 gramOfCartan_normalisedSymmetriser_mul_coweightGramMatrix_E6 exists_eq_smul_normalisedSymmetriser_E6 s hs

/-- With the normalised symmetriser the Gram matrix of fundamental coweights is `coweightGramMatrix_E6`. -/
lemma coweightGram_normalisedSymmetriser_eq_E6 : coweightGram cartanMatrix_E6 normalisedSymmetriser_E6 = coweightGramMatrix_E6 :=
  coweightGram_eq_of_gramOfCartan_mul_eq_one cartanMatrix_E6 normalisedSymmetriser_E6 coweightGramMatrix_E6 gramOfCartan_normalisedSymmetriser_mul_coweightGramMatrix_E6

/-! ### Type E7 -/

/-- The Cartan matrix of `E7`, indexed by `Fin 7`. -/
def cartanMatrix_E7 : Matrix (Fin 7) (Fin 7) ℤ := CartanMatrix.E 7

lemma cartanMatrix_E7_eq : cartanMatrix_E7 = (!![2, 0, -1, 0, 0, 0, 0;
    0, 2, 0, -1, 0, 0, 0;
    -1, 0, 2, -1, 0, 0, 0;
    0, -1, -1, 2, -1, 0, 0;
    0, 0, 0, -1, 2, -1, 0;
    0, 0, 0, 0, -1, 2, -1;
    0, 0, 0, 0, 0, -1, 2] : Matrix (Fin 7) (Fin 7) ℤ) := by
  exact CartanMatrix.E_seven_eq

def highestRootCoeffData_E7 : Fin 7 → ℕ := ![2, 2, 3, 4, 3, 2, 1]

lemma highestRootCoeff_eq_highestRootCoeffData_E7 : E7.highestRootCoeff = highestRootCoeffData_E7 := rfl

/-- The normalised symmetriser for E7: long roots have `s = 1`. -/
def normalisedSymmetriser_E7 : Fin 7 → ℚ := fun _ => 1

lemma isCartanSymmetriser_normalisedSymmetriser_E7 : IsCartanSymmetriser cartanMatrix_E7 normalisedSymmetriser_E7 := by
  refine ⟨?_, ?_⟩
  · intro i; fin_cases i <;> simp [normalisedSymmetriser_E7]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [normalisedSymmetriser_E7, cartanMatrix_E7_eq] <;> norm_num

lemma exists_eq_smul_normalisedSymmetriser_E7 (s : Fin 7 → ℚ) (hs : IsCartanSymmetriser cartanMatrix_E7 s) :
    ∃ c : ℚ, 0 < c ∧ s = c • normalisedSymmetriser_E7 := by
  obtain ⟨hpos, hsym⟩ := hs
  refine ⟨s 0, hpos _, ?_⟩
  have e0_2 := hsym 0 2
  simp [cartanMatrix_E7_eq] at e0_2
  have e1_3 := hsym 1 3
  simp [cartanMatrix_E7_eq] at e1_3
  have e2_3 := hsym 2 3
  simp [cartanMatrix_E7_eq] at e2_3
  have e3_4 := hsym 3 4
  simp [cartanMatrix_E7_eq] at e3_4
  have e4_5 := hsym 4 5
  simp [cartanMatrix_E7_eq] at e4_5
  have e5_6 := hsym 5 6
  simp [cartanMatrix_E7_eq] at e5_6
  funext i
  fin_cases i <;> simp [normalisedSymmetriser_E7] <;> linarith

def coweightGramMatrix_E7 : Matrix (Fin 7) (Fin 7) ℚ := !![2, 2, 3, 4, 3, 2, 1;
    2, (7/2 : ℚ), 4, 6, (9/2 : ℚ), 3, (3/2 : ℚ);
    3, 4, 6, 8, 6, 4, 2;
    4, 6, 8, 12, 9, 6, 3;
    3, (9/2 : ℚ), 6, 9, (15/2 : ℚ), 5, (5/2 : ℚ);
    2, 3, 4, 6, 5, 4, 2;
    1, (3/2 : ℚ), 2, 3, (5/2 : ℚ), 2, (3/2 : ℚ)]

lemma gramOfCartan_normalisedSymmetriser_mul_coweightGramMatrix_E7 : gramOfCartan cartanMatrix_E7 normalisedSymmetriser_E7 * coweightGramMatrix_E7 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gramOfCartan, Matrix.mul_apply, Fin.sum_univ_succ, normalisedSymmetriser_E7, coweightGramMatrix_E7, cartanMatrix_E7_eq] <;> norm_num

lemma exists_coweightGram_eq_smul_coweightGramMatrix_E7 (s : Fin 7 → ℚ) (hs : IsCartanSymmetriser cartanMatrix_E7 s) :
    ∃ c : ℚ, 0 < c ∧ coweightGram cartanMatrix_E7 s = c • coweightGramMatrix_E7 :=
  coweightGram_eq_smul cartanMatrix_E7 normalisedSymmetriser_E7 coweightGramMatrix_E7 gramOfCartan_normalisedSymmetriser_mul_coweightGramMatrix_E7 exists_eq_smul_normalisedSymmetriser_E7 s hs

/-- With the normalised symmetriser the Gram matrix of fundamental coweights is `coweightGramMatrix_E7`. -/
lemma coweightGram_normalisedSymmetriser_eq_E7 : coweightGram cartanMatrix_E7 normalisedSymmetriser_E7 = coweightGramMatrix_E7 :=
  coweightGram_eq_of_gramOfCartan_mul_eq_one cartanMatrix_E7 normalisedSymmetriser_E7 coweightGramMatrix_E7 gramOfCartan_normalisedSymmetriser_mul_coweightGramMatrix_E7

/-! ### Type E8 -/

/-- The Cartan matrix of `E8`, indexed by `Fin 8`. -/
def cartanMatrix_E8 : Matrix (Fin 8) (Fin 8) ℤ := CartanMatrix.E 8

lemma cartanMatrix_E8_eq : cartanMatrix_E8 = (!![2, 0, -1, 0, 0, 0, 0, 0;
    0, 2, 0, -1, 0, 0, 0, 0;
    -1, 0, 2, -1, 0, 0, 0, 0;
    0, -1, -1, 2, -1, 0, 0, 0;
    0, 0, 0, -1, 2, -1, 0, 0;
    0, 0, 0, 0, -1, 2, -1, 0;
    0, 0, 0, 0, 0, -1, 2, -1;
    0, 0, 0, 0, 0, 0, -1, 2] : Matrix (Fin 8) (Fin 8) ℤ) := by
  exact CartanMatrix.E_eight_eq

def highestRootCoeffData_E8 : Fin 8 → ℕ := ![2, 3, 4, 6, 5, 4, 3, 2]

lemma highestRootCoeff_eq_highestRootCoeffData_E8 : E8.highestRootCoeff = highestRootCoeffData_E8 := rfl

/-- The normalised symmetriser for E8: long roots have `s = 1`. -/
def normalisedSymmetriser_E8 : Fin 8 → ℚ := fun _ => 1

lemma isCartanSymmetriser_normalisedSymmetriser_E8 : IsCartanSymmetriser cartanMatrix_E8 normalisedSymmetriser_E8 := by
  refine ⟨?_, ?_⟩
  · intro i; fin_cases i <;> simp [normalisedSymmetriser_E8]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [normalisedSymmetriser_E8, cartanMatrix_E8_eq] <;> norm_num

lemma exists_eq_smul_normalisedSymmetriser_E8 (s : Fin 8 → ℚ) (hs : IsCartanSymmetriser cartanMatrix_E8 s) :
    ∃ c : ℚ, 0 < c ∧ s = c • normalisedSymmetriser_E8 := by
  obtain ⟨hpos, hsym⟩ := hs
  refine ⟨s 0, hpos _, ?_⟩
  have e0_2 := hsym 0 2
  simp [cartanMatrix_E8_eq] at e0_2
  have e1_3 := hsym 1 3
  simp [cartanMatrix_E8_eq] at e1_3
  have e2_3 := hsym 2 3
  simp [cartanMatrix_E8_eq] at e2_3
  have e3_4 := hsym 3 4
  simp [cartanMatrix_E8_eq] at e3_4
  have e4_5 := hsym 4 5
  simp [cartanMatrix_E8_eq] at e4_5
  have e5_6 := hsym 5 6
  simp [cartanMatrix_E8_eq] at e5_6
  have e6_7 := hsym 6 7
  simp [cartanMatrix_E8_eq] at e6_7
  funext i
  fin_cases i <;> simp [normalisedSymmetriser_E8] <;> linarith

def coweightGramMatrix_E8 : Matrix (Fin 8) (Fin 8) ℚ := !![4, 5, 7, 10, 8, 6, 4, 2;
    5, 8, 10, 15, 12, 9, 6, 3;
    7, 10, 14, 20, 16, 12, 8, 4;
    10, 15, 20, 30, 24, 18, 12, 6;
    8, 12, 16, 24, 20, 15, 10, 5;
    6, 9, 12, 18, 15, 12, 8, 4;
    4, 6, 8, 12, 10, 8, 6, 3;
    2, 3, 4, 6, 5, 4, 3, 2]

lemma gramOfCartan_normalisedSymmetriser_mul_coweightGramMatrix_E8 : gramOfCartan cartanMatrix_E8 normalisedSymmetriser_E8 * coweightGramMatrix_E8 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gramOfCartan, Matrix.mul_apply, Fin.sum_univ_succ, normalisedSymmetriser_E8, coweightGramMatrix_E8, cartanMatrix_E8_eq] <;> norm_num

lemma exists_coweightGram_eq_smul_coweightGramMatrix_E8 (s : Fin 8 → ℚ) (hs : IsCartanSymmetriser cartanMatrix_E8 s) :
    ∃ c : ℚ, 0 < c ∧ coweightGram cartanMatrix_E8 s = c • coweightGramMatrix_E8 :=
  coweightGram_eq_smul cartanMatrix_E8 normalisedSymmetriser_E8 coweightGramMatrix_E8 gramOfCartan_normalisedSymmetriser_mul_coweightGramMatrix_E8 exists_eq_smul_normalisedSymmetriser_E8 s hs

/-- With the normalised symmetriser the Gram matrix of fundamental coweights is `coweightGramMatrix_E8`. -/
lemma coweightGram_normalisedSymmetriser_eq_E8 : coweightGram cartanMatrix_E8 normalisedSymmetriser_E8 = coweightGramMatrix_E8 :=
  coweightGram_eq_of_gramOfCartan_mul_eq_one cartanMatrix_E8 normalisedSymmetriser_E8 coweightGramMatrix_E8 gramOfCartan_normalisedSymmetriser_mul_coweightGramMatrix_E8

end SimpleDynkinType
end GroupScheme
end AlgebraicGeometry
