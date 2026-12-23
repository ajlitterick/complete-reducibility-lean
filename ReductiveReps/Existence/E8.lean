/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.Existence.ChevalleyGroup
import AlgGroups.Structure.MatrixGroup.TypeA
import AlgGroups.RootData.ExceptionalCartanData

/-!
# Existence of the group of type `E₈`

* `formE8`: the root lattice of type `E₈` as a `UnimodularForm 8`. It is positive definite, with an explicit decomposition into squares, and its matrix has an
  explicit inverse.
* `exists_group_E8`: **over every algebraically closed field there is a connected reductive group of type `E₈`, which is simply connected**, for every maximal
  torus. No restriction on the characteristic.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped Matrix

universe u

namespace AlgebraicGeometry
namespace GroupScheme

/-- An integral form whose symmetrisation is the Cartan matrix of type `E₈`. -/
def matE8 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 0, -1, 0, 0, 0, 0, 0;
     0, 1, 0, -1, 0, 0, 0, 0;
     0, 0, 1, -1, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 0, 0, 0;
     0, 0, 0, 0, 1, -1, 0, 0;
     0, 0, 0, 0, 0, 1, -1, 0;
     0, 0, 0, 0, 0, 0, 1, -1;
     0, 0, 0, 0, 0, 0, 0, 1]

/-- The inverse of the Cartan matrix of type `E₈`. -/
def invE8 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![4, 5, 7, 10, 8, 6, 4, 2;
     5, 8, 10, 15, 12, 9, 6, 3;
     7, 10, 14, 20, 16, 12, 8, 4;
     10, 15, 20, 30, 24, 18, 12, 6;
     8, 12, 16, 24, 20, 15, 10, 5;
     6, 9, 12, 18, 15, 12, 8, 4;
     4, 6, 8, 12, 10, 8, 6, 3;
     2, 3, 4, 6, 5, 4, 3, 2]

lemma matE8_add_transpose : matE8 + matE8ᵀ = SimpleDynkinType.cartanMatrixE8 := by rw [SimpleDynkinType.cartanMatrixE8_eq]; decide

lemma matE8_pos (x : Fin 8 → ℤ) (hx : x ≠ 0) : 0 < x ⬝ᵥ (matE8 *ᵥ x) := by
  have h : 120 * (x ⬝ᵥ (matE8 *ᵥ x)) = 30 * (2 * x 0 - x 2) ^ 2 + 10 * (3 * x 2 - 2 * x 3) ^ 2 + 30 * (2 * x 1 - x 3) ^ 2 + 30 * (2 * x 7 - x 6) ^ 2 +
      10 * (3 * x 6 - 2 * x 5) ^ 2 + 5 * (4 * x 5 - 3 * x 4) ^ 2 + 3 * (5 * x 4 - 4 * x 3) ^ 2 + 2 * x 3 ^ 2 := by
    simp [matE8, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; ring
  by_contra hcon
  push Not at hcon
  have h1 := sq_nonneg (2 * x 0 - x 2)
  have h2 := sq_nonneg (3 * x 2 - 2 * x 3)
  have h3 := sq_nonneg (2 * x 1 - x 3)
  have h4 := sq_nonneg (2 * x 7 - x 6)
  have h5 := sq_nonneg (3 * x 6 - 2 * x 5)
  have h6 := sq_nonneg (4 * x 5 - 3 * x 4)
  have h7 := sq_nonneg (5 * x 4 - 4 * x 3)
  have h8 := sq_nonneg (x 3)
  have e8 : x 3 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have e7 : 5 * x 4 - 4 * x 3 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have e6 : 4 * x 5 - 3 * x 4 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have e5 : 3 * x 6 - 2 * x 5 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have e4 : 2 * x 7 - x 6 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have e3 : 2 * x 1 - x 3 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have e2 : 3 * x 2 - 2 * x 3 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have e1 : 2 * x 0 - x 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  refine hx (funext fun i => ?_)
  fin_cases i <;> simp <;> omega

/-- The root lattice of type `E₈`. -/
def formE8 : UnimodularForm 8 where
  E := matE8
  D := invE8
  diag := by decide
  pos := matE8_pos
  le_zero := by decide
  mul_inv := by decide
  conn := by decide +kernel
  exists_adj := by decide

variable (k : Type u) [Field k] [IsAlgClosed k]

/-- **Existence of the simply connected group of type `E₈`** over every algebraically closed field. -/
theorem exists_group_E8 : ∃ (E : Type u) (_ : CommRing E) (_ : HopfAlgebra k E) (_ : Algebra.FiniteType k E) (_ : IsDomain E)
    (hred : IsReductive k (Spec[k] E)), (∃ (I : Ideal E) (_ : I.IsHopfIdeal k) (_ : IsDomain (E ⧸ I)), IsMaxTorusIdeal k E I) ∧
      ∀ (I : Ideal E) (_ : I.IsHopfIdeal k) (_ : IsDomain (E ⧸ I)) (hT : IsMaxTorusIdeal k E I), IsOfDynkinType I hred hT .E8 ∧ IsSimplyConnected I hred hT := by
  have h := isSimplyConnectedOfType_autG formE8 k (t := .E8) (Equiv.refl _) fun i j => congrFun (congrFun matE8_add_transpose i) j
  refine ⟨GLHopf k formE8.Ix ⧸ autIdeal formE8 k, inferInstance, inferInstance, inferInstance, inferInstance, isReductive_autG formE8 k,
    ⟨_, inferInstance, inferInstance, isMaxTorusIdeal_autG formE8 k⟩, fun I _ _ hT => ⟨?_, ?_⟩⟩
  · exact isOfDynkinType_of_isMaxTorus (hT₀ := isMaxTorusIdeal_autG formE8 k) hT h.1
  · exact isSimplyConnected_of_isMaxTorus (hT₀ := isMaxTorusIdeal_autG formE8 k) hT h.2

end GroupScheme
end AlgebraicGeometry
