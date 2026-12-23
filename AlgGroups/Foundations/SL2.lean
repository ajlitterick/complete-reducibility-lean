/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Foundations.Linear
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The coordinate ring of `SL₂`

Let `R` be a commutative ring and `S = SLHopf R (Fin 2) = R[X_{ij}, det⁻¹] ⧸ (det X - 1)`, with
coordinate functions `x₀₀, x₀₁, x₁₀, x₁₁` (`SL2.coord R i j`). We give an elementary description of
`S`, using the big cell `D(x₀₀)`: every `g ∈ SL₂` with `g₀₀` invertible factors uniquely as
`g = y(b) · diag(t, t⁻¹) · x(a) = [[t, ta], [bt, bta + t⁻¹]]`.

## Main results

* `SL2.coord_det`: `x₀₀ x₁₁ - x₀₁ x₁₀ = 1` in `S`.
* `SL2.lift`, `SL2.lift_coord`, `SL2.algHom_ext`: `R`-algebra maps `S → T` are the same as
  matrices in `SL₂(T)`.
* `SL2.mvQuotEquiv`: `S ≃ₐ[R] R[X₀₀, X₀₁, X₁₀, X₁₁] ⧸ (X₀₀ X₁₁ - X₀₁ X₁₀ - 1)`.
* `SL2.instFiniteType`: `S` is of finite type over `R`.
* `SL2.cellMap`: the comorphism `S → CellRing R = R[t, a, b][t⁻¹]` of the big cell
  `(t, a, b) ↦ y(b) diag(t, t⁻¹) x(a)`, and `SL2.bigCellEquiv`: it induces
  `S[1/x₀₀] ≃ₐ[R] R[t, a, b][t⁻¹]` (Laurent in `t`).
* `SL2.leftMulW`: the automorphism of `S` given by left translation by `w = [[0, 1], [-1, 0]]`;
  it maps `x₀₀ ↦ x₁₀`, so the second chart `D(x₁₀) = w · D(x₀₀)` is `cellMap ∘ leftMulW.symm`
  (`SL2.cellMap_leftMulW_symm_coord_one_zero`).
* `SL2.span_coord_eq_top`, `SL2.isCoprime_coord`: `(x₀₀, x₁₀) = (1)` in `S`.
* For `R` a domain: `SL2.cellMap_injective`, `SL2.instIsDomain` (hence `S` is reduced),
  `SL2.coord_mem_nonZeroDivisors`, and the gluing lemma
  `SL2.exists_eq_algebraMap_of_mul_pow_mem`: `S = S[1/x₀₀] ∩ S[1/x₁₀]` inside `Frac S`.
-/

universe u

namespace AlgebraicGeometry

namespace GroupScheme

namespace SL2

open MvPolynomial

variable (R : Type u) [CommRing R]

/-- The coordinate function `x_{ij}` on `SL₂`, an element of `SLHopf R (Fin 2)`. -/
noncomputable def coord (i j : Fin 2) : SLHopf R (Fin 2) :=
  Ideal.Quotient.mk (slIdeal R (Fin 2)) (glX R (Fin 2) i j)

lemma mk_detPoly :
    Ideal.Quotient.mk (slIdeal R (Fin 2)) (matToGL R (Fin 2) (detPoly R (Fin 2))) = 1 := by
  rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

/-- The defining relation `x₀₀ x₁₁ - x₀₁ x₁₀ = 1`. -/
lemma coord_det :
    coord R 0 0 * coord R 1 1 - coord R 0 1 * coord R 1 0 = 1 := by
  have h := mk_detPoly R
  rw [← glGenericMatrix_det, Matrix.det_fin_two] at h
  simp only [map_sub, map_mul] at h
  exact h

variable {R}

section Lift

variable {T : Type*} [CommRing T] [Algebra R T]

lemma aeval_detPoly (M : Matrix (Fin 2) (Fin 2) T) :
    MvPolynomial.aeval (fun p : Fin 2 × Fin 2 => M p.1 p.2) (detPoly R (Fin 2)) = M.det := by
  calc (MvPolynomial.aeval fun p : Fin 2 × Fin 2 => M p.1 p.2) (detPoly R (Fin 2))
      = ((MvPolynomial.aeval fun p : Fin 2 × Fin 2 => M p.1 p.2).toRingHom.mapMatrix
          (genericMatrix R (Fin 2))).det := RingHom.map_det _ _
    _ = M.det := by congr 1; ext i j; simp [genericMatrix]

/-- The `R`-algebra map `S → T` corresponding to a matrix `M ∈ SL₂(T)`: `x_{ij} ↦ M_{ij}`. -/
noncomputable def lift (M : Matrix (Fin 2) (Fin 2) T) (hM : M.det = 1) :
    SLHopf R (Fin 2) →ₐ[R] T :=
  Ideal.Quotient.liftₐ (slIdeal R (Fin 2))
    (glLift R (Fin 2) (MvPolynomial.aeval fun p : Fin 2 × Fin 2 => M p.1 p.2)
      (by rw [aeval_detPoly, hM]; exact isUnit_one))
    (by
      intro a ha
      rw [slIdeal, Ideal.mem_span_singleton] at ha
      obtain ⟨c, rfl⟩ := ha
      have hd : glLift R (Fin 2) (MvPolynomial.aeval fun p : Fin 2 × Fin 2 => M p.1 p.2)
          (by rw [aeval_detPoly, hM]; exact isUnit_one) (matToGL R (Fin 2) (detPoly R (Fin 2))) =
          1 := by
        rw [glLift_matToGL, aeval_detPoly, hM]
      rw [map_mul, map_sub, map_one, hd, sub_self, zero_mul])

@[simp]
lemma lift_coord (M : Matrix (Fin 2) (Fin 2) T) (hM : M.det = 1) (i j : Fin 2) :
    lift M hM (coord R i j) = M i j := by
  show glLift R (Fin 2) (MvPolynomial.aeval fun p : Fin 2 × Fin 2 => M p.1 p.2)
    (by rw [aeval_detPoly, hM]; exact isUnit_one) (matToGL R (Fin 2) (X (i, j))) = M i j
  rw [glLift_matToGL, aeval_X]

lemma algHom_ext {f g : SLHopf R (Fin 2) →ₐ[R] T}
    (h : ∀ i j : Fin 2, f (coord R i j) = g (coord R i j)) : f = g :=
  Ideal.Quotient.algHom_ext R (glHopf_algHom_ext R (Fin 2) h)

end Lift

/-! ### Presentation by generators and one relation -/

section Presentation

variable (R)

/-- The polynomial `X₀₀ X₁₁ - X₀₁ X₁₀ - 1` cutting out `SL₂` in `𝔸⁴`. -/
noncomputable def detMinusOne : MvPolynomial (Fin 2 × Fin 2) R :=
  X (0, 0) * X (1, 1) - X (0, 1) * X (1, 0) - 1

/-- The ideal `(X₀₀ X₁₁ - X₀₁ X₁₀ - 1)`. -/
noncomputable abbrev detIdeal : Ideal (MvPolynomial (Fin 2 × Fin 2) R) :=
  Ideal.span {detMinusOne R}

/-- `S → R[X_{ij}] ⧸ (det - 1)`. -/
noncomputable def toMvQuot : SLHopf R (Fin 2) →ₐ[R] MvPolynomial (Fin 2 × Fin 2) R ⧸ detIdeal R :=
  lift (Matrix.of fun i j => Ideal.Quotient.mk (detIdeal R) (X (i, j))) (by
    rw [Matrix.det_fin_two]
    have h : Ideal.Quotient.mk (detIdeal R) (detMinusOne R) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    simp only [detMinusOne, map_sub, map_mul, map_one] at h
    simp only [Matrix.of_apply]
    linear_combination h)

/-- `R[X_{ij}] ⧸ (det - 1) → S`. -/
noncomputable def ofMvQuot : MvPolynomial (Fin 2 × Fin 2) R ⧸ detIdeal R →ₐ[R] SLHopf R (Fin 2) :=
  Ideal.Quotient.liftₐ (detIdeal R) (aeval fun p : Fin 2 × Fin 2 => coord R p.1 p.2) (by
    intro a ha
    rw [Ideal.mem_span_singleton] at ha
    obtain ⟨c, rfl⟩ := ha
    simp only [detMinusOne, map_mul, map_sub, map_one, aeval_X]
    rw [coord_det, sub_self, zero_mul])

@[simp]
lemma ofMvQuot_mk_X (i j : Fin 2) :
    ofMvQuot R (Ideal.Quotient.mk (detIdeal R) (X (i, j))) = coord R i j := by
  show aeval (fun p : Fin 2 × Fin 2 => coord R p.1 p.2) (X (i, j)) = coord R i j
  exact aeval_X _ _

@[simp]
lemma toMvQuot_coord (i j : Fin 2) :
    toMvQuot R (coord R i j) = Ideal.Quotient.mk (detIdeal R) (X (i, j)) := by
  simp [toMvQuot]

/-- `SLHopf R (Fin 2) ≃ₐ[R] R[X₀₀, X₀₁, X₁₀, X₁₁] ⧸ (X₀₀ X₁₁ - X₀₁ X₁₀ - 1)`. -/
noncomputable def mvQuotEquiv :
    SLHopf R (Fin 2) ≃ₐ[R] MvPolynomial (Fin 2 × Fin 2) R ⧸ detIdeal R :=
  AlgEquiv.ofAlgHom (toMvQuot R) (ofMvQuot R)
    (by
      apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext
      rintro ⟨i, j⟩
      simp)
    (by
      apply algHom_ext
      intro i j
      simp)

@[simp]
lemma mvQuotEquiv_coord (i j : Fin 2) :
    mvQuotEquiv R (coord R i j) = Ideal.Quotient.mk (detIdeal R) (X (i, j)) := by
  simp [mvQuotEquiv]

instance instFiniteType : Algebra.FiniteType R (SLHopf R (Fin 2)) :=
  Algebra.FiniteType.equiv inferInstance (mvQuotEquiv R).symm

end Presentation

/-! ### Left translation by `w = [[0, 1], [-1, 0]]` -/

section LeftMulW

variable (R)

/-- The comorphism of `g ↦ w⁻¹ g` (`w⁻¹ = [[0, -1], [1, 0]]`). -/
noncomputable def leftMulWInvHom : SLHopf R (Fin 2) →ₐ[R] SLHopf R (Fin 2) :=
  lift !![-coord R 1 0, -coord R 1 1; coord R 0 0, coord R 0 1] (by
    rw [Matrix.det_fin_two_of]; linear_combination coord_det R)

/-- The comorphism of `g ↦ w g` (`w = [[0, 1], [-1, 0]]`). -/
noncomputable def leftMulWHom : SLHopf R (Fin 2) →ₐ[R] SLHopf R (Fin 2) :=
  lift !![coord R 1 0, coord R 1 1; -coord R 0 0, -coord R 0 1] (by
    rw [Matrix.det_fin_two_of]; linear_combination coord_det R)

/-- Left translation by `w = [[0, 1], [-1, 0]]` on `SL₂`, as an automorphism of `S`:
`x₀₀ ↦ x₁₀, x₀₁ ↦ x₁₁, x₁₀ ↦ -x₀₀, x₁₁ ↦ -x₀₁` (since `w g = [[g₁₀, g₁₁], [-g₀₀, -g₀₁]]`). -/
noncomputable def leftMulW : SLHopf R (Fin 2) ≃ₐ[R] SLHopf R (Fin 2) :=
  AlgEquiv.ofAlgHom (leftMulWHom R) (leftMulWInvHom R)
    (by
      apply algHom_ext; intro i j
      fin_cases i <;> fin_cases j <;> simp [leftMulWHom, leftMulWInvHom])
    (by
      apply algHom_ext; intro i j
      fin_cases i <;> fin_cases j <;> simp [leftMulWHom, leftMulWInvHom])

@[simp] lemma leftMulW_coord_zero_zero : leftMulW R (coord R 0 0) = coord R 1 0 := by
  simp [leftMulW, leftMulWHom]
@[simp] lemma leftMulW_coord_zero_one : leftMulW R (coord R 0 1) = coord R 1 1 := by
  simp [leftMulW, leftMulWHom]
@[simp] lemma leftMulW_coord_one_zero : leftMulW R (coord R 1 0) = -coord R 0 0 := by
  simp [leftMulW, leftMulWHom]
@[simp] lemma leftMulW_coord_one_one : leftMulW R (coord R 1 1) = -coord R 0 1 := by
  simp [leftMulW, leftMulWHom]
@[simp] lemma leftMulW_symm_coord_zero_zero : (leftMulW R).symm (coord R 0 0) = -coord R 1 0 := by
  simp [leftMulW, leftMulWInvHom]
@[simp] lemma leftMulW_symm_coord_zero_one : (leftMulW R).symm (coord R 0 1) = -coord R 1 1 := by
  simp [leftMulW, leftMulWInvHom]
@[simp] lemma leftMulW_symm_coord_one_zero : (leftMulW R).symm (coord R 1 0) = coord R 0 0 := by
  simp [leftMulW, leftMulWInvHom]
@[simp] lemma leftMulW_symm_coord_one_one : (leftMulW R).symm (coord R 1 1) = coord R 0 1 := by
  simp [leftMulW, leftMulWInvHom]

end LeftMulW

/-! ### `(x₀₀, x₁₀) = (1)` -/

section Comaximal

variable (R)

lemma isCoprime_coord : IsCoprime (coord R 0 0) (coord R 1 0) :=
  ⟨coord R 1 1, -coord R 0 1, by linear_combination coord_det R⟩

lemma span_coord_eq_top : Ideal.span {coord R 0 0, coord R 1 0} = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  obtain ⟨u, v, h⟩ := isCoprime_coord R
  rw [← h]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

/-- If `x₀₀ⁿ s = 0` and `x₁₀ᵐ s = 0` then `s = 0`. -/
lemma eq_zero_of_pow_mul_eq_zero {s : SLHopf R (Fin 2)} {n m : ℕ}
    (h0 : coord R 0 0 ^ n * s = 0) (h1 : coord R 1 0 ^ m * s = 0) : s = 0 := by
  obtain ⟨u, v, h⟩ := (isCoprime_coord R).pow (m := n) (n := m)
  calc s = (u * coord R 0 0 ^ n + v * coord R 1 0 ^ m) * s := by rw [h, one_mul]
    _ = 0 := by linear_combination u * h0 + v * h1

end Comaximal

/-! ### The big cell -/

section BigCell

variable (R)

/-- The coordinate ring `R[t, a, b][t⁻¹]` of the big cell `𝔾ₘ × 𝔾ₐ × 𝔾ₐ`, as the localisation of
`R[X₀, X₁, X₂]` (with `t = X₀`, `a = X₁`, `b = X₂`) away from `X₀`. -/
abbrev CellRing := Localization.Away (X 0 : MvPolynomial (Fin 3) R)

/-- The coordinate `t` on the big cell. -/
noncomputable def cellT : CellRing R := algebraMap (MvPolynomial (Fin 3) R) (CellRing R) (X 0)
/-- The coordinate `a` on the big cell (the `x(a)` factor). -/
noncomputable def cellA : CellRing R := algebraMap (MvPolynomial (Fin 3) R) (CellRing R) (X 1)
/-- The coordinate `b` on the big cell (the `y(b)` factor). -/
noncomputable def cellB : CellRing R := algebraMap (MvPolynomial (Fin 3) R) (CellRing R) (X 2)
/-- `t⁻¹` on the big cell. -/
noncomputable def cellTInv : CellRing R := IsLocalization.Away.invSelf (X 0 : MvPolynomial (Fin 3) R)

lemma cellT_mul_cellTInv : cellT R * cellTInv R = 1 :=
  IsLocalization.Away.mul_invSelf _

/-- The matrix `y(b) · diag(t, t⁻¹) · x(a) = [[t, ta], [bt, bta + t⁻¹]]`. -/
noncomputable def cellMatrix : Matrix (Fin 2) (Fin 2) (CellRing R) :=
  !![cellT R, cellT R * cellA R; cellB R * cellT R, cellB R * cellT R * cellA R + cellTInv R]

lemma cellMatrix_eq :
    cellMatrix R = !![1, 0; cellB R, 1] * !![cellT R, 0; 0, cellTInv R] * !![1, cellA R; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cellMatrix, Matrix.mul_apply, Fin.sum_univ_two]

lemma cellMatrix_det : (cellMatrix R).det = 1 := by
  rw [cellMatrix, Matrix.det_fin_two_of]; linear_combination cellT_mul_cellTInv R

/-- The comorphism `S → R[t, a, b][t⁻¹]` of the big cell map `(t, a, b) ↦ y(b) diag(t, t⁻¹) x(a)`:
`x₀₀ ↦ t, x₀₁ ↦ ta, x₁₀ ↦ bt, x₁₁ ↦ bta + t⁻¹`. -/
noncomputable def cellMap : SLHopf R (Fin 2) →ₐ[R] CellRing R :=
  lift (cellMatrix R) (cellMatrix_det R)

@[simp] lemma cellMap_coord_zero_zero : cellMap R (coord R 0 0) = cellT R := by
  simp [cellMap, cellMatrix]
@[simp] lemma cellMap_coord_zero_one : cellMap R (coord R 0 1) = cellT R * cellA R := by
  simp [cellMap, cellMatrix]
@[simp] lemma cellMap_coord_one_zero : cellMap R (coord R 1 0) = cellB R * cellT R := by
  simp [cellMap, cellMatrix]
@[simp] lemma cellMap_coord_one_one :
    cellMap R (coord R 1 1) = cellB R * cellT R * cellA R + cellTInv R := by
  simp [cellMap, cellMatrix]

/-- The second chart: `cellMap ∘ (left translation by w⁻¹)` sends `x₁₀ ↦ t`. -/
lemma cellMap_leftMulW_symm_coord_one_zero :
    cellMap R ((leftMulW R).symm (coord R 1 0)) = cellT R := by simp

lemma cellMap_leftMulW_symm_coord_zero_zero :
    cellMap R ((leftMulW R).symm (coord R 0 0)) = -(cellB R * cellT R) := by simp

/-- `S[1/x₀₀]`, the coordinate ring of the big cell `D(x₀₀) ⊆ SL₂`. -/
abbrev CellLoc := Localization.Away (coord R 0 0)

lemma isUnit_cellT : IsUnit (cellT R) :=
  IsLocalization.Away.algebraMap_isUnit _

/-- `S[1/x₀₀] → R[t, a, b][t⁻¹]`, induced by `cellMap`. -/
noncomputable def cellLocMap : CellLoc R →ₐ[R] CellRing R :=
  IsLocalization.Away.liftAlgHom (coord R 0 0) (f := cellMap R)
    (by rw [cellMap_coord_zero_zero]; exact isUnit_cellT R)

@[simp]
lemma cellLocMap_algebraMap (s : SLHopf R (Fin 2)) :
    cellLocMap R (algebraMap _ (CellLoc R) s) = cellMap R s := by
  simp [cellLocMap]

/-- `x₀₀⁻¹ ∈ S[1/x₀₀]`. -/
noncomputable def locInv : CellLoc R := IsLocalization.Away.invSelf (coord R 0 0)

lemma locX_mul_locInv : algebraMap _ (CellLoc R) (coord R 0 0) * locInv R = 1 :=
  IsLocalization.Away.mul_invSelf _

/-- The images of the coordinates in `S[1/x₀₀]`. -/
noncomputable abbrev locX (i j : Fin 2) : CellLoc R := algebraMap _ (CellLoc R) (coord R i j)

lemma locX_det : locX R 0 0 * locX R 1 1 - locX R 0 1 * locX R 1 0 = 1 := by
  simp only [locX, ← map_mul, ← map_sub, coord_det, map_one]

/-- The polynomial part of the inverse: `t ↦ x₀₀, a ↦ x₀₁/x₀₀, b ↦ x₁₀/x₀₀`. -/
noncomputable def cellInvPoly : MvPolynomial (Fin 3) R →ₐ[R] CellLoc R :=
  aeval ![locX R 0 0, locX R 0 1 * locInv R, locX R 1 0 * locInv R]

lemma isUnit_cellInvPoly_X0 : IsUnit (cellInvPoly R (X 0)) := by
  simp only [cellInvPoly, aeval_X, Matrix.cons_val_zero]
  exact IsLocalization.Away.algebraMap_isUnit _

/-- `R[t, a, b][t⁻¹] → S[1/x₀₀]`, the inverse of `cellLocMap`. -/
noncomputable def cellInv : CellRing R →ₐ[R] CellLoc R :=
  IsLocalization.Away.liftAlgHom (X 0 : MvPolynomial (Fin 3) R) (f := cellInvPoly R)
    (isUnit_cellInvPoly_X0 R)

@[simp] lemma cellInv_cellT : cellInv R (cellT R) = locX R 0 0 := by
  simp [cellInv, cellT, cellInvPoly]
@[simp] lemma cellInv_cellA : cellInv R (cellA R) = locX R 0 1 * locInv R := by
  simp [cellInv, cellA, cellInvPoly]
@[simp] lemma cellInv_cellB : cellInv R (cellB R) = locX R 1 0 * locInv R := by
  simp [cellInv, cellB, cellInvPoly]
@[simp] lemma cellInv_cellTInv : cellInv R (cellTInv R) = locInv R := by
  have h : cellInv R (cellT R) * cellInv R (cellTInv R) = 1 := by
    rw [← map_mul, cellT_mul_cellTInv, map_one]
  rw [cellInv_cellT] at h
  linear_combination locInv R * h - cellInv R (cellTInv R) * locX_mul_locInv R

@[simp] lemma cellLocMap_locInv : cellLocMap R (locInv R) = cellTInv R := by
  have h : cellLocMap R (locX R 0 0) * cellLocMap R (locInv R) = 1 := by
    rw [← map_mul, locX_mul_locInv, map_one]
  rw [locX, cellLocMap_algebraMap, cellMap_coord_zero_zero] at h
  linear_combination cellTInv R * h - cellLocMap R (locInv R) * cellT_mul_cellTInv R

/-- **Big cell.** `S[1/x₀₀] ≃ₐ[R] R[t, a, b][t⁻¹]`, sending `x₀₀ ↦ t, x₀₁ ↦ ta, x₁₀ ↦ bt,
x₁₁ ↦ bta + t⁻¹`, with inverse `t ↦ x₀₀, a ↦ x₀₁/x₀₀, b ↦ x₁₀/x₀₀`. -/
noncomputable def bigCellEquiv : CellLoc R ≃ₐ[R] CellRing R :=
  AlgEquiv.ofAlgHom (cellLocMap R) (cellInv R)
    (by
      apply IsLocalization.algHom_ext (Submonoid.powers (X 0 : MvPolynomial (Fin 3) R))
      apply MvPolynomial.algHom_ext
      intro i
      have ht := cellT_mul_cellTInv R
      show cellLocMap R (cellInv R (algebraMap _ _ (X i))) = algebraMap _ _ (X i)
      fin_cases i
      · change cellLocMap R (cellInv R (cellT R)) = cellT R
        rw [cellInv_cellT, locX, cellLocMap_algebraMap, cellMap_coord_zero_zero]
      · change cellLocMap R (cellInv R (cellA R)) = cellA R
        rw [cellInv_cellA, map_mul, cellLocMap_locInv, locX, cellLocMap_algebraMap,
          cellMap_coord_zero_one]
        linear_combination cellA R * ht
      · change cellLocMap R (cellInv R (cellB R)) = cellB R
        rw [cellInv_cellB, map_mul, cellLocMap_locInv, locX, cellLocMap_algebraMap,
          cellMap_coord_one_zero]
        linear_combination cellB R * ht)
    (by
      apply IsLocalization.algHom_ext (Submonoid.powers (coord R 0 0))
      apply algHom_ext
      intro i j
      have hw := locX_mul_locInv R
      have hd := locX_det R
      show cellInv R (cellLocMap R (algebraMap _ (CellLoc R) (coord R i j))) =
        algebraMap _ (CellLoc R) (coord R i j)
      rw [cellLocMap_algebraMap]
      fin_cases i <;> fin_cases j
      · simp
      · simp only [Fin.zero_eta, Fin.mk_one, cellMap_coord_zero_one, map_mul, cellInv_cellT,
          cellInv_cellA]
        linear_combination locX R 0 1 * hw
      · simp only [Fin.zero_eta, Fin.mk_one, cellMap_coord_one_zero, map_mul, cellInv_cellT,
          cellInv_cellB]
        linear_combination locX R 1 0 * hw
      · simp only [Fin.mk_one, cellMap_coord_one_one, map_add, map_mul, cellInv_cellT,
          cellInv_cellA, cellInv_cellB, cellInv_cellTInv]
        linear_combination (locX R 0 1 * locX R 1 0 * locInv R + locX R 1 1) * hw -
          locInv R * hd)

@[simp]
lemma bigCellEquiv_algebraMap (s : SLHopf R (Fin 2)) :
    bigCellEquiv R (algebraMap _ (CellLoc R) s) = cellMap R s :=
  cellLocMap_algebraMap R s

/-- Kernel of `cellMap`: `cellMap s = 0` iff `x₀₀ⁿ s = 0` for some `n`. -/
lemma cellMap_eq_zero_iff (s : SLHopf R (Fin 2)) :
    cellMap R s = 0 ↔ ∃ n : ℕ, coord R 0 0 ^ n * s = 0 := by
  rw [← bigCellEquiv_algebraMap, map_eq_zero_iff _ (bigCellEquiv R).injective,
    IsLocalization.map_eq_zero_iff (Submonoid.powers (coord R 0 0))]
  constructor
  · rintro ⟨⟨_, n, rfl⟩, h⟩; exact ⟨n, h⟩
  · rintro ⟨n, h⟩; exact ⟨⟨_, n, rfl⟩, h⟩

end BigCell

/-! ### `S` is a domain when `R` is -/

section Domain

variable (R) [IsDomain R]

instance : IsDomain (CellRing R) :=
  IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors (X_ne_zero (0 : Fin 3)))

lemma algebraMap_cellRing_injective :
    Function.Injective (algebraMap (MvPolynomial (Fin 3) R) (CellRing R)) :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors (X_ne_zero (0 : Fin 3)))

lemma cellT_ne_zero : cellT R ≠ 0 :=
  (isUnit_cellT R).ne_zero

lemma cellB_mul_cellT_ne_zero : cellB R * cellT R ≠ 0 := by
  rw [cellB, cellT, ← map_mul, Ne, map_eq_zero_iff _ (algebraMap_cellRing_injective R)]
  exact mul_ne_zero (X_ne_zero _) (X_ne_zero _)

/-- `x₀₀` is a non-zero-divisor in `S`. -/
lemma coord_mul_eq_zero {s : SLHopf R (Fin 2)} (h : coord R 0 0 * s = 0) : s = 0 := by
  -- in the first chart `x₀₀ ↦ t ≠ 0`
  have h0 : cellMap R s = 0 := by
    have := congrArg (cellMap R) h
    rw [map_mul, map_zero, cellMap_coord_zero_zero] at this
    exact (mul_eq_zero.mp this).resolve_left (cellT_ne_zero R)
  -- in the second chart `x₀₀ ↦ -bt ≠ 0`
  have h1 : cellMap R ((leftMulW R).symm s) = 0 := by
    have := congrArg (fun z => cellMap R ((leftMulW R).symm z)) h
    simp only [map_mul, map_zero, cellMap_leftMulW_symm_coord_zero_zero] at this
    exact (mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr (cellB_mul_cellT_ne_zero R))
  obtain ⟨n, hn⟩ := (cellMap_eq_zero_iff R s).mp h0
  obtain ⟨m, hm⟩ := (cellMap_eq_zero_iff R _).mp h1
  have hm' : coord R 1 0 ^ m * s = 0 := by
    have := congrArg (leftMulW R) hm
    simpa [map_mul, map_pow] using this
  exact eq_zero_of_pow_mul_eq_zero R hn hm'

/-- The big cell map `S → R[t, a, b][t⁻¹]` is injective. -/
theorem cellMap_injective : Function.Injective (cellMap R) := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  obtain ⟨n, hn⟩ := (cellMap_eq_zero_iff R s).mp hs
  induction n with
  | zero => simpa using hn
  | succ n ih => exact ih (coord_mul_eq_zero R (by rw [← hn]; ring))

/-- `SL₂` is integral: `SLHopf R (Fin 2)` is a domain when `R` is. -/
instance instIsDomain : IsDomain (SLHopf R (Fin 2)) :=
  Function.Injective.isDomain (cellMap R) (cellMap_injective R)

instance instIsReduced : _root_.IsReduced (SLHopf R (Fin 2)) := inferInstance

lemma coord_ne_zero : coord R 0 0 ≠ 0 := fun h => cellT_ne_zero R (by
  rw [← cellMap_coord_zero_zero, h, map_zero])

lemma coord_mem_nonZeroDivisors : coord R 0 0 ∈ nonZeroDivisors (SLHopf R (Fin 2)) :=
  mem_nonZeroDivisors_of_ne_zero (coord_ne_zero R)

omit [IsDomain R] in
/-- `S[1/x₀₀] ∩ S[1/x₁₀] = S` inside `Frac S`: an element of the fraction field which becomes
integral after multiplying by a power of `x₀₀` and by a power of `x₁₀` lies in `S`. -/
theorem exists_eq_algebraMap_of_mul_pow_mem (f : FractionRing (SLHopf R (Fin 2))) {n m : ℕ}
    (h0 : ∃ s, algebraMap (SLHopf R (Fin 2)) (FractionRing (SLHopf R (Fin 2))) (coord R 0 0) ^ n * f =
      algebraMap (SLHopf R (Fin 2)) (FractionRing (SLHopf R (Fin 2))) s)
    (h1 : ∃ s, algebraMap (SLHopf R (Fin 2)) (FractionRing (SLHopf R (Fin 2))) (coord R 1 0) ^ m * f =
      algebraMap (SLHopf R (Fin 2)) (FractionRing (SLHopf R (Fin 2))) s) :
    ∃ s, f = algebraMap (SLHopf R (Fin 2)) (FractionRing (SLHopf R (Fin 2))) s := by
  obtain ⟨s0, hs0⟩ := h0
  obtain ⟨s1, hs1⟩ := h1
  obtain ⟨u, v, h⟩ := (isCoprime_coord R).pow (m := n) (n := m)
  refine ⟨u * s0 + v * s1, ?_⟩
  have h' := congrArg (algebraMap (SLHopf R (Fin 2)) (FractionRing (SLHopf R (Fin 2)))) h
  simp only [map_add, map_mul, map_pow, map_one] at h' ⊢
  rw [← hs0, ← hs1, ← mul_assoc, ← mul_assoc, ← add_mul, h', one_mul]

end Domain

end SL2

end GroupScheme

end AlgebraicGeometry
