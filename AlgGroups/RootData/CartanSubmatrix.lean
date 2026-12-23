/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.RootData.DatumPrimes

/-!
# Principal submatrices of the Cartan matrix of a base

For a base `b` of a finite root datum `P` over `ℤ`, every principal submatrix of the Cartan matrix
of `b` has nonzero determinant (over `ℤ` and `ℚ`, and for submatrices indexed by a finset of simple
roots), and `b.cartanMatrix j j' = ⟨α_j, α_{j'}^∨⟩`. Consequently a vector `g` supported on a set
`S` of simple roots with `∑ j, g j * ⟨α_j, α_{j'}^∨⟩ = 0` for all `j' ∈ S` is zero.
-/

open RootPairing

namespace AlgebraicGeometry
namespace GroupScheme

/-! ### principal Cartan submatrices are nonsingular -/

section Submatrix

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι] [DecidableEq ι]

/-- Every principal submatrix of the Cartan matrix of a base of a finite root datum over
`ℤ` has nonzero determinant. -/
theorem cartanMatrix_submatrix_det_ne_zero (P : RootDatum ι X Y) (b : P.Base)
    {κ : Type*} [Fintype κ] [DecidableEq κ] {e : κ → b.support} (he : Function.Injective e) :
    (b.cartanMatrix.submatrix e e).det ≠ 0 :=
  ((isFiniteCartan_cartanMatrix_of_rootDatum P b).submatrix he).det_ne_zero

/-- Over `ℚ`. -/
theorem cartanMatrix_submatrix_det_ne_zero_rat (P : RootDatum ι X Y) (b : P.Base)
    {κ : Type*} [Fintype κ] [DecidableEq κ] {e : κ → b.support} (he : Function.Injective e) :
    ((b.cartanMatrix.submatrix e e).map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
  intro h0
  have h := (Int.castRingHom ℚ).map_det (b.cartanMatrix.submatrix e e)
  rw [RingHom.mapMatrix_apply] at h
  have h1 : (Int.castRingHom ℚ) (b.cartanMatrix.submatrix e e).det = 0 := h.trans h0
  exact cartanMatrix_submatrix_det_ne_zero P b he (by simpa using h1)

/-- Subset form: for `s ⊆ b.support`, the Cartan submatrix on `s` is nonsingular. -/
theorem cartanMatrix_submatrix_subset_det_ne_zero (P : RootDatum ι X Y) (b : P.Base)
    (s : Finset b.support) :
    (b.cartanMatrix.submatrix (Subtype.val : s → b.support) Subtype.val).det ≠ 0 :=
  cartanMatrix_submatrix_det_ne_zero P b Subtype.val_injective

end Submatrix

section Pairing

variable {ι X : Type*} [AddCommGroup X]

/-- `b.cartanMatrix j j' = ⟨α_j, α_{j'}^∨⟩`. -/
lemma _root_.RootPairing.Base.cartanMatrix_eq_pairing {P : RootDatum ι X (X →+ ℤ)} [Finite ι] (b : P.Base)
    (j j' : b.support) : b.cartanMatrix j j' = P.pairing j j' := by
  simp only [RootPairing.Base.cartanMatrix, RootPairing.Base.cartanMatrixIn_def]
  simpa using (P.algebraMap_pairingIn ℤ (j : ι) (j' : ι))

/-- Nondegeneracy of principal Cartan submatrices vector form. -/
lemma _root_.RootPairing.Base.eq_zero_of_forall_pairing_eq_zero {P : RootDatum ι X (X →+ ℤ)} [Finite ι] (b : P.Base)
    (S : Set b.support) (g : b.support → ℤ) (hg : ∀ j, j ∉ S → g j = 0)
    (h : ∀ j' ∈ S, ∑ j, g j * P.pairing j j' = 0) : g = 0 := by
  classical
  let v : S → ℤ := fun j => g j
  have hdet := cartanMatrix_submatrix_det_ne_zero P b
    (e := (Subtype.val : S → b.support)) Subtype.val_injective
  have hv : Matrix.vecMul v (b.cartanMatrix.submatrix (Subtype.val : S → b.support)
      (Subtype.val : S → b.support)) = (0 : S → ℤ) := by
    funext j'
    simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply, Pi.zero_apply, v,
      RootPairing.Base.cartanMatrix_eq_pairing]
    rw [← h j' j'.2]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun j => j ∈ S)
      (fun j => g j * P.pairing (j : ι) (j' : ι))]
    have : ∑ j : {j // j ∉ S}, g j * P.pairing (j : ι) (j' : ι) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hg j j.2, zero_mul]
    rw [this, add_zero]
  have hv0 := Matrix.eq_zero_of_vecMul_eq_zero hdet hv
  funext j
  by_cases hj : j ∈ S
  · exact congrFun hv0 ⟨j, hj⟩
  · exact hg j hj

end Pairing

end GroupScheme
end AlgebraicGeometry
