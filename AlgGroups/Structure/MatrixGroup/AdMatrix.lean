/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.MatrixGroup.RootSpaces

/-!
# `Ad` of a matrix group is conjugation of matrices

For a bialgebra map `π : GLHopf k n →ₐc[k] A` (e.g. `A = GLHopf k n ⧸ J`), a point `g ∈ A(k)` and a
point derivation `D` of `A`, with `Mg = (g(π X_ij))` and `X = (D(π X_ij))`:

* `ptMatrix_mul`, `ptMatrix_one`, `ptMatrix_inv`: `g ↦ Mg` is a group homomorphism, `M_{g⁻¹} = Mg⁻¹`.
* `Ad_glX`: `(Ad g D)(π X_ij) = (Mg * X * Mg⁻¹)_ij`.
* `glToMatrix_Ad`: for `GL_n` itself, `glToMatrix (Ad g D) = Mg * glToMatrix D * Mg⁻¹`.
* `glToMatrix_map_Ad`: for `G = Spec (GLHopf ⧸ J)`, the same for `Lie G ↪ gl_n`.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped TensorProduct Matrix

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]
  {A : Type u} [CommRing A] [HopfAlgebra k A] (π : GLHopf k n →ₐc[k] A)

/-- The matrix `(g(π X_ij))` of a `k`-point `g` of `A`. -/
noncomputable def ptMatrix (g : WithConv (A →ₐ[k] k)) : Matrix n n k :=
  Matrix.of fun i j => g.ofConv (π (glX k n i j))

lemma ptMatrix_mul (g h : WithConv (A →ₐ[k] k)) :
    ptMatrix π (g * h) = ptMatrix π g * ptMatrix π h := by
  ext i j
  simp only [ptMatrix, Matrix.of_apply, Matrix.mul_apply]
  exact convMul_map_glX π g h i j

lemma ptMatrix_one : ptMatrix π (1 : WithConv (A →ₐ[k] k)) = 1 := by
  ext i j
  simp only [ptMatrix, Matrix.of_apply, Matrix.one_apply]
  have := counit_map_glX π i j
  exact this

lemma ptMatrix_inv_mul (g : WithConv (A →ₐ[k] k)) :
    ptMatrix π g⁻¹ * ptMatrix π g = 1 := by
  rw [← ptMatrix_mul, inv_mul_cancel, ptMatrix_one]

lemma ptMatrix_mul_inv (g : WithConv (A →ₐ[k] k)) :
    ptMatrix π g * ptMatrix π g⁻¹ = 1 := by
  rw [← ptMatrix_mul, mul_inv_cancel, ptMatrix_one]

lemma ptMatrix_inv (g : WithConv (A →ₐ[k] k)) : ptMatrix π g⁻¹ = (ptMatrix π g)⁻¹ :=
  Matrix.inv_eq_right_inv (ptMatrix_mul_inv π g) |>.symm

lemma rightTrans_glX (g : WithConv (A →ₐ[k] k)) (i j : n) :
    rightTransAlgHom g (π (glX k n i j)) =
      ∑ l, π (glX k n i l) * algebraMap k A (g.ofConv (π (glX k n l j))) := by
  have h := congrArg (fun f => f (π (glX k n i j))) (rightTransAlgHom_toLinearMap g)
  simp only [AlgHom.toLinearMap_apply, LinearMap.comp_apply] at h
  rw [h, comul_map_glX]
  simp [Algebra.smul_def, mul_comm]

lemma leftTrans_glX (g : WithConv (A →ₐ[k] k)) (i j : n) :
    leftTransAlgHom g (π (glX k n i j)) =
      ∑ l, algebraMap k A (g.ofConv (π (glX k n i l))) * π (glX k n l j) := by
  have h := congrArg (fun f => f (π (glX k n i j))) (leftTransAlgHom_toLinearMap g)
  simp only [AlgHom.toLinearMap_apply, LinearMap.comp_apply] at h
  rw [h, comul_map_glX]
  simp [Algebra.smul_def]

/-- **`Ad` is matrix conjugation** on the entries `π X_ij`:
`(Ad g D)(π X_ij) = (Mg * X * Mg⁻¹)_ij`, `X = (D(π X_ij))`. -/
theorem Ad_glX (g : WithConv (A →ₐ[k] k)) (D : PointDerivation k A) (i j : n) :
    Ad g D (π (glX k n i j)) =
      (ptMatrix π g * Matrix.of (fun a b => D (π (glX k n a b))) * (ptMatrix π g)⁻¹) i j := by
  rw [← ptMatrix_inv, Ad_apply, conjAlgEquiv_apply, rightTrans_glX, map_sum]
  simp only [map_mul, AlgHom.commutes, leftTrans_glX, Finset.sum_mul, map_sum]
  simp only [Matrix.mul_apply, Matrix.of_apply, ptMatrix, Finset.sum_mul, mul_assoc]
  have key : ∀ (a b : k) (x : A), D (algebraMap k A a * (x * algebraMap k A b)) = a * (D x * b) := by
    intro a b x
    have : algebraMap k A a * (x * algebraMap k A b) = (a * b) • x := by
      rw [Algebra.smul_def, map_mul]; ring
    rw [this, map_smul, smul_eq_mul]; ring
  simp only [key]


/-- Matrix form of `Ad` on `Lie G ↪ gl_n`, `G = Spec A`, for `π : GLHopf k n →ₐc[k] A`. -/
theorem glToMatrix_map_Ad (g : WithConv (A →ₐ[k] k)) (D : PointDerivation k A) :
    PointDerivation.glToMatrix (PointDerivation.map π (Ad g D)) =
      ptMatrix π g * PointDerivation.glToMatrix (PointDerivation.map π D) * (ptMatrix π g)⁻¹ := by
  ext i j
  rw [PointDerivation.glToMatrix_apply, PointDerivation.map_apply, Ad_glX]
  rfl

/-- `glToMatrix (Ad g D) = g X g⁻¹` for `GL_n` itself, `g ∈ GL_n(k)` with matrix `ptMatrix id g`. -/
theorem glToMatrix_Ad (g : WithConv (GLHopf k n →ₐ[k] k)) (D : PointDerivation k (GLHopf k n)) :
    PointDerivation.glToMatrix (Ad g D) =
      ptMatrix (BialgHom.id k (GLHopf k n)) g * PointDerivation.glToMatrix D *
        (ptMatrix (BialgHom.id k (GLHopf k n)) g)⁻¹ := by
  ext i j
  rw [PointDerivation.glToMatrix_apply]
  exact Ad_glX (BialgHom.id k (GLHopf k n)) g D i j

/-- `G = Spec (GLHopf ⧸ J)`: the matrix of `Ad g D` in `Lie G ≤ gl_n`, with `g ∈ G(k)` viewed in
`GL_n(k)` via `pointsComap`, is `g X g⁻¹`. -/
theorem glToMatrix_map_Ad' (g : WithConv (A →ₐ[k] k)) (D : PointDerivation k A) :
    PointDerivation.glToMatrix (PointDerivation.map π (Ad g D)) =
      ptMatrix (BialgHom.id k (GLHopf k n)) (pointsComap π g) *
        PointDerivation.glToMatrix (PointDerivation.map π D) *
        (ptMatrix (BialgHom.id k (GLHopf k n)) (pointsComap π g))⁻¹ := by
  rw [glToMatrix_map_Ad]
  rfl

/-- Weight blocks: conjugation by a diagonal point `diag(c)` scales the `(i,j)` entry by `c_i / c_j`. -/
theorem Ad_glX_diagonal (g : WithConv (A →ₐ[k] k)) (D : PointDerivation k A) (c : n → k)
    (hc : ptMatrix π g = Matrix.diagonal c) (i j : n) :
    Ad g D (π (glX k n i j)) = c i * D (π (glX k n i j)) * (c j)⁻¹ := by
  have hne : ∀ l, c l ≠ 0 := fun l h0 => by
    have := congrFun (congrFun (ptMatrix_mul_inv π g) l) l
    rw [hc, Matrix.diagonal_mul] at this
    simp [h0] at this
  have hinv : (ptMatrix π g)⁻¹ = Matrix.diagonal (fun l => (c l)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hc, Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases h : a = b
    · subst h; simp [hne a]
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  rw [Ad_glX, hinv, hc]
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal]

end GroupScheme
end AlgebraicGeometry
