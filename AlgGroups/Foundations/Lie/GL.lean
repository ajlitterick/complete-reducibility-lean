/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Foundations.Lie.Bracket

/-!
# The Lie algebra of `GL_n` is `gl_n`

For a commutative ring `R` and a finite type `n`, a point derivation `D` of the coordinate Hopf
algebra `GLHopf R n = R[X_{ij}, det⁻¹]` is determined by the matrix `(D(X_{ij}))_{ij}`, and every
matrix arises. Since `Δ(X_{ij}) = Σ_l X_{il} ⊗ X_{lj}`, the convolution product corresponds to the
matrix product, so:

* `PointDerivation.glLieEquiv`: `PointDerivation R (GLHopf R n) ≃ₗ⁅R⁆ Matrix n n R`, sending the
  convolution commutator `⁅D, E⁆` to the matrix commutator `XY - YX`;
* `PointDerivation.glLieEquiv_pPow`: in characteristic `p`, the `p`-map `D ↦ D^{⋆p}` corresponds to
  the matrix power `X ↦ X ^ p`.
-/

universe u

namespace AlgebraicGeometry

namespace GroupScheme

open WithConv TensorProduct

namespace PointDerivation

variable {R : Type u} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The matrix `(F(X_{ij}))_{ij}` of a linear functional `F` on `GLHopf R n`. -/
noncomputable def glConvMatrix (F : WithConv (GLHopf R n →ₗ[R] R)) : Matrix n n R :=
  Matrix.of fun i j => F.ofConv (glX R n i j)

@[simp]
lemma glConvMatrix_apply (F : WithConv (GLHopf R n →ₗ[R] R)) (i j : n) :
    glConvMatrix F i j = F.ofConv (glX R n i j) := rfl

lemma glConvMatrix_mul (F G : WithConv (GLHopf R n →ₗ[R] R)) :
    glConvMatrix (F * G) = glConvMatrix F * glConvMatrix G := by
  ext i j
  rw [glConvMatrix_apply, LinearMap.convMul_def, Matrix.mul_apply]
  change LinearMap.mul' R R (TensorProduct.map F.ofConv G.ofConv
    (glComul R n (glX R n i j))) = _
  rw [glComul_glX, map_sum, map_sum]
  simp

lemma glConvMatrix_one : glConvMatrix (1 : WithConv (GLHopf R n →ₗ[R] R)) = 1 := by
  ext i j
  rw [glConvMatrix_apply, LinearMap.convOne_def]
  change algebraMap R R (glCounit R n (glX R n i j)) = _
  rw [glCounit_glX, Matrix.one_apply]
  simp

lemma glConvMatrix_pow (F : WithConv (GLHopf R n →ₗ[R] R)) (m : ℕ) :
    glConvMatrix (F ^ m) = glConvMatrix F ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, glConvMatrix_one]
  | succ m ih => rw [pow_succ, pow_succ, glConvMatrix_mul, ih]

/-- `D ↦ (D(X_{ij}))_{ij}`, as an `R`-linear map `Lie(GL_n) → Matrix n n R`. -/
noncomputable def glToMatrix : PointDerivation R (GLHopf R n) →ₗ[R] Matrix n n R where
  toFun D := Matrix.of fun i j => D (glX R n i j)
  map_add' D E := by ext i j; simp
  map_smul' t D := by ext i j; simp

@[simp]
lemma glToMatrix_apply (D : PointDerivation R (GLHopf R n)) (i j : n) :
    glToMatrix D i j = D (glX R n i j) := rfl

lemma glToMatrix_eq_glConvMatrix (D : PointDerivation R (GLHopf R n)) :
    glToMatrix D = glConvMatrix (toConvDual D) := rfl

lemma glToMatrix_injective :
    Function.Injective (glToMatrix : PointDerivation R (GLHopf R n) → Matrix n n R) := by
  intro D E h
  have hφ : D.toDualAlgHom = E.toDualAlgHom := by
    apply glHopf_algHom_ext R n
    intro i j
    have hij := congrFun (congrFun h i) j
    simp only [glToMatrix_apply] at hij
    ext
    · rw [toDualAlgHom_fst, toDualAlgHom_fst]
    · rw [toDualAlgHom_snd, toDualAlgHom_snd, hij]
  ext a
  have := congrArg TrivSqZeroExt.snd (AlgHom.congr_fun hφ a)
  rwa [toDualAlgHom_snd, toDualAlgHom_snd] at this

/-- The point derivation with matrix `X`: the `ε`-part of the `R[ε]`-point `I + ε X` of `GL_n`. -/
noncomputable def glOfMatrix (X : Matrix n n R) : PointDerivation R (GLHopf R n) :=
  ofDualAlgHom ((GLHopf.pointsEquiv R (DualNumber R) n).symm (dualOneAddMatrix R X)).ofConv
    (by
      have hval : ∀ i j : n,
          ((GLHopf.pointsEquiv R (DualNumber R) n).symm (dualOneAddMatrix R X)).ofConv
            (glX R n i j) = (1 + X.map (TrivSqZeroExt.inr (R := R) (M := R))) i j := fun i j =>
        congrArg (fun g : Matrix.GeneralLinearGroup n (DualNumber R) =>
          (g : Matrix n n (DualNumber R)) i j)
          (MulEquiv.apply_symm_apply (GLHopf.pointsEquiv R (DualNumber R) n)
            (dualOneAddMatrix R X))
      apply glHopf_algHom_ext R n
      intro i j
      rw [AlgHom.comp_apply, hval]
      change _ = glCounit R n (glX R n i j)
      rw [glCounit_glX]
      by_cases hij : i = j <;> simp [hij])

lemma glToMatrix_glOfMatrix (X : Matrix n n R) : glToMatrix (glOfMatrix X) = X := by
  ext i j
  have hval : ((GLHopf.pointsEquiv R (DualNumber R) n).symm (dualOneAddMatrix R X)).ofConv
      (glX R n i j) = (1 + X.map (TrivSqZeroExt.inr (R := R) (M := R))) i j :=
    congrArg (fun g : Matrix.GeneralLinearGroup n (DualNumber R) =>
      (g : Matrix n n (DualNumber R)) i j)
      (MulEquiv.apply_symm_apply (GLHopf.pointsEquiv R (DualNumber R) n)
        (dualOneAddMatrix R X))
  change TrivSqZeroExt.snd (((GLHopf.pointsEquiv R (DualNumber R) n).symm
    (dualOneAddMatrix R X)).ofConv (glX R n i j)) = X i j
  rw [hval]
  by_cases hij : i = j <;> simp [hij]

/-- `⁅D, E⁆ ↦ XY - YX`: the bracket of point derivations is the matrix commutator. -/
lemma glToMatrix_lie (D E : PointDerivation R (GLHopf R n)) :
    glToMatrix ⁅D, E⁆ = glToMatrix D * glToMatrix E - glToMatrix E * glToMatrix D := by
  rw [glToMatrix_eq_glConvMatrix, toConvDual_lie, glToMatrix_eq_glConvMatrix,
    glToMatrix_eq_glConvMatrix, ← glConvMatrix_mul, ← glConvMatrix_mul]
  ext i j
  simp

/-- The Lie algebra of `GL_n` over `R` is `gl_n(R)`: `D ↦ (D(X_{ij}))_{ij}` is an isomorphism of
Lie algebras `PointDerivation R (GLHopf R n) ≃ₗ⁅R⁆ Matrix n n R` (bracket `XY - YX`). -/
noncomputable def glLieEquiv : PointDerivation R (GLHopf R n) ≃ₗ⁅R⁆ Matrix n n R :=
  { glToMatrix with
    invFun := glOfMatrix
    left_inv := fun D => glToMatrix_injective (glToMatrix_glOfMatrix (glToMatrix D))
    right_inv := glToMatrix_glOfMatrix
    map_lie' := fun {D E} => by
      change glToMatrix ⁅D, E⁆ = ⁅glToMatrix D, glToMatrix E⁆
      rw [glToMatrix_lie, Ring.lie_def] }

@[simp]
lemma glLieEquiv_apply (D : PointDerivation R (GLHopf R n)) (i j : n) :
    (glLieEquiv D : Matrix n n R) i j = D (glX R n i j) := rfl

/-- In characteristic `p`, the `p`-map `D ↦ D^{⋆p}` corresponds to the matrix power `X ↦ X ^ p`. -/
theorem glLieEquiv_pPow (p : ℕ) [Fact p.Prime] [CharP R p] (D : PointDerivation R (GLHopf R n)) :
    glLieEquiv (pPow p D) = (glLieEquiv D : Matrix n n R) ^ p := by
  change glToMatrix (pPow p D) = glToMatrix D ^ p
  rw [glToMatrix_eq_glConvMatrix, toConvDual_pPow, glConvMatrix_pow,
    glToMatrix_eq_glConvMatrix]

end PointDerivation

end GroupScheme

end AlgebraicGeometry
