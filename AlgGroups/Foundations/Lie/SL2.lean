/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Foundations.SL2
import AlgGroups.Foundations.Lie.GL
import Mathlib.Algebra.Lie.Classical

/-!
# The Lie algebra of `SL₂`, and its three one-parameter subgroups

Let `S = SLHopf R (Fin 2)` with coordinates `x_{ij}` (`SL2.coord`).

## Main results

* `SL2.counit_coord`, `SL2.comul_coord`: `ε(x_{ij}) = δ_{ij}`, `Δ(x_{ij}) = Σ_l x_{il} ⊗ x_{lj}`.
* `SL2.upperComorph`, `SL2.lowerComorph : S →ₐc[R] GaHopf R` and
  `SL2.diagComorph : S →ₐc[R] GmHopf R`: the comorphisms of the one-parameter subgroups
  `x(a) = [[1, a], [0, 1]]`, `y(b) = [[1, 0], [b, 1]]`, `diag(t, t⁻¹)`, as bialgebra maps.
* For a field `k`: `SL2.lieToMatrix : Lie(SL₂) →ₗ⁅k⁆ gl₂(k)`, `D ↦ (D(x_{ij}))`, the composite of
  the differential of `SL₂ ↪ GL₂` (the quotient map `GLHopf → SLHopf`) with
  `PointDerivation.glLieEquiv`; it is injective with image the trace-zero matrices, giving
  `SL2.lieEquiv : PointDerivation k S ≃ₗ⁅k⁆ LieAlgebra.SpecialLinear.sl (Fin 2) k`.
* `SL2.lieE`, `SL2.lieF`, `SL2.lieH`: the point derivations with matrices
  `E = [[0,1],[0,0]]`, `F = [[0,0],[1,0]]`, `H = [[1,0],[0,-1]]`;
  `SL2.lie_lieE_lieF : ⁅E, F⁆ = H`, `SL2.lie_lieH_lieE : ⁅H, E⁆ = 2 • E`,
  `SL2.lie_lieH_lieF : ⁅H, F⁆ = -(2 • F)`.
* Differentials of the one-parameter subgroups: `SL2.lieToMatrix_map_upperComorph`
  (`d x(D) = D(X) • E`), `SL2.lieToMatrix_map_lowerComorph`, `SL2.lieToMatrix_map_diagComorph`
  (`d diag(D) = D(T) • H`), and `SL2.map_upperComorph_gaGen : dx(∂) = E`,
  `SL2.map_lowerComorph_gaGen : dy(∂) = F`, `SL2.map_diagComorph_gmGen : d diag(∂) = H`.
-/

universe u

namespace AlgebraicGeometry

namespace GroupScheme

namespace SL2

open MvPolynomial TensorProduct PointDerivation

attribute [local instance 100] LieRing.ofAssociativeRing

section Coalgebra

variable (R : Type u) [CommRing R]

@[simp]
lemma counit_coord (i j : Fin 2) :
    Coalgebra.counit (R := R) (coord R i j) = if i = j then (1 : R) else 0 := by
  rw [coord, Bialgebra.Quotient.counit_mk]
  exact glCounit_glX R (Fin 2) i j

lemma comul_coord (i j : Fin 2) :
    Coalgebra.comul (R := R) (coord R i j) = ∑ l : Fin 2, coord R i l ⊗ₜ[R] coord R l j := by
  rw [coord, Bialgebra.Quotient.comul_mk]
  change (TensorProduct.map (Ideal.Quotient.mkₐ R (slIdeal R (Fin 2))).toLinearMap
    (Ideal.Quotient.mkₐ R (slIdeal R (Fin 2))).toLinearMap) (glComul R (Fin 2) (glX R (Fin 2) i j)) = _
  rw [glComul_glX, map_sum]
  simp [coord]

/-! ### The three one-parameter subgroups -/

lemma gm_counit_T (n : ℤ) :
    Coalgebra.counit (R := R) (LaurentPolynomial.T n : GmHopf R) = 1 := by
  change Coalgebra.counit (R := R) (AddMonoidAlgebra.single n (1 : R)) = 1
  simp

lemma gm_comul_T (n : ℤ) :
    Coalgebra.comul (R := R) (LaurentPolynomial.T n : GmHopf R) =
      (LaurentPolynomial.T n : GmHopf R) ⊗ₜ[R] (LaurentPolynomial.T n : GmHopf R) := by
  change Coalgebra.comul (R := R) (AddMonoidAlgebra.single n (1 : R)) = _
  rw [AddMonoidAlgebra.comul_single]
  rfl

/-- Comorphism of `x : 𝔾ₐ → SL₂`, `a ↦ [[1, a], [0, 1]]`, as an algebra map. -/
noncomputable def upperAlgHom : SLHopf R (Fin 2) →ₐ[R] GaHopf R :=
  lift !![1, GaHopf.X R; 0, 1] (by simp [Matrix.det_fin_two_of])

/-- Comorphism of `y : 𝔾ₐ → SL₂`, `b ↦ [[1, 0], [b, 1]]`, as an algebra map. -/
noncomputable def lowerAlgHom : SLHopf R (Fin 2) →ₐ[R] GaHopf R :=
  lift !![1, 0; GaHopf.X R, 1] (by simp [Matrix.det_fin_two_of])

lemma T_mul_T_neg_one : (LaurentPolynomial.T 1 : GmHopf R) * LaurentPolynomial.T (-1) = 1 := by
  rw [← LaurentPolynomial.T_add]; simp

/-- Comorphism of `α^∨ : 𝔾ₘ → SL₂`, `t ↦ diag(t, t⁻¹)`, as an algebra map. -/
noncomputable def diagAlgHom : SLHopf R (Fin 2) →ₐ[R] GmHopf R :=
  lift !![LaurentPolynomial.T 1, 0; 0, LaurentPolynomial.T (-1)] (by
    rw [Matrix.det_fin_two_of, mul_zero, sub_zero, T_mul_T_neg_one])

/-- The comorphism of `x : 𝔾ₐ → SL₂`, `a ↦ [[1, a], [0, 1]]`, as a bialgebra map. -/
noncomputable def upperComorph : SLHopf R (Fin 2) →ₐc[R] GaHopf R :=
  BialgHom.ofAlgHom (upperAlgHom R)
    (by
      apply algHom_ext; intro i j
      fin_cases i <;> fin_cases j <;> simp [upperAlgHom])
    (by
      apply algHom_ext; intro i j
      fin_cases i <;> fin_cases j <;>
        simp [upperAlgHom, comul_coord, Fin.sum_univ_two, Algebra.TensorProduct.one_def,
          add_comm])

/-- The comorphism of `y : 𝔾ₐ → SL₂`, `b ↦ [[1, 0], [b, 1]]`, as a bialgebra map. -/
noncomputable def lowerComorph : SLHopf R (Fin 2) →ₐc[R] GaHopf R :=
  BialgHom.ofAlgHom (lowerAlgHom R)
    (by
      apply algHom_ext; intro i j
      fin_cases i <;> fin_cases j <;> simp [lowerAlgHom])
    (by
      apply algHom_ext; intro i j
      fin_cases i <;> fin_cases j <;>
        simp [lowerAlgHom, comul_coord, Fin.sum_univ_two, Algebra.TensorProduct.one_def,
          add_comm])

/-- The comorphism of `α^∨ : 𝔾ₘ → SL₂`, `t ↦ diag(t, t⁻¹)`, as a bialgebra map. -/
noncomputable def diagComorph : SLHopf R (Fin 2) →ₐc[R] GmHopf R :=
  BialgHom.ofAlgHom (diagAlgHom R)
    (by
      apply algHom_ext; intro i j
      fin_cases i <;> fin_cases j <;> simp [diagAlgHom])
    (by
      apply algHom_ext; intro i j
      fin_cases i <;> fin_cases j <;>
        simp [diagAlgHom, comul_coord, Fin.sum_univ_two])

@[simp] lemma upperComorph_coord (i j : Fin 2) :
    upperComorph R (coord R i j) = !![1, GaHopf.X R; 0, 1] i j := by
  show upperAlgHom R (coord R i j) = _
  rw [upperAlgHom, lift_coord]
@[simp] lemma lowerComorph_coord (i j : Fin 2) :
    lowerComorph R (coord R i j) = !![1, 0; GaHopf.X R, 1] i j := by
  show lowerAlgHom R (coord R i j) = _
  rw [lowerAlgHom, lift_coord]
@[simp] lemma diagComorph_coord (i j : Fin 2) :
    diagComorph R (coord R i j) =
      !![(LaurentPolynomial.T 1 : GmHopf R), 0; 0, LaurentPolynomial.T (-1)] i j := by
  show diagAlgHom R (coord R i j) = _
  rw [diagAlgHom, lift_coord]

end Coalgebra

/-! ### `Lie(SL₂) = sl₂` -/

section Lie

variable {k : Type u} [Field k]

/-- The closed immersion `SL₂ ↪ GL₂`, as the quotient bialgebra map `GLHopf → SLHopf`. -/
noncomputable def toGLHom : GLHopf k (Fin 2) →ₐc[k] SLHopf k (Fin 2) :=
  Bialgebra.Quotient.mkBialgHom (slIdeal k (Fin 2))

/-- `Lie(SL₂) → gl₂`, `D ↦ (D(x_{ij}))_{ij}`: the differential of `SL₂ ↪ GL₂` followed by
`glLieEquiv`. A morphism of Lie algebras. -/
noncomputable def lieToMatrix :
    PointDerivation k (SLHopf k (Fin 2)) →ₗ⁅k⁆ Matrix (Fin 2) (Fin 2) k :=
  (glLieEquiv : PointDerivation k (GLHopf k (Fin 2)) ≃ₗ⁅k⁆ Matrix (Fin 2) (Fin 2) k).toLieHom.comp
    (mapLieHom toGLHom)

@[simp]
lemma lieToMatrix_apply (D : PointDerivation k (SLHopf k (Fin 2))) (i j : Fin 2) :
    lieToMatrix D i j = D (coord k i j) := rfl

lemma lieToMatrix_lie (D E : PointDerivation k (SLHopf k (Fin 2))) :
    lieToMatrix ⁅D, E⁆ = lieToMatrix D * lieToMatrix E - lieToMatrix E * lieToMatrix D := by
  rw [LieHom.map_lie, Ring.lie_def]

lemma lieToMatrix_injective :
    Function.Injective (lieToMatrix : PointDerivation k (SLHopf k (Fin 2)) → _) := by
  intro D E h
  have hφ : D.toDualAlgHom = E.toDualAlgHom := by
    apply algHom_ext
    intro i j
    have hij : D (coord k i j) = E (coord k i j) := congrFun (congrFun h i) j
    ext
    · rw [toDualAlgHom_fst, toDualAlgHom_fst]
    · rw [toDualAlgHom_snd, toDualAlgHom_snd, hij]
  ext a
  have := congrArg TrivSqZeroExt.snd (AlgHom.congr_fun hφ a)
  rwa [toDualAlgHom_snd, toDualAlgHom_snd] at this

lemma trace_lieToMatrix (D : PointDerivation k (SLHopf k (Fin 2))) :
    (lieToMatrix D).trace = 0 := by
  rw [Matrix.trace_fin_two, lieToMatrix_apply, lieToMatrix_apply]
  have h := congrArg D (coord_det k)
  rw [map_sub, D.apply_mul, D.apply_mul, D.apply_one] at h
  simp only [counit_coord] at h
  simp at h
  linear_combination h

lemma det_one_add_inr (X : Matrix (Fin 2) (Fin 2) k) (hX : X.trace = 0) :
    (1 + X.map (TrivSqZeroExt.inr (R := k) (M := k))).det = 1 := by
  exact (dualOneAddSLMatrix k ⟨X, hX⟩).2

/-- The point derivation of `SLHopf` with trace-zero matrix `X`: the `ε`-part of `I + εX`. -/
noncomputable def ofMatrix (X : Matrix (Fin 2) (Fin 2) k) (hX : X.trace = 0) :
    PointDerivation k (SLHopf k (Fin 2)) :=
  ofDualAlgHom (lift (1 + X.map (TrivSqZeroExt.inr (R := k) (M := k)))
      (det_one_add_inr X hX))
    (by
      apply algHom_ext; intro i j
      rw [AlgHom.comp_apply, lift_coord]
      by_cases hij : i = j <;> simp [hij])

@[simp]
lemma ofMatrix_coord (X : Matrix (Fin 2) (Fin 2) k) (hX : X.trace = 0) (i j : Fin 2) :
    ofMatrix X hX (coord k i j) = X i j := by
  show TrivSqZeroExt.snd (lift (1 + X.map (TrivSqZeroExt.inr (R := k) (M := k)))
    (det_one_add_inr X hX) (coord k i j)) = X i j
  rw [lift_coord]
  by_cases hij : i = j <;> simp [hij]

lemma lieToMatrix_ofMatrix (X : Matrix (Fin 2) (Fin 2) k) (hX : X.trace = 0) :
    lieToMatrix (ofMatrix X hX) = X := by
  ext i j; simp

/-- **`Lie(SL₂) ≅ sl₂`**: `D ↦ (D(x_{ij}))_{ij}` is an isomorphism of Lie algebras onto the
trace-zero matrices, with bracket the matrix commutator. -/
noncomputable def lieEquiv :
    PointDerivation k (SLHopf k (Fin 2)) ≃ₗ⁅k⁆ LieAlgebra.SpecialLinear.sl (Fin 2) k where
  toFun D := ⟨lieToMatrix D, LinearMap.mem_ker.mpr (trace_lieToMatrix D)⟩
  map_add' D E := Subtype.ext (map_add lieToMatrix D E)
  map_smul' t D := Subtype.ext (map_smul lieToMatrix t D)
  map_lie' {D E} := Subtype.ext (LieHom.map_lie lieToMatrix D E)
  invFun X := ofMatrix X.1 (LinearMap.mem_ker.mp X.2)
  left_inv _ := lieToMatrix_injective (lieToMatrix_ofMatrix _ _)
  right_inv _ := Subtype.ext (lieToMatrix_ofMatrix _ _)

@[simp]
lemma lieEquiv_apply_coe (D : PointDerivation k (SLHopf k (Fin 2))) :
    (lieEquiv D : Matrix (Fin 2) (Fin 2) k) = lieToMatrix D := rfl

/-! ### The standard basis `E, F, H` -/

/-- `E = [[0, 1], [0, 0]]`. -/
noncomputable def lieE : PointDerivation k (SLHopf k (Fin 2)) :=
  ofMatrix !![0, 1; 0, 0] (by simp [Matrix.trace_fin_two])

/-- `F = [[0, 0], [1, 0]]`. -/
noncomputable def lieF : PointDerivation k (SLHopf k (Fin 2)) :=
  ofMatrix !![0, 0; 1, 0] (by simp [Matrix.trace_fin_two])

/-- `H = [[1, 0], [0, -1]]`. -/
noncomputable def lieH : PointDerivation k (SLHopf k (Fin 2)) :=
  ofMatrix !![1, 0; 0, -1] (by simp [Matrix.trace_fin_two])

@[simp] lemma lieToMatrix_lieE : lieToMatrix (lieE (k := k)) = !![0, 1; 0, 0] :=
  lieToMatrix_ofMatrix _ _
@[simp] lemma lieToMatrix_lieF : lieToMatrix (lieF (k := k)) = !![0, 0; 1, 0] :=
  lieToMatrix_ofMatrix _ _
@[simp] lemma lieToMatrix_lieH : lieToMatrix (lieH (k := k)) = !![1, 0; 0, -1] :=
  lieToMatrix_ofMatrix _ _

theorem lie_lieE_lieF : ⁅lieE (k := k), lieF (k := k)⁆ = lieH (k := k) := by
  apply lieToMatrix_injective
  rw [lieToMatrix_lie, lieToMatrix_lieE, lieToMatrix_lieF, lieToMatrix_lieH]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem lie_lieH_lieE : ⁅lieH (k := k), lieE (k := k)⁆ = (2 : k) • lieE (k := k) := by
  apply lieToMatrix_injective
  rw [lieToMatrix_lie, map_smul]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num

theorem lie_lieH_lieF :
    ⁅lieH (k := k), lieF (k := k)⁆ = -((2 : k) • lieF (k := k)) := by
  apply lieToMatrix_injective
  rw [lieToMatrix_lie, map_neg, map_smul]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num

/-! ### Differentials of the one-parameter subgroups -/

theorem lieToMatrix_map_upperComorph (D : PointDerivation k (GaHopf k)) :
    lieToMatrix (PointDerivation.map (upperComorph k) D) = D (GaHopf.X k) • !![0, 1; 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem lieToMatrix_map_lowerComorph (D : PointDerivation k (GaHopf k)) :
    lieToMatrix (PointDerivation.map (lowerComorph k) D) = D (GaHopf.X k) • !![0, 0; 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

lemma gm_apply_T_neg_one (D : PointDerivation k (GmHopf k)) :
    D (LaurentPolynomial.T (-1)) = -D (LaurentPolynomial.T 1) := by
  have h := congrArg D (T_mul_T_neg_one k)
  rw [D.apply_mul, D.apply_one, gm_counit_T, gm_counit_T] at h
  linear_combination h

theorem lieToMatrix_map_diagComorph (D : PointDerivation k (GmHopf k)) :
    lieToMatrix (PointDerivation.map (diagComorph k) D) =
      D (LaurentPolynomial.T 1) • !![1, 0; 0, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gm_apply_T_neg_one]

/-- `dx(∂/∂a) = E`, where `∂/∂a ∈ Lie 𝔾ₐ` is the point derivation with `∂(X) = 1`. -/
theorem map_upperComorph_gaGen :
    PointDerivation.map (upperComorph k) ((PointDerivation.gaEquiv k).symm 1) = lieE (k := k) := by
  apply lieToMatrix_injective
  rw [lieToMatrix_map_upperComorph, lieToMatrix_lieE]
  have h : ((PointDerivation.gaEquiv k).symm 1) (GaHopf.X k) = 1 :=
    (PointDerivation.gaEquiv k).apply_symm_apply 1
  rw [h, one_smul]

/-- `dy(∂/∂b) = F`. -/
theorem map_lowerComorph_gaGen :
    PointDerivation.map (lowerComorph k) ((PointDerivation.gaEquiv k).symm 1) = lieF (k := k) := by
  apply lieToMatrix_injective
  rw [lieToMatrix_map_lowerComorph, lieToMatrix_lieF]
  have h : ((PointDerivation.gaEquiv k).symm 1) (GaHopf.X k) = 1 :=
    (PointDerivation.gaEquiv k).apply_symm_apply 1
  rw [h, one_smul]

/-- `dα^∨(t ∂/∂t) = H`, where `t ∂/∂t ∈ Lie 𝔾ₘ` is the point derivation with `∂(T) = 1`. -/
theorem map_diagComorph_gmGen :
    PointDerivation.map (diagComorph k) ((PointDerivation.gmEquiv k).symm 1) = lieH (k := k) := by
  apply lieToMatrix_injective
  rw [lieToMatrix_map_diagComorph, lieToMatrix_lieH]
  have h : ((PointDerivation.gmEquiv k).symm 1) (LaurentPolynomial.T 1) = 1 :=
    (PointDerivation.gmEquiv k).apply_symm_apply 1
  rw [h, one_smul]

end Lie

end SL2

end GroupScheme

end AlgebraicGeometry
