/-
Copyright (c) 2026 Alastair Litterick, Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Workbench.CompleteReducibility.Subgroup
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Classical linear algebraic group schemes over arbitrary commutative rings

This file constructs the standard linear algebraic group schemes over an arbitrary commutative
ring `R` (by their coordinate Hopf algebras), together with their functors of points:

* `GaHopf R` and `Ga R`: the additive group scheme `𝔾ₐ = Spec R[X]`, with functor of points
  `Ga(T) ≃* Multiplicative T`.
* `GmHopf R` and `Gm R`: the multiplicative group scheme `𝔾ₘ = Spec R[T, T⁻¹]`, built on
  Mathlib's `LaurentPolynomial.instHopfAlgebra`, with functor of points `Gm(T) ≃* Tˣ`.
* `MatBialg R n`: the matrix coordinate bialgebra `R[X_{ij}]` with `Δ(X_{ij}) = ∑ k, X_{ik} ⊗ X_{kj}`.
* `GLHopf R n` and `GLScheme R n`: the general linear group scheme `GL_n = Spec R[X_{ij}, det⁻¹]`,
  with functor of points `GL_n(T) ≃* Matrix.GeneralLinearGroup n T`.
* `SLHopf R n` and `SLScheme R n`: the special linear group scheme
  `SL_n = Spec (R[X_{ij}] / (det X - 1))`, with functor of points
  `SL_n(T) ≃* Matrix.SpecialLinearGroup n T`.
* `detHom R n : GLScheme R n ⟶ Gm R`: the determinant group scheme homomorphism.
* Closed subgroup schemes of `GL_m` over any `R : Type u`: the diagonal torus `diagTorus R m`,
  the upper triangular Borel subgroup `upperBorelSubgroup R m`, and the strictly upper triangular
  unipotent subgroup `upperUnipotentSubgroup R m`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct Matrix

namespace AlgebraicGeometry

namespace GroupScheme

universe u

/-! ### The additive group scheme `𝔾ₐ = Spec R[X]` -/

section Ga

variable (R : Type u) [CommRing R]

/-- Wrapper around `Polynomial R` carrying the additive group Hopf algebra structure
(`Δ(X) = X ⊗ 1 + 1 ⊗ X`, `ε(X) = 0`, `S(X) = -X`), avoiding a diamond with the multiplicative
`AddMonoidAlgebra` bialgebra structure on `Polynomial R`. -/
def GaHopf (R : Type u) [CommRing R] : Type u := Polynomial R

noncomputable instance : CommRing (GaHopf R) := inferInstanceAs (CommRing (Polynomial R))
noncomputable instance : Algebra R (GaHopf R) := inferInstanceAs (Algebra R (Polynomial R))

/-- The canonical `R`-algebra equivalence `Polynomial R ≃ₐ[R] GaHopf R`. -/
noncomputable def GaHopf.equivPoly : Polynomial R ≃ₐ[R] GaHopf R := AlgEquiv.refl

/-- The primitive coordinate function `X ∈ GaHopf R`. -/
noncomputable def GaHopf.X : GaHopf R := (GaHopf.equivPoly R) Polynomial.X

/-- Universal property of `GaHopf R`: `R`-algebra homomorphisms out of `GaHopf R` are determined
by the image of `GaHopf.X R`. -/
noncomputable def GaHopf.aeval {T : Type*} [CommSemiring T] [Algebra R T] (t : T) :
    GaHopf R →ₐ[R] T :=
  (Polynomial.aeval t).comp (GaHopf.equivPoly R).symm.toAlgHom

@[simp]
lemma GaHopf.aeval_X {T : Type*} [CommSemiring T] [Algebra R T] (t : T) :
    GaHopf.aeval R t (GaHopf.X R) = t := by
  simp [GaHopf.aeval, GaHopf.X]

lemma GaHopf.algHom_ext {T : Type*} [CommSemiring T] [Algebra R T]
    {f g : GaHopf R →ₐ[R] T} (h : f (GaHopf.X R) = g (GaHopf.X R)) : f = g := by
  have h' : f.comp (GaHopf.equivPoly R).toAlgHom = g.comp (GaHopf.equivPoly R).toAlgHom := by
    apply Polynomial.algHom_ext
    simpa [GaHopf.X] using h
  ext a
  exact AlgHom.congr_fun h' ((GaHopf.equivPoly R).symm a)

noncomputable instance instBialgebraGaHopf : Bialgebra R (GaHopf R) :=
  Bialgebra.ofAlgHom
    (GaHopf.aeval R (GaHopf.X R ⊗ₜ[R] (1 : GaHopf R) + (1 : GaHopf R) ⊗ₜ[R] GaHopf.X R))
    (GaHopf.aeval R (0 : R))
    (by
      apply GaHopf.algHom_ext R
      simp [Algebra.TensorProduct.one_def, TensorProduct.tmul_add, TensorProduct.add_tmul, add_assoc])
    (by
      apply GaHopf.algHom_ext R
      simp)
    (by
      apply GaHopf.algHom_ext R
      simp)

@[simp]
lemma GaHopf.comul_X :
    CoalgebraStruct.comul (R := R) (GaHopf.X R) =
      GaHopf.X R ⊗ₜ[R] (1 : GaHopf R) + (1 : GaHopf R) ⊗ₜ[R] GaHopf.X R := by
  change GaHopf.aeval R _ (GaHopf.X R) = _
  simp

@[simp]
lemma GaHopf.counit_X :
    CoalgebraStruct.counit (R := R) (GaHopf.X R) = (0 : R) := by
  change GaHopf.aeval R (0 : R) (GaHopf.X R) = 0
  simp

noncomputable instance instHopfAlgebraGaHopf : HopfAlgebra R (GaHopf R) :=
  HopfAlgebra.ofAlgHom
    (GaHopf.aeval R (-GaHopf.X R))
    (by
      apply GaHopf.algHom_ext R
      change (Algebra.TensorProduct.lift (GaHopf.aeval R (-GaHopf.X R))
        (AlgHom.id R (GaHopf R)) (fun _ _ => Commute.all _ _))
          (CoalgebraStruct.comul (R := R) (GaHopf.X R)) =
        algebraMap R (GaHopf R) (CoalgebraStruct.counit (R := R) (GaHopf.X R))
      simp [GaHopf.comul_X, GaHopf.counit_X])
    (by
      apply GaHopf.algHom_ext R
      change (Algebra.TensorProduct.lift (AlgHom.id R (GaHopf R))
        (GaHopf.aeval R (-GaHopf.X R)) (fun _ _ => Commute.all _ _))
          (CoalgebraStruct.comul (R := R) (GaHopf.X R)) =
        algebraMap R (GaHopf R) (CoalgebraStruct.counit (R := R) (GaHopf.X R))
      simp [GaHopf.comul_X, GaHopf.counit_X])

instance instIsCocommGaHopf : Coalgebra.IsCocomm R (GaHopf R) where
  comm_comp_comul := by
    have h : (Algebra.TensorProduct.comm R (GaHopf R) (GaHopf R)).toAlgHom.comp
        (Bialgebra.comulAlgHom R (GaHopf R)) = Bialgebra.comulAlgHom R (GaHopf R) := by
      apply GaHopf.algHom_ext R
      simp [AlgHom.comp_apply, GaHopf.comul_X, add_comm]
    apply LinearMap.ext
    intro a
    exact AlgHom.congr_fun h a

/-- The additive group scheme `𝔾ₐ = Spec R[X]` over `Spec R`. -/
noncomputable abbrev Ga (R : Type u) [CommRing R] : Over (Spec ↧R) :=
  (Spec ↧(GaHopf R)).asOver (Spec ↧R)

/-- The `T`-points of `𝔾ₐ` over `Spec R` are canonically isomorphic to `Multiplicative T`
(i.e. the additive group `(T, +)`). -/
noncomputable def Ga.pointsEquiv (R T : Type u) [CommRing R] [CommRing T] [Algebra R T] :
    WithConv (GaHopf R →ₐ[R] T) ≃* Multiplicative T where
  toFun f := Multiplicative.ofAdd (f.ofConv (GaHopf.X R))
  invFun t := WithConv.toConv (GaHopf.aeval R (Multiplicative.toAdd t))
  left_inv f := by
    apply WithConv.ofConv_injective
    apply GaHopf.algHom_ext R
    simp
  right_inv t := by simp
  map_mul' f g := by
    change Multiplicative.ofAdd ((f * g).ofConv (GaHopf.X R)) =
      Multiplicative.ofAdd (f.ofConv (GaHopf.X R) + g.ofConv (GaHopf.X R))
    congr 1
    rw [AlgHom.convMul_def]
    simp [AlgHom.comp_apply, GaHopf.comul_X]

end Ga

/-! ### The multiplicative group scheme `𝔾ₘ = Spec R[T, T⁻¹]` -/

section Gm

variable (R : Type u) [CommRing R]

/-- The coordinate Hopf algebra `R[T, T⁻¹]` of `𝔾ₘ` over `R`. -/
abbrev GmHopf (R : Type u) [CommRing R] := LaurentPolynomial R

/-- The multiplicative group scheme `𝔾ₘ = Spec R[T, T⁻¹]` over `Spec R`. -/
noncomputable abbrev Gm (R : Type u) [CommRing R] : Over (Spec ↧R) :=
  (Spec ↧(GmHopf R)).asOver (Spec ↧R)

/-- Helper: construct an `R`-algebra homomorphism `GmHopf R →ₐ[R] T` sending `T 1 ↦ u` for any
unit `u : Tˣ`. -/
noncomputable def GmHopf.evalUnit {T : Type*} [CommRing T] [Algebra R T] (u : Tˣ) :
    GmHopf R →ₐ[R] T :=
  AddMonoidAlgebra.lift R T ℤ
    { toFun := fun m => ((u ^ Multiplicative.toAdd m : Tˣ) : T)
      map_one' := by simp
      map_mul' := fun a b => by simp [zpow_add] }

@[simp]
lemma GmHopf.evalUnit_T {T : Type*} [CommRing T] [Algebra R T] (u : Tˣ) (n : ℤ) :
    GmHopf.evalUnit R u (LaurentPolynomial.T n) = ((u ^ n : Tˣ) : T) := by
  change AddMonoidAlgebra.lift R T ℤ _ (AddMonoidAlgebra.single n (1 : R)) = _
  rw [AddMonoidAlgebra.lift_single]
  simp

/-- Helper extensionality for `R`-algebra homomorphisms out of `GmHopf R`: two maps agree if
they agree on `T 1`. -/
lemma GmHopf.algHom_ext {T : Type*} [CommRing T] [Algebra R T]
    {f g : GmHopf R →ₐ[R] T}
    (h : f (LaurentPolynomial.T 1) = g (LaurentPolynomial.T 1)) : f = g := by
  have hneg : f (LaurentPolynomial.T (-1)) = g (LaurentPolynomial.T (-1)) := by
    have hf : f (LaurentPolynomial.T 1) * f (LaurentPolynomial.T (-1)) = 1 := by
      rw [← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, map_one]
    have hg : g (LaurentPolynomial.T 1) * g (LaurentPolynomial.T (-1)) = 1 := by
      rw [← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, map_one]
    have hu : IsUnit (f (LaurentPolynomial.T 1)) := IsUnit.of_mul_eq_one _ hf
    apply hu.mul_left_cancel
    rw [hf, h, hg]
  apply AddMonoidAlgebra.algHom_ext'
  · apply MonoidHom.ext; intro m
    change f (LaurentPolynomial.T (Multiplicative.toAdd m)) =
      g (LaurentPolynomial.T (Multiplicative.toAdd m))
    induction Multiplicative.toAdd m using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [LaurentPolynomial.T_add, map_mul, map_mul, ih, h]
    | pred k ih =>
      rw [sub_eq_add_neg, LaurentPolynomial.T_add, map_mul, map_mul, ih, hneg]
  · apply AlgHom.ext; intro r
    have hC : (LaurentPolynomial.C r : GmHopf R) = algebraMap R (GmHopf R) r := rfl
    change f (LaurentPolynomial.C r) = g (LaurentPolynomial.C r)
    rw [hC, AlgHom.commutes, AlgHom.commutes]

/-- The `T`-points of `𝔾ₘ` over `Spec R` are canonically isomorphic to the unit group `Tˣ`. -/
noncomputable def Gm.pointsEquiv (R T : Type u) [CommRing R] [CommRing T] [Algebra R T] :
    WithConv (GmHopf R →ₐ[R] T) ≃* Tˣ where
  toFun f :=
    { val := f.ofConv (LaurentPolynomial.T 1)
      inv := f.ofConv (LaurentPolynomial.T (-1))
      val_inv := by rw [← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel,
        LaurentPolynomial.T_zero, map_one]
      inv_val := by rw [← map_mul, ← LaurentPolynomial.T_add, neg_add_cancel,
        LaurentPolynomial.T_zero, map_one] }
  invFun u := WithConv.toConv (GmHopf.evalUnit R u)
  left_inv f := by
    apply WithConv.ofConv_injective
    apply GmHopf.algHom_ext R
    simp
  right_inv u := by
    ext
    simp
  map_mul' f g := by
    ext
    change (f * g).ofConv (LaurentPolynomial.T 1) =
      f.ofConv (LaurentPolynomial.T 1) * g.ofConv (LaurentPolynomial.T 1)
    rw [AlgHom.convMul_def]
    change (Algebra.TensorProduct.lmul' R)
      ((Algebra.TensorProduct.map f.ofConv g.ofConv)
        (Coalgebra.comul (R := R) (AddMonoidAlgebra.single (1 : ℤ) (1 : R)))) = _
    rw [AddMonoidAlgebra.comul_single]
    change (Algebra.TensorProduct.lmul' R)
      ((Algebra.TensorProduct.map f.ofConv g.ofConv)
        (LaurentPolynomial.T 1 ⊗ₜ[R] LaurentPolynomial.T 1)) = _
    simp

/-- The unit `T 1` in `GmHopf R`. -/
noncomputable def GmHopf.TUnit (R : Type u) [CommRing R] : (GmHopf R)ˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  inv_val := by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]

/-- Power endomorphism `t ↦ t^m` on `GmHopf R` (`T n ↦ T (m * n)`). -/
noncomputable def GmHopf.powAlgHom (R : Type u) [CommRing R] (m : ℤ) :
    GmHopf R →ₐ[R] GmHopf R :=
  GmHopf.evalUnit R ((GmHopf.TUnit R) ^ m)

lemma GmHopf.powAlgHom_T_one (R : Type u) [CommRing R] (m : ℤ) :
    GmHopf.powAlgHom R m (LaurentPolynomial.T 1) = LaurentPolynomial.T m := by
  rw [powAlgHom, evalUnit_T, zpow_one]
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add, zpow_one, Units.val_mul, ih, LaurentPolynomial.T_add]; rfl
  | pred k ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul, ih, LaurentPolynomial.T_add]; rfl

/-- Power endomorphism `t ↦ t^m` as a bialgebra homomorphism of `GmHopf R`. -/
noncomputable def GmHopf.powBialgHom (R : Type u) [CommRing R] (m : ℤ) :
    GmHopf R →ₐc[R] GmHopf R :=
  { __ := GmHopf.powAlgHom R m
    map_smul' := fun r x => map_smul (GmHopf.powAlgHom R m) r x
    counit_comp := by
      have h : (Bialgebra.counitAlgHom R (GmHopf R)).comp (GmHopf.powAlgHom R m) =
          Bialgebra.counitAlgHom R (GmHopf R) := by
        apply GmHopf.algHom_ext R
        simp only [AlgHom.comp_apply, GmHopf.powAlgHom_T_one]
        change Coalgebra.counit (R := R) (AddMonoidAlgebra.single m (1 : R)) =
          Coalgebra.counit (R := R) (AddMonoidAlgebra.single (1 : ℤ) (1 : R))
        simp
      exact congrArg AlgHom.toLinearMap h
    map_comp_comul := by
      have h : (Bialgebra.comulAlgHom R (GmHopf R)).comp (GmHopf.powAlgHom R m) =
          (Algebra.TensorProduct.map (GmHopf.powAlgHom R m) (GmHopf.powAlgHom R m)).comp
            (Bialgebra.comulAlgHom R (GmHopf R)) := by
        apply GmHopf.algHom_ext R
        simp only [AlgHom.comp_apply, GmHopf.powAlgHom_T_one]
        change Coalgebra.comul (R := R) (AddMonoidAlgebra.single m (1 : R)) =
          Algebra.TensorProduct.map (GmHopf.powAlgHom R m) (GmHopf.powAlgHom R m)
            (Coalgebra.comul (R := R) (AddMonoidAlgebra.single (1 : ℤ) (1 : R)))
        rw [AddMonoidAlgebra.comul_single, AddMonoidAlgebra.comul_single]
        change AddMonoidAlgebra.single m (1 : R) ⊗ₜ[R] AddMonoidAlgebra.single m (1 : R) =
          Algebra.TensorProduct.map (GmHopf.powAlgHom R m) (GmHopf.powAlgHom R m)
            (LaurentPolynomial.T 1 ⊗ₜ[R] LaurentPolynomial.T 1)
        rw [Algebra.TensorProduct.map_tmul, GmHopf.powAlgHom_T_one]
        rfl
      apply LinearMap.ext; intro a
      exact (AlgHom.congr_fun h a).symm }

/-- The power endomorphism `t ↦ t^m : 𝔾ₘ ⟶ 𝔾ₘ` of the multiplicative group scheme over `Spec R`. -/
noncomputable def Gm.powHom (R : Type u) [CommRing R] (m : ℤ) : Gm R ⟶ Gm R :=
  ((hopfSpec ↧R).map (CommHopfAlgCat.ofHom (GmHopf.powBialgHom R m)).op).hom.hom

instance Gm.isMonHom_powHom (R : Type u) [CommRing R] (m : ℤ) : IsMonHom (Gm.powHom R m) :=
  (((hopfSpec ↧R).map (CommHopfAlgCat.ofHom (GmHopf.powBialgHom R m)).op).hom).isMonHom_hom

end Gm

/-! ### The Matrix Bialgebra `Mat_n`, `GL_n`, and `SL_n` over an arbitrary commutative ring `R` -/

section MatrixGroups

variable (R : Type u) [CommRing R] (n : Type*) [Fintype n] [DecidableEq n]

/-- Coordinate algebra `R[X_{ij}]` of `n × n` matrices over `R`. -/
abbrev MatBialg (R : Type u) [CommRing R] (n : Type*) := MvPolynomial (n × n) R

/-- The generic `n × n` matrix `(X_{ij})` over `MatBialg R n`. -/
noncomputable def genericMatrix : Matrix n n (MatBialg R n) :=
  Matrix.of fun i j => MvPolynomial.X (i, j)

/-- The determinant polynomial `det(X_{ij}) ∈ R[X_{ij}]`. -/
noncomputable def detPoly : MatBialg R n :=
  (genericMatrix R n).det

/-- The comultiplication `X_{ij} ↦ ∑ k, X_{ik} ⊗ X_{kj}` on `MatBialg R n`. -/
noncomputable def matComul : MatBialg R n →ₐ[R] MatBialg R n ⊗[R] MatBialg R n :=
  MvPolynomial.aeval fun p : n × n =>
    ∑ k : n, MvPolynomial.X (p.1, k) ⊗ₜ[R] MvPolynomial.X (k, p.2)

/-- The counit `X_{ij} ↦ δ_{ij}` on `MatBialg R n`. -/
noncomputable def matCounit : MatBialg R n →ₐ[R] R :=
  MvPolynomial.aeval fun p : n × n => if p.1 = p.2 then (1 : R) else 0

omit [DecidableEq n] in
@[simp]
lemma matComul_X (i j : n) :
    matComul R n (MvPolynomial.X (i, j)) =
      ∑ k : n, MvPolynomial.X (i, k) ⊗ₜ[R] MvPolynomial.X (k, j) := by
  simp [matComul]

omit [Fintype n] in
@[simp]
lemma matCounit_X (i j : n) :
    matCounit R n (MvPolynomial.X (i, j)) = if i = j then (1 : R) else 0 := by
  simp [matCounit]

/-- `MatBialg R n = R[X_{ij}]` is a commutative `R`-bialgebra (the coordinate ring of the monoid
scheme `Mat_n`). -/
noncomputable instance instBialgebraMatBialg : Bialgebra R (MatBialg R n) :=
  Bialgebra.ofAlgHom (matComul R n) (matCounit R n)
    (by
      apply MvPolynomial.algHom_ext
      rintro ⟨i, j⟩
      simp only [AlgHom.comp_apply, matComul_X, map_sum, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, TensorProduct.sum_tmul, TensorProduct.tmul_sum, AlgEquiv.coe_toAlgHom,
        Algebra.TensorProduct.assoc_tmul]
      rw [Finset.sum_comm])
    (by
      apply MvPolynomial.algHom_ext
      rintro ⟨i, j⟩
      simp only [AlgHom.comp_apply, matComul_X, map_sum, Algebra.TensorProduct.map_tmul,
        matCounit_X, AlgHom.id_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Ne.symm hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi)
    (by
      apply MvPolynomial.algHom_ext
      rintro ⟨i, j⟩
      simp only [AlgHom.comp_apply, matComul_X, map_sum, Algebra.TensorProduct.map_tmul,
        matCounit_X, AlgHom.id_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj)

/-- Key identity: `matComul (det X) = det X ⊗ det X` (the determinant is group-like). -/
lemma matComul_detPoly :
    matComul R n (detPoly R n) = detPoly R n ⊗ₜ[R] detPoly R n := by
  have hmat : (matComul R n).toRingHom.mapMatrix (genericMatrix R n) =
      Algebra.TensorProduct.includeLeftRingHom.mapMatrix (genericMatrix R n) *
      (Algebra.TensorProduct.includeRight (R := R) (A := MatBialg R n)
        (B := MatBialg R n)).toRingHom.mapMatrix (genericMatrix R n) := by
    ext i j
    simp [genericMatrix, Matrix.mul_apply]
  calc matComul R n (detPoly R n)
      = ((matComul R n).toRingHom.mapMatrix (genericMatrix R n)).det :=
        RingHom.map_det (matComul R n).toRingHom (genericMatrix R n)
    _ = (Algebra.TensorProduct.includeLeftRingHom.mapMatrix (genericMatrix R n)).det *
          ((Algebra.TensorProduct.includeRight (R := R) (A := MatBialg R n)
            (B := MatBialg R n)).toRingHom.mapMatrix (genericMatrix R n)).det := by
        rw [hmat, Matrix.det_mul]
    _ = (detPoly R n ⊗ₜ[R] (1 : MatBialg R n)) * ((1 : MatBialg R n) ⊗ₜ[R] detPoly R n) := by
        rw [← RingHom.map_det, ← RingHom.map_det]; rfl
    _ = detPoly R n ⊗ₜ[R] detPoly R n := by simp [detPoly]

/-- `matCounit (det X) = 1`. -/
lemma matCounit_detPoly : matCounit R n (detPoly R n) = 1 := by
  have hmat : (matCounit R n).toRingHom.mapMatrix (genericMatrix R n) = 1 := by
    ext i j
    simp [genericMatrix, Matrix.one_apply]
  calc matCounit R n (detPoly R n)
      = ((matCounit R n).toRingHom.mapMatrix (genericMatrix R n)).det :=
        RingHom.map_det (matCounit R n).toRingHom (genericMatrix R n)
    _ = (1 : Matrix n n R).det := by rw [hmat]
    _ = 1 := Matrix.det_one

/-- Coordinate Hopf algebra of `GL_n` over `R`: `R[X_{ij}, det⁻¹] = Localization.Away (det X)`. -/
abbrev GLHopf (R : Type u) [CommRing R] (n : Type*) [Fintype n] [DecidableEq n] :=
  Localization.Away (detPoly R n)

/-- The canonical algebra map `R[X_{ij}] →ₐ[R] GLHopf R n`. -/
noncomputable abbrev matToGL : MatBialg R n →ₐ[R] GLHopf R n :=
  IsScalarTower.toAlgHom R (MatBialg R n) (GLHopf R n)

/-- The coordinate function `X_{ij}` in `GLHopf R n`. -/
noncomputable abbrev glX (i j : n) : GLHopf R n :=
  matToGL R n (MvPolynomial.X (i, j))

/-- Lift an `R`-algebra homomorphism `φ : MatBialg R n →ₐ[R] T` sending `detPoly R n` to a unit
to an `R`-algebra homomorphism `GLHopf R n →ₐ[R] T`. -/
noncomputable def glLift {T : Type*} [CommRing T] [Algebra R T]
    (φ : MatBialg R n →ₐ[R] T) (hunit : IsUnit (φ (detPoly R n))) :
    GLHopf R n →ₐ[R] T :=
  { toRingHom := IsLocalization.Away.lift (detPoly R n) (g := φ.toRingHom) hunit
    commutes' := fun r => by
      change (IsLocalization.Away.lift (detPoly R n) (g := φ.toRingHom) hunit)
        (algebraMap (MatBialg R n) (GLHopf R n) (algebraMap R (MatBialg R n) r)) = _
      rw [IsLocalization.Away.lift_eq]
      exact φ.commutes r }

@[simp]
lemma glLift_algebraMap {T : Type*} [CommRing T] [Algebra R T]
    (φ : MatBialg R n →ₐ[R] T) (hunit : IsUnit (φ (detPoly R n))) (a : MatBialg R n) :
    glLift R n φ hunit (algebraMap (MatBialg R n) (GLHopf R n) a) = φ a :=
  IsLocalization.Away.lift_eq (detPoly R n) hunit a

@[simp]
lemma glLift_matToGL {T : Type*} [CommRing T] [Algebra R T]
    (φ : MatBialg R n →ₐ[R] T) (hunit : IsUnit (φ (detPoly R n))) (a : MatBialg R n) :
    glLift R n φ hunit (matToGL R n a) = φ a :=
  glLift_algebraMap R n φ hunit a

/-- The generic invertible matrix in `Matrix n n (GLHopf R n)`. -/
noncomputable def glGenericMatrix : Matrix n n (GLHopf R n) :=
  (matToGL R n).toRingHom.mapMatrix (genericMatrix R n)

lemma glGenericMatrix_det : (glGenericMatrix R n).det = matToGL R n (detPoly R n) :=
  (RingHom.map_det (matToGL R n).toRingHom (genericMatrix R n)).symm

lemma isUnit_det_glGenericMatrix : IsUnit (glGenericMatrix R n).det := by
  rw [glGenericMatrix_det]
  exact IsLocalization.Away.algebraMap_isUnit (detPoly R n)

/-- The inverse of the generic matrix in `Matrix n n (GLHopf R n)`, given by `det⁻¹ • adjugate(X)`. -/
noncomputable def glInvMatrix : Matrix n n (GLHopf R n) :=
  (((isUnit_det_glGenericMatrix R n).unit⁻¹ : (GLHopf R n)ˣ) : GLHopf R n) •
    (glGenericMatrix R n).adjugate

lemma glInvMatrix_mul_glGenericMatrix :
    glInvMatrix R n * glGenericMatrix R n = 1 := by
  rw [glInvMatrix, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul,
    Units.inv_mul_of_eq (isUnit_det_glGenericMatrix R n).unit_spec, one_smul]

lemma glGenericMatrix_mul_glInvMatrix :
    glGenericMatrix R n * glInvMatrix R n = 1 := by
  rw [glInvMatrix, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul,
    Units.inv_mul_of_eq (isUnit_det_glGenericMatrix R n).unit_spec, one_smul]

lemma isUnit_det_glInvMatrix : IsUnit (glInvMatrix R n).det := by
  refine IsUnit.of_mul_eq_one (glGenericMatrix R n).det ?_
  rw [← Matrix.det_mul, glInvMatrix_mul_glGenericMatrix, Matrix.det_one]

/-- Comultiplication on `GLHopf R n`. -/
noncomputable def glComul : GLHopf R n →ₐ[R] GLHopf R n ⊗[R] GLHopf R n :=
  let φ : MatBialg R n →ₐ[R] GLHopf R n ⊗[R] GLHopf R n :=
    (Algebra.TensorProduct.map (matToGL R n) (matToGL R n)).comp (matComul R n)
  have hunit : IsUnit (φ (detPoly R n)) := by
    simp only [φ, AlgHom.comp_apply, matComul_detPoly, Algebra.TensorProduct.map_tmul]
    have hu : IsUnit (matToGL R n (detPoly R n)) :=
      IsLocalization.Away.algebraMap_isUnit (detPoly R n)
    have h1 : IsUnit (matToGL R n (detPoly R n) ⊗ₜ[R] (1 : GLHopf R n)) :=
      hu.map Algebra.TensorProduct.includeLeftRingHom
    have h2 : IsUnit ((1 : GLHopf R n) ⊗ₜ[R] matToGL R n (detPoly R n)) :=
      hu.map (Algebra.TensorProduct.includeRight (R := R) (A := GLHopf R n)
        (B := GLHopf R n)).toRingHom
    simpa using h1.mul h2
  glLift R n φ hunit

/-- Counit on `GLHopf R n`. -/
noncomputable def glCounit : GLHopf R n →ₐ[R] R :=
  glLift R n (matCounit R n) (by rw [matCounit_detPoly]; exact isUnit_one)

/-- Antipode on `GLHopf R n`, sending `X_{ij} ↦ (X⁻¹)_{ij} = det⁻¹ * adjugate(X)_{ij}`. -/
noncomputable def glAntipode : GLHopf R n →ₐ[R] GLHopf R n :=
  let ψ : MatBialg R n →ₐ[R] GLHopf R n :=
    MvPolynomial.aeval fun p : n × n => glInvMatrix R n p.1 p.2
  have hdet : ψ (detPoly R n) = (glInvMatrix R n).det := by
    calc ψ (detPoly R n)
        = (ψ.toRingHom.mapMatrix (genericMatrix R n)).det := RingHom.map_det ψ.toRingHom _
      _ = (glInvMatrix R n).det := by congr 1; ext i j; simp [genericMatrix, ψ]
  glLift R n ψ (hdet ▸ isUnit_det_glInvMatrix R n)

@[simp]
lemma glComul_glX (i j : n) :
    glComul R n (glX R n i j) = ∑ k : n, glX R n i k ⊗ₜ[R] glX R n k j := by
  simp [glComul, glX, matComul_X]

@[simp]
lemma glCounit_glX (i j : n) :
    glCounit R n (glX R n i j) = if i = j then (1 : R) else 0 := by
  simp [glCounit, glX, matCounit_X]

@[simp]
lemma glAntipode_glX (i j : n) :
    glAntipode R n (glX R n i j) = glInvMatrix R n i j := by
  simp [glAntipode, glX]

@[simp]
lemma glComul_detPoly :
    glComul R n (matToGL R n (detPoly R n)) =
      matToGL R n (detPoly R n) ⊗ₜ[R] matToGL R n (detPoly R n) := by
  simp [glComul, matComul_detPoly]

@[simp]
lemma glCounit_detPoly : glCounit R n (matToGL R n (detPoly R n)) = 1 := by
  simp [glCounit, matCounit_detPoly]

/-- Helper extensionality for `R`-algebra homomorphisms out of `GLHopf R n`. -/
lemma glHopf_algHom_ext {T : Type*} [CommSemiring T] [Algebra R T]
    {f g : GLHopf R n →ₐ[R] T} (h : ∀ i j : n, f (glX R n i j) = g (glX R n i j)) : f = g := by
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (detPoly R n))
  have h' : f.comp (matToGL R n) = g.comp (matToGL R n) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, j⟩
    exact h i j
  exact congrArg AlgHom.toRingHom h'

/-- `GLHopf R n = R[X_{ij}, det⁻¹]` is a commutative `R`-bialgebra. -/
noncomputable instance instBialgebraGLHopf : Bialgebra R (GLHopf R n) :=
  Bialgebra.ofAlgHom (glComul R n) (glCounit R n)
    (by
      apply AlgHom.toRingHom_injective
      apply IsLocalization.ringHom_ext (Submonoid.powers (detPoly R n))
      have h' : ((Algebra.TensorProduct.assoc R R R (GLHopf R n) (GLHopf R n) (GLHopf R n)).toAlgHom.comp
          ((Algebra.TensorProduct.map (glComul R n) (AlgHom.id R (GLHopf R n))).comp
            (glComul R n))).comp (matToGL R n) =
          ((Algebra.TensorProduct.map (AlgHom.id R (GLHopf R n)) (glComul R n)).comp
            (glComul R n)).comp (matToGL R n) := by
        apply MvPolynomial.algHom_ext
        rintro ⟨i, j⟩
        simp only [AlgHom.comp_apply, glComul_glX, map_sum, Algebra.TensorProduct.map_tmul,
          AlgHom.id_apply, TensorProduct.sum_tmul, TensorProduct.tmul_sum, AlgEquiv.coe_toAlgHom,
          Algebra.TensorProduct.assoc_tmul, glX]
        rw [Finset.sum_comm]
      exact congrArg AlgHom.toRingHom h')
    (by
      apply glHopf_algHom_ext R n
      intro i j
      simp only [AlgHom.comp_apply, glComul_glX, map_sum, Algebra.TensorProduct.map_tmul,
        glCounit_glX, AlgHom.id_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Ne.symm hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi)
    (by
      apply glHopf_algHom_ext R n
      intro i j
      simp only [AlgHom.comp_apply, glComul_glX, map_sum, Algebra.TensorProduct.map_tmul,
        glCounit_glX, AlgHom.id_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj)

/-- `GLHopf R n = R[X_{ij}, det⁻¹]` is a commutative `R`-Hopf algebra. -/
noncomputable instance instHopfAlgebraGLHopf : HopfAlgebra R (GLHopf R n) :=
  HopfAlgebra.ofAlgHom (glAntipode R n)
    (by
      apply glHopf_algHom_ext R n
      intro i j
      change (Algebra.TensorProduct.lift (glAntipode R n) (AlgHom.id R (GLHopf R n))
        (fun _ _ => Commute.all _ _)) (glComul R n (glX R n i j)) =
        algebraMap R (GLHopf R n) (glCounit R n (glX R n i j))
      rw [glComul_glX, glCounit_glX, map_sum]
      simp only [Algebra.TensorProduct.lift_tmul, glAntipode_glX, AlgHom.id_apply]
      have hmul : ∑ k : n, glInvMatrix R n i k * glX R n k j = if i = j then 1 else 0 := by
        have := congrArg (fun M => M i j) (glInvMatrix_mul_glGenericMatrix R n)
        simpa [Matrix.mul_apply, glGenericMatrix, genericMatrix, glX, Matrix.one_apply] using this
      rw [hmul]
      split_ifs <;> simp)
    (by
      apply glHopf_algHom_ext R n
      intro i j
      change (Algebra.TensorProduct.lift (AlgHom.id R (GLHopf R n)) (glAntipode R n)
        (fun _ _ => Commute.all _ _)) (glComul R n (glX R n i j)) =
        algebraMap R (GLHopf R n) (glCounit R n (glX R n i j))
      rw [glComul_glX, glCounit_glX, map_sum]
      simp only [Algebra.TensorProduct.lift_tmul, glAntipode_glX, AlgHom.id_apply]
      have hmul : ∑ k : n, glX R n i k * glInvMatrix R n k j = if i = j then 1 else 0 := by
        have := congrArg (fun M => M i j) (glGenericMatrix_mul_glInvMatrix R n)
        simpa [Matrix.mul_apply, glGenericMatrix, genericMatrix, glX, Matrix.one_apply] using this
      rw [hmul]
      split_ifs <;> simp)

/-- The general linear group scheme `GL_n = Spec R[X_{ij}, det⁻¹]` over `Spec R`. -/
noncomputable abbrev GLScheme (R : Type u) [CommRing R] (n : Type) [Fintype n] [DecidableEq n] :
    Over (Spec ↧R) :=
  (Spec ↧(GLHopf R n)).asOver (Spec ↧R)

/-- Functor of points of `GL_n`: for every `R`-algebra `T`,
`WithConv (GLHopf R n →ₐ[R] T) ≃* Matrix.GeneralLinearGroup n T`. -/
noncomputable def GLHopf.pointsEquiv (R T : Type u) [CommRing R] [CommRing T] [Algebra R T]
    (n : Type*) [Fintype n] [DecidableEq n] :
    WithConv (GLHopf R n →ₐ[R] T) ≃* Matrix.GeneralLinearGroup n T where
  toFun f :=
    { val := Matrix.of fun i j => f.ofConv (glX R n i j)
      inv := Matrix.of fun i j => f.ofConv (glAntipode R n (glX R n i j))
      val_inv := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.of_apply, glAntipode_glX, ← map_mul, ← map_sum]
        have h := congrArg (fun M => f.ofConv (M i j)) (glGenericMatrix_mul_glInvMatrix R n)
        simpa [Matrix.mul_apply, glGenericMatrix, genericMatrix, glX, Matrix.one_apply] using h
      inv_val := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.of_apply, glAntipode_glX, ← map_mul, ← map_sum]
        have h := congrArg (fun M => f.ofConv (M i j)) (glInvMatrix_mul_glGenericMatrix R n)
        simpa [Matrix.mul_apply, glGenericMatrix, genericMatrix, glX, Matrix.one_apply] using h }
  invFun g :=
    let ψ : MatBialg R n →ₐ[R] T := MvPolynomial.aeval fun p : n × n => (g : Matrix n n T) p.1 p.2
    have hdet : ψ (detPoly R n) = (g : Matrix n n T).det := by
      calc ψ (detPoly R n)
          = (ψ.toRingHom.mapMatrix (genericMatrix R n)).det := RingHom.map_det ψ.toRingHom _
        _ = (g : Matrix n n T).det := by congr 1; ext i j; simp [genericMatrix, ψ]
    have hunit : IsUnit (ψ (detPoly R n)) := hdet ▸ Matrix.isUnit_det_of_invertible (g : Matrix n n T)
    WithConv.toConv (glLift R n ψ hunit)
  left_inv f := by
    apply WithConv.ofConv_injective
    apply glHopf_algHom_ext R n
    intro i j
    simp [glX]
  right_inv g := by
    ext i j
    simp [glX]
  map_mul' f₁ f₂ := by
    ext i j
    change (f₁ * f₂).ofConv (glX R n i j) =
      ∑ k : n, f₁.ofConv (glX R n i k) * f₂.ofConv (glX R n k j)
    simp only [AlgHom.convMul_def]
    change (Algebra.TensorProduct.lmul' R)
      ((Algebra.TensorProduct.map f₁.ofConv f₂.ofConv) (glComul R n (glX R n i j))) = _
    rw [glComul_glX, map_sum, map_sum]
    simp

/-- The determinant homomorphism `GmHopf R →ₐc[R] GLHopf R n` sending `T 1 ↦ det(X)`. -/
noncomputable def detBialgHom : GmHopf R →ₐc[R] GLHopf R n :=
  let u : (GLHopf R n)ˣ := (isUnit_det_glGenericMatrix R n).unit
  let φ : GmHopf R →ₐ[R] GLHopf R n := GmHopf.evalUnit R u
  have hφ_one : φ (LaurentPolynomial.T 1) = matToGL R n (detPoly R n) := by
    simp only [φ, GmHopf.evalUnit_T, zpow_one, u]
    rw [(isUnit_det_glGenericMatrix R n).unit_spec, glGenericMatrix_det]
  { __ := φ
    map_smul' := fun r x => map_smul φ r x
    counit_comp := by
      have h : (Bialgebra.counitAlgHom R (GLHopf R n)).comp φ =
          Bialgebra.counitAlgHom R (GmHopf R) := by
        apply GmHopf.algHom_ext R
        simp only [AlgHom.comp_apply, hφ_one]
        change glCounit R n (matToGL R n (detPoly R n)) =
          Coalgebra.counit (R := R) (AddMonoidAlgebra.single (1 : ℤ) (1 : R))
        rw [glCounit_detPoly]
        simp
      exact congrArg AlgHom.toLinearMap h
    map_comp_comul := by
      have h : (Bialgebra.comulAlgHom R (GLHopf R n)).comp φ =
          (Algebra.TensorProduct.map φ φ).comp (Bialgebra.comulAlgHom R (GmHopf R)) := by
        apply GmHopf.algHom_ext R
        simp only [AlgHom.comp_apply, hφ_one]
        change glComul R n (matToGL R n (detPoly R n)) =
          Algebra.TensorProduct.map φ φ
            (Coalgebra.comul (R := R) (AddMonoidAlgebra.single (1 : ℤ) (1 : R)))
        rw [glComul_detPoly, AddMonoidAlgebra.comul_single]
        change matToGL R n (detPoly R n) ⊗ₜ[R] matToGL R n (detPoly R n) =
          Algebra.TensorProduct.map φ φ (LaurentPolynomial.T 1 ⊗ₜ[R] LaurentPolynomial.T 1)
        rw [Algebra.TensorProduct.map_tmul, hφ_one]
      apply LinearMap.ext; intro a
      exact (AlgHom.congr_fun h a).symm }

/-- The determinant homomorphism `det : GL_n ⟶ 𝔾ₘ` of group schemes over `Spec R`. -/
noncomputable def detHom (R : Type u) [CommRing R] (n : Type) [Fintype n] [DecidableEq n] :
    GLScheme R n ⟶ Gm R :=
  ((hopfSpec ↧R).map (CommHopfAlgCat.ofHom (detBialgHom R n)).op).hom.hom

instance isMonHom_detHom (R : Type u) [CommRing R] (n : Type) [Fintype n] [DecidableEq n] :
    IsMonHom (detHom R n) :=
  (((hopfSpec ↧R).map (CommHopfAlgCat.ofHom (detBialgHom R n)).op).hom).isMonHom_hom

/-! ### The Special Linear Group Scheme `SL_n` as a closed subgroup scheme of `GL_n` -/

/-- The Hopf ideal `(det X - 1)` in `GLHopf R n` defining `SL_n ≤ GL_n`. -/
noncomputable def slIdeal : Ideal (GLHopf R n) :=
  Ideal.span {matToGL R n (detPoly R n) - 1}

lemma glAntipode_detPoly :
    glAntipode R n (matToGL R n (detPoly R n)) * matToGL R n (detPoly R n) = 1 := by
  have h : glAntipode R n (matToGL R n (detPoly R n)) = (glInvMatrix R n).det := by
    rw [glAntipode, glLift_matToGL]
    calc (MvPolynomial.aeval fun p : n × n => glInvMatrix R n p.1 p.2) (detPoly R n)
        = ((MvPolynomial.aeval fun p : n × n => glInvMatrix R n p.1 p.2).toRingHom.mapMatrix
            (genericMatrix R n)).det := RingHom.map_det _ _
      _ = (glInvMatrix R n).det := by congr 1; ext i j; simp [genericMatrix]
  rw [h, ← glGenericMatrix_det, ← Matrix.det_mul, glInvMatrix_mul_glGenericMatrix, Matrix.det_one]

/-- Helper: an ideal `I` of a commutative `R`-Hopf algebra `A` generated by a set `S` is a Hopf
ideal if every generator `s ∈ S` satisfies `ε(s) = 0`, `S(s) ∈ I`, and `Δ(s) ∈ ker(π ⊗ π)`. -/
lemma isHopfIdeal_span {A : Type*} [CommRing A] [HopfAlgebra R A] (S : Set A)
    (hcounit : ∀ s ∈ S, Bialgebra.counitAlgHom R A s = 0)
    (hcomul : ∀ s ∈ S,
      Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R (Ideal.span S))
        (Ideal.Quotient.mkₐ R (Ideal.span S)) (Bialgebra.comulAlgHom R A s) = 0)
    (hantipode : ∀ s ∈ S, HopfAlgebra.antipode R s ∈ Ideal.span S) :
    (Ideal.span S).IsHopfIdeal R := by
  let I := Ideal.span S
  have hker_counit : I ≤ RingHom.ker (Bialgebra.counitAlgHom R A).toRingHom := by
    rw [Ideal.span_le]; intro s hs; exact hcounit s hs
  have hker_comul : I ≤ RingHom.ker ((Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R I)
      (Ideal.Quotient.mkₐ R I)).comp (Bialgebra.comulAlgHom R A)).toRingHom := by
    rw [Ideal.span_le]; intro s hs; exact hcomul s hs
  have hker_anti : I ≤ Ideal.comap (HopfAlgebra.antipodeAlgHom R A).toRingHom I := by
    rw [Ideal.span_le]; intro s hs; exact hantipode s hs
  have : (I.restrictScalars R).IsCoideal :=
    { counit_eq_zero := fun x hx => hker_counit hx
      map_mkQ_comul_eq_zero := fun x hx => hker_comul hx }
  exact { antipode_mem := fun _ hx => hker_anti hx }

instance isHopfIdeal_slIdeal : (slIdeal R n).IsHopfIdeal R := by
  apply isHopfIdeal_span R {matToGL R n (detPoly R n) - 1}
  · rintro _ rfl
    change glCounit R n (matToGL R n (detPoly R n) - 1) = 0
    rw [map_sub, map_one, glCounit_detPoly, sub_self]
  · rintro _ rfl
    have hq : Ideal.Quotient.mkₐ R (Ideal.span {matToGL R n (detPoly R n) - 1})
        (matToGL R n (detPoly R n)) = 1 := by
      rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mkₐ R _), ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    change Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R _) (Ideal.Quotient.mkₐ R _)
      (glComul R n (matToGL R n (detPoly R n) - 1)) = 0
    rw [map_sub, map_one, glComul_detPoly, map_sub, map_one, Algebra.TensorProduct.map_tmul, hq,
      Algebra.TensorProduct.one_def, sub_self]
  · rintro _ rfl
    change glAntipode R n (matToGL R n (detPoly R n) - 1) ∈ slIdeal R n
    rw [map_sub, map_one]
    have hprod := glAntipode_detPoly R n
    have hrew : glAntipode R n (matToGL R n (detPoly R n)) - 1 =
        -(glAntipode R n (matToGL R n (detPoly R n))) * (matToGL R n (detPoly R n) - 1) := by
      rw [mul_sub, neg_mul, neg_mul, hprod, mul_one]
      ring
    rw [hrew]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

/-- The coordinate Hopf algebra of `SL_n` over `R`: `GLHopf R n ⧸ (det X - 1)`. -/
abbrev SLHopf (R : Type u) [CommRing R] (n : Type*) [Fintype n] [DecidableEq n] :=
  GLHopf R n ⧸ slIdeal R n

/-- `SL_n` as a closed subgroup scheme of `GL_n` over `Spec R`. -/
noncomputable def SLSubgroup (R : Type u) [CommRing R] (n : Type) [Fintype n] [DecidableEq n] :
    ClosedSubgroupScheme (GLScheme R n) :=
  ClosedSubgroupScheme.ofHopfIdeal R (GLHopf R n) (slIdeal R n)

/-- The special linear group scheme `SL_n` over `Spec R`. -/
noncomputable abbrev SLScheme (R : Type u) [CommRing R] (n : Type) [Fintype n] [DecidableEq n] :
    Over (Spec ↧R) :=
  (SLSubgroup R n).carrier

/-- Functor of points of `SL_n`: for every `R`-algebra `T`,
`WithConv (SLHopf R n →ₐ[R] T) ≃* Matrix.SpecialLinearGroup n T`. -/
noncomputable def SLHopf.pointsEquiv (R T : Type u) [CommRing R] [CommRing T] [Algebra R T]
    (n : Type*) [Fintype n] [DecidableEq n] :
    WithConv (SLHopf R n →ₐ[R] T) ≃* Matrix.SpecialLinearGroup n T where
  toFun f :=
    let fGL : WithConv (GLHopf R n →ₐ[R] T) :=
      WithConv.toConv (f.ofConv.comp (Ideal.Quotient.mkₐ R (slIdeal R n)))
    let M : Matrix n n T := (GLHopf.pointsEquiv R T n fGL : Matrix n n T)
    ⟨M, by
      have hdet : fGL.ofConv (matToGL R n (detPoly R n)) = M.det := by
        calc fGL.ofConv (matToGL R n (detPoly R n))
            = ((fGL.ofConv.comp (matToGL R n)).toRingHom.mapMatrix (genericMatrix R n)).det :=
              RingHom.map_det (fGL.ofConv.comp (matToGL R n)).toRingHom (genericMatrix R n)
          _ = M.det := rfl
      rw [← hdet]
      have hmem : matToGL R n (detPoly R n) - 1 ∈ slIdeal R n :=
        Ideal.subset_span (Set.mem_singleton _)
      have h0 : fGL.ofConv (matToGL R n (detPoly R n) - 1) = 0 := by
        change f.ofConv (Ideal.Quotient.mk (slIdeal R n) (matToGL R n (detPoly R n) - 1)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
      rwa [map_sub, map_one, sub_eq_zero] at h0⟩
  invFun g :=
    let fGL : GLHopf R n →ₐ[R] T :=
      ((GLHopf.pointsEquiv R T n).symm (Matrix.SpecialLinearGroup.toGL g)).ofConv
    WithConv.toConv (Ideal.Quotient.liftₐ (slIdeal R n) fGL (by
      intro a ha
      rw [slIdeal, Ideal.mem_span_singleton] at ha
      obtain ⟨c, rfl⟩ := ha
      rw [map_mul, map_sub, map_one]
      have hdet : fGL (matToGL R n (detPoly R n)) = 1 := by
        calc fGL (matToGL R n (detPoly R n))
            = ((fGL.comp (matToGL R n)).toRingHom.mapMatrix (genericMatrix R n)).det :=
              RingHom.map_det (fGL.comp (matToGL R n)).toRingHom (genericMatrix R n)
          _ = (g : Matrix n n T).det := by
              congr 1; ext i j
              exact congrArg (fun M : Matrix.GeneralLinearGroup n T => (M : Matrix n n T) i j)
                ((GLHopf.pointsEquiv R T n).right_inv (Matrix.SpecialLinearGroup.toGL g))
          _ = 1 := g.prop
      rw [hdet, sub_self, zero_mul]))
  left_inv f := by
    apply WithConv.ofConv_injective
    apply Ideal.Quotient.algHom_ext
    apply glHopf_algHom_ext R n
    intro i j
    have h := congrArg (fun M : Matrix.GeneralLinearGroup n T => (M : Matrix n n T) i j)
      ((GLHopf.pointsEquiv R T n).right_inv
        (Matrix.SpecialLinearGroup.toGL
          ⟨(GLHopf.pointsEquiv R T n (WithConv.toConv
            (f.ofConv.comp (Ideal.Quotient.mkₐ R (slIdeal R n)))) : Matrix n n T), by
              let fGL : WithConv (GLHopf R n →ₐ[R] T) :=
                WithConv.toConv (f.ofConv.comp (Ideal.Quotient.mkₐ R (slIdeal R n)))
              have hdet : fGL.ofConv (matToGL R n (detPoly R n)) =
                  (GLHopf.pointsEquiv R T n fGL : Matrix n n T).det :=
                RingHom.map_det (fGL.ofConv.comp (matToGL R n)).toRingHom (genericMatrix R n)
              rw [← hdet]
              have hmem : matToGL R n (detPoly R n) - 1 ∈ slIdeal R n :=
                Ideal.subset_span (Set.mem_singleton _)
              have h0 : fGL.ofConv (matToGL R n (detPoly R n) - 1) = 0 := by
                change f.ofConv (Ideal.Quotient.mk (slIdeal R n) (matToGL R n (detPoly R n) - 1)) = 0
                rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
              rwa [map_sub, map_one, sub_eq_zero] at h0⟩))
    exact h
  right_inv g := by
    ext i j
    exact congrArg (fun M : Matrix.GeneralLinearGroup n T => (M : Matrix n n T) i j)
      ((GLHopf.pointsEquiv R T n).right_inv (Matrix.SpecialLinearGroup.toGL g))
  map_mul' f₁ f₂ := by
    ext i j
    change (f₁ * f₂).ofConv (Ideal.Quotient.mkₐ R (slIdeal R n) (glX R n i j)) =
      ∑ k : n, f₁.ofConv (Ideal.Quotient.mkₐ R (slIdeal R n) (glX R n i k)) *
        f₂.ofConv (Ideal.Quotient.mkₐ R (slIdeal R n) (glX R n k j))
    rw [AlgHom.convMul_def]
    change (Algebra.TensorProduct.lmul' R)
      ((Algebra.TensorProduct.map f₁.ofConv f₂.ofConv)
        (Coalgebra.comul (R := R) (Ideal.Quotient.mk (slIdeal R n) (glX R n i j)))) = _
    rw [Bialgebra.Quotient.comul_mk]
    change (Algebra.TensorProduct.lmul' R)
      ((Algebra.TensorProduct.map f₁.ofConv f₂.ofConv)
        ((TensorProduct.map (Ideal.Quotient.mkₐ R (slIdeal R n)).toLinearMap
          (Ideal.Quotient.mkₐ R (slIdeal R n)).toLinearMap) (glComul R n (glX R n i j)))) = _
    rw [glComul_glX, map_sum, map_sum, map_sum]
    simp

end MatrixGroups

/-! ### Diagonal Torus `T_m`, Upper Triangular Borel `B_m`, and Unipotent Subgroup `U_m` of `GL_m` -/

section StandardSubgroups

variable (R : Type u) [CommRing R] (m : ℕ)

/-- Helper: in any commutative ring `A`, if an `m × m` matrix `M` is upper triangular
(`∀ i j, j < i → M i j = 0`), then its adjugate is also upper triangular. -/
lemma adjugate_eq_zero_of_upperTriangular {A : Type*} [CommRing A]
    (M : Matrix (Fin m) (Fin m) A) (hM : ∀ i j : Fin m, j < i → M i j = 0)
    (i j : Fin m) (hij : j < i) : M.adjugate i j = 0 := by
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ _
  suffices ∃ k : Fin m, (M.updateRow j (Pi.single i 1)) (σ k) k = 0 by
    obtain ⟨k, hk⟩ := this
    have hprod : ∏ r : Fin m, (M.updateRow j (Pi.single i 1)) (σ r) r = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) hk
    rw [hprod, smul_zero]
  by_contra h
  push Not at h
  have hσi : σ i = j := by
    by_contra hne
    have h0 := h (σ⁻¹ j)
    have hinv : σ (σ⁻¹ j) = j := Equiv.apply_symm_apply σ j
    rw [hinv, Matrix.updateRow_self] at h0
    have hki : σ⁻¹ j ≠ i := fun heq => hne (by rw [← heq, hinv])
    exact h0 (Pi.single_eq_of_ne hki 1)
  have hle : ∀ k : Fin m, k ≠ i → σ k ≤ k := by
    intro k hk
    have hne : σ k ≠ j := fun heq => hk (σ.injective (heq.trans hσi.symm))
    have h0 := h k
    rw [Matrix.updateRow_ne hne] at h0
    exact not_lt.mp fun hlt => h0 (hM (σ k) k hlt)
  have hsum_eq : ∑ k : Fin m, (σ k).val = ∑ k : Fin m, k.val :=
    Equiv.sum_comp σ (fun k : Fin m => k.val)
  have hsum_lt : ∑ k : Fin m, (σ k).val < ∑ k : Fin m, k.val := by
    apply Finset.sum_lt_sum
    · intro k _
      by_cases hk : k = i
      · subst hk; rw [hσi]; exact le_of_lt hij
      · exact hle k hk
    · exact ⟨i, Finset.mem_univ i, by rw [hσi]; exact hij⟩
  exact (ne_of_lt hsum_lt) hsum_eq

/-- The Hopf ideal in `GLHopf R (Fin m)` generated by off-diagonal entries `{X_{ij} | i ≠ j}`,
cutting out the diagonal torus `T_m ≤ GL_m`. -/
noncomputable def diagIdeal : Ideal (GLHopf R (Fin m)) :=
  Ideal.span {a | ∃ i j : Fin m, i ≠ j ∧ a = glX R (Fin m) i j}

/-- The Hopf ideal in `GLHopf R (Fin m)` generated by lower-triangular entries `{X_{ij} | j < i}`,
cutting out the upper triangular Borel subgroup scheme `B_m ≤ GL_m`. -/
noncomputable def borelIdeal : Ideal (GLHopf R (Fin m)) :=
  Ideal.span {a | ∃ i j : Fin m, j < i ∧ a = glX R (Fin m) i j}

instance isHopfIdeal_borelIdeal : (borelIdeal R m).IsHopfIdeal R := by
  apply isHopfIdeal_span R {a | ∃ i j : Fin m, j < i ∧ a = glX R (Fin m) i j}
  · rintro _ ⟨i, j, hij, rfl⟩
    change glCounit R (Fin m) (glX R (Fin m) i j) = 0
    rw [glCounit_glX]
    simp [ne_of_gt hij]
  · rintro _ ⟨i, j, hij, rfl⟩
    change Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R (borelIdeal R m))
      (Ideal.Quotient.mkₐ R (borelIdeal R m)) (glComul R (Fin m) (glX R (Fin m) i j)) = 0
    rw [glComul_glX, map_sum]
    apply Finset.sum_eq_zero
    intro k _
    rw [Algebra.TensorProduct.map_tmul]
    by_cases hki : k < i
    · have h0 : Ideal.Quotient.mkₐ R (borelIdeal R m) (glX R (Fin m) i k) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, k, hki, rfl⟩)
      rw [h0, TensorProduct.zero_tmul]
    · have hjk : j < k := lt_of_lt_of_le hij (not_lt.mp hki)
      have h0 : Ideal.Quotient.mkₐ R (borelIdeal R m) (glX R (Fin m) k j) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨k, j, hjk, rfl⟩)
      rw [h0, TensorProduct.tmul_zero]
  · rintro _ ⟨i, j, hij, rfl⟩
    change glAntipode R (Fin m) (glX R (Fin m) i j) ∈ borelIdeal R m
    rw [glAntipode_glX, glInvMatrix, Matrix.smul_apply, smul_eq_mul]
    apply Ideal.mul_mem_left
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    let q := Ideal.Quotient.mk (borelIdeal R m)
    have hq : q ((glGenericMatrix R (Fin m)).adjugate i j) =
        (q.mapMatrix (glGenericMatrix R (Fin m))).adjugate i j := by
      have := congrArg (fun M => M i j) (RingHom.map_adjugate q (glGenericMatrix R (Fin m)))
      exact this
    rw [hq]
    apply adjugate_eq_zero_of_upperTriangular
    · intro r c hcr
      change q (glX R (Fin m) r c) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨r, c, hcr, rfl⟩)
    · exact hij

instance isHopfIdeal_diagIdeal : (diagIdeal R m).IsHopfIdeal R := by
  apply isHopfIdeal_span R {a | ∃ i j : Fin m, i ≠ j ∧ a = glX R (Fin m) i j}
  · rintro _ ⟨i, j, hij, rfl⟩
    change glCounit R (Fin m) (glX R (Fin m) i j) = 0
    rw [glCounit_glX]; simp [hij]
  · rintro _ ⟨i, j, hij, rfl⟩
    change Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R (diagIdeal R m))
      (Ideal.Quotient.mkₐ R (diagIdeal R m)) (glComul R (Fin m) (glX R (Fin m) i j)) = 0
    rw [glComul_glX, map_sum]
    apply Finset.sum_eq_zero
    intro k _
    rw [Algebra.TensorProduct.map_tmul]
    by_cases hki : i ≠ k
    · have h0 : Ideal.Quotient.mkₐ R (diagIdeal R m) (glX R (Fin m) i k) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, k, hki, rfl⟩)
      rw [h0, TensorProduct.zero_tmul]
    · push Not at hki
      subst hki
      have h0 : Ideal.Quotient.mkₐ R (diagIdeal R m) (glX R (Fin m) i j) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, j, hij, rfl⟩)
      rw [h0, TensorProduct.tmul_zero]
  · rintro _ ⟨i, j, hij, rfl⟩
    change glAntipode R (Fin m) (glX R (Fin m) i j) ∈ diagIdeal R m
    rw [glAntipode_glX, glInvMatrix, Matrix.smul_apply, smul_eq_mul]
    apply Ideal.mul_mem_left
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    let q := Ideal.Quotient.mk (diagIdeal R m)
    have hq : q ((glGenericMatrix R (Fin m)).adjugate i j) =
        (q.mapMatrix (glGenericMatrix R (Fin m))).adjugate i j :=
      congrArg (fun M => M i j) (RingHom.map_adjugate q (glGenericMatrix R (Fin m)))
    rw [hq]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hT : (q.mapMatrix (glGenericMatrix R (Fin m)))ᵀ.adjugate j i = 0 := by
        apply adjugate_eq_zero_of_upperTriangular
        · intro r c hcr
          change q (glX R (Fin m) c r) = 0
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨c, r, ne_of_lt hcr, rfl⟩)
        · exact hlt
      have htr := congrArg (fun M => M j i)
        (Matrix.adjugate_transpose (q.mapMatrix (glGenericMatrix R (Fin m))))
      exact htr.trans hT
    · apply adjugate_eq_zero_of_upperTriangular
      · intro r c hcr
        change q (glX R (Fin m) r c) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨r, c, ne_of_gt hcr, rfl⟩)
      · exact hgt

/-- The Hopf ideal in `GLHopf R (Fin m)` cutting out the strictly upper triangular unipotent
subgroup scheme `U_m ≤ B_m ≤ GL_m` (generated by `{X_{ij} | j < i}` and `{X_{ii} - 1}`). -/
noncomputable def unipotentIdeal : Ideal (GLHopf R (Fin m)) :=
  Ideal.span ({a | ∃ i j : Fin m, j < i ∧ a = glX R (Fin m) i j} ∪
    {a | ∃ i : Fin m, a = glX R (Fin m) i i - 1})

/-- Helper: for a strictly upper triangular (unitriangular) matrix `M` over a commutative ring `A`,
its determinant is `1` and its adjugate has `1`s on the diagonal. -/
lemma adjugate_diag_of_unitriangular {A : Type*} [CommRing A]
    (M : Matrix (Fin m) (Fin m) A)
    (hlow : ∀ i j : Fin m, j < i → M i j = 0)
    (hdiag : ∀ i : Fin m, M i i = 1) (i : Fin m) :
    M.adjugate i i = 1 := by
  have hdet : M.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular (fun r c hrc => hlow r c hrc)]
    simp [hdiag]
  have hmul := congrArg (fun N => N i i) (Matrix.adjugate_mul M)
  simp only [Matrix.mul_apply, hdet, one_smul, Matrix.one_apply_eq] at hmul
  rw [Finset.sum_eq_single i] at hmul
  · rw [hdiag, mul_one] at hmul
    exact hmul
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · rw [adjugate_eq_zero_of_upperTriangular m M hlow i k hlt, zero_mul]
    · rw [hlow k i hgt, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

instance isHopfIdeal_unipotentIdeal : (unipotentIdeal R m).IsHopfIdeal R := by
  apply isHopfIdeal_span R ({a | ∃ i j : Fin m, j < i ∧ a = glX R (Fin m) i j} ∪
    {a | ∃ i : Fin m, a = glX R (Fin m) i i - 1})
  · rintro _ (⟨i, j, hij, rfl⟩ | ⟨i, rfl⟩)
    · change glCounit R (Fin m) (glX R (Fin m) i j) = 0
      rw [glCounit_glX]; simp [ne_of_gt hij]
    · change glCounit R (Fin m) (glX R (Fin m) i i - 1) = 0
      rw [map_sub, map_one, glCounit_glX]; simp
  · rintro _ (⟨i, j, hij, rfl⟩ | ⟨i, rfl⟩)
    · change Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R (unipotentIdeal R m))
        (Ideal.Quotient.mkₐ R (unipotentIdeal R m)) (glComul R (Fin m) (glX R (Fin m) i j)) = 0
      rw [glComul_glX, map_sum]
      apply Finset.sum_eq_zero
      intro k _
      rw [Algebra.TensorProduct.map_tmul]
      by_cases hki : k < i
      · have h0 : Ideal.Quotient.mkₐ R (unipotentIdeal R m) (glX R (Fin m) i k) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl ⟨i, k, hki, rfl⟩))
        rw [h0, TensorProduct.zero_tmul]
      · have hjk : j < k := lt_of_lt_of_le hij (not_lt.mp hki)
        have h0 : Ideal.Quotient.mkₐ R (unipotentIdeal R m) (glX R (Fin m) k j) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl ⟨k, j, hjk, rfl⟩))
        rw [h0, TensorProduct.tmul_zero]
    · change Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R (unipotentIdeal R m))
        (Ideal.Quotient.mkₐ R (unipotentIdeal R m))
        (glComul R (Fin m) (glX R (Fin m) i i - 1)) = 0
      rw [map_sub, map_one, glComul_glX, map_sub, map_one, map_sum]
      rw [Finset.sum_eq_single i]
      · rw [Algebra.TensorProduct.map_tmul]
        have hi : Ideal.Quotient.mkₐ R (unipotentIdeal R m) (glX R (Fin m) i i) = 1 := by
          rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mkₐ R (unipotentIdeal R m)), ← map_sub]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr ⟨i, rfl⟩))
        rw [hi, Algebra.TensorProduct.one_def, sub_self]
      · intro k _ hki
        rw [Algebra.TensorProduct.map_tmul]
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · have h0 : Ideal.Quotient.mkₐ R (unipotentIdeal R m) (glX R (Fin m) i k) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl ⟨i, k, hlt, rfl⟩))
          rw [h0, TensorProduct.zero_tmul]
        · have h0 : Ideal.Quotient.mkₐ R (unipotentIdeal R m) (glX R (Fin m) k i) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl ⟨k, i, hgt, rfl⟩))
          rw [h0, TensorProduct.tmul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
  · rintro _ (⟨i, j, hij, rfl⟩ | ⟨i, rfl⟩)
    · change glAntipode R (Fin m) (glX R (Fin m) i j) ∈ unipotentIdeal R m
      rw [glAntipode_glX, glInvMatrix, Matrix.smul_apply, smul_eq_mul]
      apply Ideal.mul_mem_left
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      let q := Ideal.Quotient.mk (unipotentIdeal R m)
      have hq : q ((glGenericMatrix R (Fin m)).adjugate i j) =
          (q.mapMatrix (glGenericMatrix R (Fin m))).adjugate i j :=
        congrArg (fun M => M i j) (RingHom.map_adjugate q (glGenericMatrix R (Fin m)))
      rw [hq]
      apply adjugate_eq_zero_of_upperTriangular
      · intro r c hcr
        change q (glX R (Fin m) r c) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl ⟨r, c, hcr, rfl⟩))
      · exact hij
    · change glAntipode R (Fin m) (glX R (Fin m) i i - 1) ∈ unipotentIdeal R m
      rw [map_sub, map_one, glAntipode_glX, glInvMatrix, Matrix.smul_apply, smul_eq_mul]
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_mul, sub_eq_zero]
      let q := Ideal.Quotient.mk (unipotentIdeal R m)
      have hlow : ∀ r c : Fin m, c < r → (q.mapMatrix (glGenericMatrix R (Fin m))) r c = 0 :=
        fun r c hcr => Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.subset_span (Or.inl ⟨r, c, hcr, rfl⟩))
      have hdiag : ∀ r : Fin m, (q.mapMatrix (glGenericMatrix R (Fin m))) r r = 1 := fun r => by
        rw [← sub_eq_zero]
        change q (glX R (Fin m) r r - 1) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr ⟨r, rfl⟩))
      have hdet_q : q (glGenericMatrix R (Fin m)).det = 1 := by
        rw [RingHom.map_det, Matrix.det_of_isUpperTriangular (fun r c hrc => hlow r c hrc)]
        simp [hdiag]
      have hinv_q : q (((isUnit_det_glGenericMatrix R (Fin m)).unit⁻¹ :
          (GLHopf R (Fin m))ˣ) : GLHopf R (Fin m)) = 1 := by
        have h1 : q (((isUnit_det_glGenericMatrix R (Fin m)).unit⁻¹ :
            (GLHopf R (Fin m))ˣ) : GLHopf R (Fin m)) *
            q (glGenericMatrix R (Fin m)).det = 1 := by
          rw [← map_mul, Units.inv_mul_of_eq (isUnit_det_glGenericMatrix R (Fin m)).unit_spec,
            map_one]
        rwa [hdet_q, mul_one] at h1
      have hadj_q : q ((glGenericMatrix R (Fin m)).adjugate i i) = 1 := by
        have hq : q ((glGenericMatrix R (Fin m)).adjugate i i) =
            (q.mapMatrix (glGenericMatrix R (Fin m))).adjugate i i :=
          congrArg (fun M => M i i) (RingHom.map_adjugate q (glGenericMatrix R (Fin m)))
        rw [hq]
        exact adjugate_diag_of_unitriangular m _ hlow hdiag i
      rw [hinv_q, hadj_q, one_mul]

/-- The diagonal torus `T_m` as a closed subgroup scheme of `GL_m` over `Spec R`. -/
noncomputable def diagTorus (R : Type u) [CommRing R] (m : ℕ) :
    ClosedSubgroupScheme (GLScheme R (Fin m)) :=
  ClosedSubgroupScheme.ofHopfIdeal R (GLHopf R (Fin m)) (diagIdeal R m)

/-- The upper triangular Borel subgroup `B_m` as a closed subgroup scheme of `GL_m` over `Spec R`. -/
noncomputable def upperBorelSubgroup (R : Type u) [CommRing R] (m : ℕ) :
    ClosedSubgroupScheme (GLScheme R (Fin m)) :=
  ClosedSubgroupScheme.ofHopfIdeal R (GLHopf R (Fin m)) (borelIdeal R m)

/-- The strictly upper triangular unipotent subgroup `U_m` as a closed subgroup scheme of `GL_m`
over `Spec R`. -/
noncomputable def upperUnipotentSubgroup (R : Type u) [CommRing R] (m : ℕ) :
    ClosedSubgroupScheme (GLScheme R (Fin m)) :=
  ClosedSubgroupScheme.ofHopfIdeal R (GLHopf R (Fin m)) (unipotentIdeal R m)

end StandardSubgroups

end GroupScheme

end AlgebraicGeometry
