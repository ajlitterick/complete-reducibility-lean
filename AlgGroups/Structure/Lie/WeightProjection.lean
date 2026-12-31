/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Lie.WeightSpaceMap
import AlgGroups.Structure.Tori.SolvableConjugacy

/-! # Adjoint action on the weight projections of a point derivation -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

variable [IsAlgClosed k] [Algebra.FiniteType k A] [_root_.IsReduced A]
  (c : Cocharacter k (Spec[k] A))

/-- `Ad(λ(s))` acts on the `λ`-weight-`m` space by `s ^ m`. -/
lemma pdWeightProj_Ad_cocharEval (s : kˣ) (m : ℤ) (D : PointDerivation k A) :
    pdWeightProj c m (Ad (cocharEval (k := k) c s) D) = (s : k) ^ m • pdWeightProj c m D := by
  ext a
  rw [pdWeightProj_apply, Ad_apply, conjAlgEquiv_cocharEval_dynCoeff, map_smul,
    PointDerivation.smul_apply, pdWeightProj_apply, smul_eq_mul]

end AlgebraicGeometry.GroupScheme
