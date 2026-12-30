import Papers.OnRelativeCompleteReducibility.G2.Roots.Connected
import Papers.OnRelativeCompleteReducibility.Rationality.Descent.CurveModel
import AlgGroups.Foundations.MatrixGroup.GLScalarEquiv

/-! # Universal matrix points for the G₂ root groups -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme AlgebraicGeometry.GroupScheme.«GL»
open WithConv Polynomial
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace SplitG2

variable {F k : Type u} [Field F] [Field k] [Algebra F k]

section Ring

variable {R : Type u} [CommRing R]

variable (R) in
noncomputable def unitMatrix : Transform R ≃* Matrix.GeneralLinearGroup (Fin 7) R :=
  (Matrix.GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv R _)).symm

lemma unitMatrix_apply (g : Transform R) (i j : Fin 7) :
    (unitMatrix R g : Matrix (Fin 7) (Fin 7) R) i j = g (Pi.single j 1) i := by
  have he : (unitMatrix R g).val.mulVec (Pi.single j 1) = g (Pi.single j 1) := by
    change (unitMatrix R).symm (unitMatrix R g) _ = _
    rw [MulEquiv.symm_apply_apply]
  rw [Matrix.mulVec_single_one] at he
  exact congrFun he i

lemma unitMatrix_root (d : Direction) (neg : Bool) (t : R) :
    (unitMatrix R (rootOp d neg t) : Matrix (Fin 7) (Fin 7) R) = rootMatrix d neg t := by
  ext i j
  exact unitMatrix_apply _ _ _

variable (F R) [Algebra F R] in
noncomputable def rootPoint (d : Direction) (neg : Bool) (t : R) :
    WithConv (GLHopf F (Fin 7) →ₐ[F] R) :=
  (GLHopf.pointsEquiv F R _).symm (unitMatrix R (rootOp d neg t))

lemma rootPoint_entry [Algebra F R] (d : Direction) (neg : Bool) (t : R) (i j : Fin 7) :
    (rootPoint F R d neg t).ofConv (glX F _ i j) = rootMatrix d neg t i j := by
  rw [rootPoint,matrix_entry,unitMatrix_root]

lemma post_rootPoint [Algebra F R] {T : Type u} [CommRing T] [Algebra F T]
    (φ : R →ₐ[F] T) (d : Direction) (neg : Bool) (t : R) :
    convPost F _ φ (rootPoint F R d neg t) = rootPoint F T d neg (φ t) := by
  apply ofConv_injective
  apply glHopf_algHom_ext F (Fin 7)
  intro i j
  rw [convPost_ofConv_apply,rootPoint_entry,rootPoint_entry]
  exact congrFun (congrFun (map_rootMatrix φ.toRingHom d neg t) i) j

end Ring

lemma unitMatrix_eq (u : Transform k) : unitMatrix k u = asMatrix k u := by
  apply Units.ext
  ext i j
  rw [unitMatrix_apply,asMatrix_apply]

variable (F) in
def rootCurves : Set (WithConv (GLHopf F (Fin 7) →ₐ[F] F[X])) :=
  {g | ∃ d neg, rootPoint F _ d neg Polynomial.X = g}

lemma eval_rootPoint {R : Type u} [CommRing R] [Algebra F R]
    (d : Direction) (neg : Bool) (t : R) :
    convPost F _ (Polynomial.aeval t) (rootPoint F _ d neg Polynomial.X) =
      rootPoint F R d neg t := by
  rw [post_rootPoint,Polynomial.aeval_X]

variable (F k) in
noncomputable def groundAction :
    WithConv (GLHopf F (Fin 7) →ₐ[F] k) ≃* Transform k :=
  (GLHopf.pointsEquiv F k _).trans (unitMatrix k).symm

theorem root_generated (z : WithConv (GLHopf F (Fin 7) →ₐ[F] k)) :
    z ∈ Parametrized.generated (rootCurves F) k ↔ Preserves (groundAction F k z) := by
  rw [← generation]
  have he (d : Direction) (neg : Bool) (t : k) :
      groundAction F k (rootPoint F k d neg t) = rootOp d neg t := by
    simp [groundAction,rootPoint]
  constructor
  · have hle : Parametrized.generated (rootCurves F) k ≤
        (Subgroup.closure (generators k)).comap (groundAction F k).toMonoidHom := by
      rw [Parametrized.generated,Subgroup.closure_le]
      rintro _ ⟨_,⟨d,neg,rfl⟩,t,rfl⟩
      rw [eval_rootPoint]
      exact Subgroup.subset_closure ⟨_,_,_,he d neg t⟩
    exact fun h => hle h
  · have hle : Subgroup.closure (generators k) ≤
        (Parametrized.generated (rootCurves F) k).comap (groundAction F k).symm.toMonoidHom := by
      rw [Subgroup.closure_le]
      rintro _ ⟨d,neg,t,rfl⟩
      change (groundAction F k).symm (rootOp d neg t) ∈ Parametrized.generated (rootCurves F) k
      rw [← he d neg t,MulEquiv.symm_apply_apply,← eval_rootPoint]
      exact Parametrized.curve_mem (rootCurves F) (c := rootPoint F _ d neg Polynomial.X) ⟨d,neg,rfl⟩ t
    intro h
    have hh := hle h
    rw [Subgroup.mem_comap,MulEquiv.coe_toMonoidHom,MulEquiv.symm_apply_apply] at hh
    exact hh

end SplitG2
