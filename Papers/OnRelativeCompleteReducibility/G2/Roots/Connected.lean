import AlgGroups.Structure.MatrixGroup.GLCurveGenerators
import AlgGroups.Structure.G2.Roots.RootNaturality
import Papers.OnRelativeCompleteReducibility.G2.Roots.Generation

/-! # Polynomial root curves and connectedness of the reduced group -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme AlgebraicGeometry.GroupScheme.«GL»
open scoped MonoidalCategory MonObj

universe u

namespace SplitG2

variable {k : Type u} [Field k]

open Polynomial

variable (k) in
noncomputable def asMatrix : Transform k ≃* Matrix.GeneralLinearGroup (Fin 7) k :=
  act.symm.trans (ofMatrix k).symm

lemma act_asMatrix (g : Transform k) : act (ofMatrix k (asMatrix k g)) = g := by
  simp [asMatrix]

lemma asMatrix_act (M : Matrix.GeneralLinearGroup (Fin 7) k) :
    asMatrix k (act (ofMatrix k M)) = M := by simp [asMatrix]

lemma asMatrix_apply (g : Transform k) (i j : Fin 7) :
    (asMatrix k g : Matrix (Fin 7) (Fin 7) k) i j = g (Pi.single j 1) i := by
  have he := act_matrix (asMatrix k g) (Pi.single j 1)
  rw [act_asMatrix,Matrix.mulVec_single_one] at he
  exact congrFun he.symm i

lemma asMatrix_mem {g : Transform k} :
    asMatrix k g ∈ formMatrices k ↔ Preserves g := by
  change Preserves (act (ofMatrix k (asMatrix k g))) ↔ _
  rw [act_asMatrix]

variable (k) in
noncomputable def rootCurve (d : Direction) (neg : Bool) :
    Matrix (Fin 7) (Fin 7) k[X] := rootMatrix d neg Polynomial.X

lemma rootCurve_eval (d : Direction) (neg : Bool) (t : k) :
    (rootCurve k d neg).map (Polynomial.eval t) =
      (asMatrix k (rootOp d neg t) : Matrix (Fin 7) (Fin 7) k) := by
  have he : Polynomial.evalRingHom t Polynomial.X = t := Polynomial.eval_X
  have hh := map_rootMatrix (Polynomial.evalRingHom t) d neg Polynomial.X
  rw [he] at hh
  refine hh.trans ?_
  ext i j
  exact (asMatrix_apply (rootOp d neg t) i j).symm

theorem rootCurve_in (d : Direction) (neg : Bool) :
    IsCurveIn (formMatrices k) (rootCurve k d neg) where
  at_zero := by rw [rootCurve_eval,rootOp_zero,map_one,Units.val_one]
  mem t := ⟨_,asMatrix_mem.mpr (preserves_rootOp d neg t),(rootCurve_eval d neg t).symm⟩

theorem curve_generation :
    formMatrices k ≤ Subgroup.closure (curvePoints (formMatrices k)) := by
  intro M hM
  let S := Subgroup.closure (curvePoints (formMatrices k))
  have h : ContainsRoots (S.comap (asMatrix k).toMonoidHom) := by
    intro d neg t
    change asMatrix k (rootOp d neg t) ∈ S
    apply Subgroup.subset_closure
    exact
      ⟨_,rootCurve_in d neg,t,(rootCurve_eval d neg t).symm⟩
  have he : asMatrix k (act (ofMatrix k M)) ∈ S := h.mem hM
  rwa [asMatrix_act] at he

theorem formIdeal_eq_identity [IsAlgClosed k] :
    formIdeal k = matrixIdentityIdeal k (Fin 7) (formMatrices k) :=
  matrixGroupIdeal_eq_of_curve_generation curve_generation

theorem formIdeal_isDomain [IsAlgClosed k] : IsDomain (GLHopf k (Fin 7) ⧸ formIdeal k) :=
  isDomain_of_curve_generation curve_generation

end SplitG2
