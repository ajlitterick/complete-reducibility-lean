import AlgGroups.Foundations.MatrixGroup.GLScalarEquiv
import AlgGroups.LinearAlgebra.ScalarSpaces
import Papers.OnRelativeCompleteReducibility.GL.Levis.QuotientReductive
import Papers.OnRelativeCompleteReducibility.Schemes.Morphisms.AffineChange
import AlgGroups.Structure.Dynamic.ScalarExtension

/-! # Extension of invertible matrices and the action on subspaces -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open FlagParabolics Submodule

variable {F : Type u} (k : Type u) [Field F] [Field k] [Algebra F k]
  {n : Type} [Fintype n] [DecidableEq n]

noncomputable def extendPoint : Pt F n →* Pt k n :=
  (affinePoints (fromScalar F k n)).comp
    ((Spec.mapMulEquiv (R := k) (S := k ⊗[F] GLHopf F n) (T := k)).toMonoidHom.comp
      ((pointExt k).comp (Spec.mapMulEquiv (R := F) (S := GLHopf F n) (T := F)).symm.toMonoidHom))

lemma extendPoint_apply (g : WithConv (GLHopf F n →ₐ[F] F)) :
    extendPoint k (Spec.mapMulEquiv g) =
      Spec.mapMulEquiv (kPointsPullHom (fromScalar F k n) (pointExt k g)) := by
  simp only [extendPoint, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply,affinePoints_apply]

lemma act_extendPoint (g : Pt F n) (v : n → F) :
    act (extendPoint k g) (extendVec k v) = extendVec k (act g v) := by
  obtain ⟨p,rfl⟩ := (Spec.mapMulEquiv (R := F) (S := GLHopf F n) (T := F)).surjective g
  rw [extendPoint_apply,act_spec,act_spec]
  ext i
  simp only [Matrix.mulVec,dotProduct,extendVec_apply,map_sum,map_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (pointExt k p).ofConv (fromScalar F k n (glX k n i j)) * _ = _
  rw [fromScalar_glX, pointExt_apply_tmul,one_mul]
  rfl

theorem move_extendPoint (g : Pt F n) (U : Submodule F (n → F)) :
    move (extendPoint k g) (extendSpace k U) = extendSpace k (move g U) := by
  symm
  apply eq_of_le_of_finrank_eq
  · rw [extendSpace_le]
    intro v hv
    rw [mem_move,← map_inv, act_extendPoint]
    exact extendVec_mem k ((mem_move v).mp hv)
  · rw [finrank_extendSpace, move, orderIsoMapComap_apply, LinearEquiv.finrank_map_eq,
      move, orderIsoMapComap_apply, LinearEquiv.finrank_map_eq,finrank_extendSpace]

lemma extendPoint_injective : Function.Injective (extendPoint (F := F) (n := n) k) := by
  intro g h he
  apply act.injective
  ext1 v
  apply extendVec_injective k
  rw [← act_extendPoint,← act_extendPoint, he]

end AlgebraicGeometry.GroupScheme.«GL»
