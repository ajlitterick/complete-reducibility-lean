import Papers.OnRelativeCompleteReducibility.G2.GroundField.RootPoints
import Papers.OnRelativeCompleteReducibility.GL.GroundField.RationalModel
import Papers.OnRelativeCompleteReducibility.Rationality.Levis.Immersion

/-! # The curve ideal of the split form group commutes with scalar extension -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme AlgebraicGeometry.GroupScheme.«GL»
open WithConv Polynomial
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace SplitG2

variable {F k : Type u} [Field F] [Field k] [Algebra F k]

variable (F) in
/-- A single Hopf ideal over F, even if F is finite. -/
noncomputable abbrev groundIdeal := Parametrized.curveIdeal (rootCurves F)

variable (F) in
noncomputable abbrev groundGroup :=
  ClosedSubgroupScheme.ofHopfIdeal F _ (groundIdeal F)

lemma groundAction_spec (z : WithConv (k ⊗[F] GLHopf F (Fin 7) →ₐ[k] k)) :
    groundAction F k (extPts F k _ k z) =
      act (Model.points F k 7 (Spec.mapMulEquiv z)) := by
  apply (unitMatrix k).injective
  change (unitMatrix k) ((unitMatrix k).symm _) = _
  rw [MulEquiv.apply_symm_apply]
  change _ = unitMatrix k (act (affinePoints _ (Spec.mapMulEquiv z)))
  rw [affinePoints_apply,unitMatrix_eq]
  apply Units.ext
  ext i j
  rw [asMatrix_apply,act_spec,Matrix.mulVec_single_one,Matrix.col_apply]
  change z.ofConv (1 ⊗ₜ[F] glX F _ i j) = z.ofConv (fromScalar F k (Fin 7) (glX k _ i j))
  rw [fromScalar_glX]

lemma geometric_rootCurves :
    algPoints ((Model.acting F (splitGroup k)).pointsSubgroup (baseSpec k)) =
      Parametrized.geometric (rootCurves F) k := by
  rw [Model.acting,ClosedSubgroupScheme.preimage_pointsSubgroup]
  ext z
  change Model.points F k 7 (Spec.mapMulEquiv z) ∈ (splitGroup k).pointsSubgroup (baseSpec k) ↔
    extPts F k _ k z ∈ Parametrized.generated (rootCurves F) k
  rw [splitGroup_points k,root_generated,groundAction_spec]

lemma algPoints_eq_matrices :
    algPoints ((splitGroup k).pointsSubgroup (baseSpec k)) = matrixPoints k _ (formMatrices k) := by
  ext z
  obtain ⟨g,rfl⟩ := (GLHopf.pointsEquiv k k (Fin 7)).symm.surjective z
  rw [matrixPoints,Subgroup.mem_map]
  change _ ↔ ∃ h ∈ formMatrices k, GLHopf.glPoint h = GLHopf.glPoint g
  simp only [GLHopf.glPoint_injective.eq_iff,exists_eq_right]
  exact splitGroup_points k (ofMatrix k g)

theorem ideal_geometric :
    vanishingIdeal k _ (algPoints ((Model.acting F (splitGroup k)).pointsSubgroup (baseSpec k))) =
      (formIdeal k).map (fromScalar F k (Fin 7)).toAlgHom.toRingHom := by
  have hs : (splitGroup k).pointsSubgroup (baseSpec k) ≤
      (affinePoints (fromScalar F k (Fin 7))).range :=
    fun x _ => (Model.bijective F k 7).2 x
  have hh := vanishingIdeal_comap_affinePoints (fromScalar F k (Fin 7))
    (scalarEquiv F k (Fin 7)).toAlgEquiv.surjective hs
  rw [algPoints_eq_matrices] at hh
  rw [Model.acting,ClosedSubgroupScheme.preimage_pointsSubgroup]
  exact hh

theorem extend_groundIdeal [Infinite k] :
    extendIdeal F k (groundIdeal F) =
      (formIdeal k).map (fromScalar F k (Fin 7)).toAlgHom.toRingHom :=
  (Parametrized.equations_generated (rootCurves F) geometric_rootCurves).symm.trans ideal_geometric

theorem acting_defined [Infinite k] :
    IsDefinedOver F ((Model.acting F (splitGroup k)).pointsSubgroup (baseSpec k)) := by
  refine Parametrized.defined_of_generated (rootCurves F) ?_ geometric_rootCurves
  rw [Model.acting,ClosedSubgroupScheme.preimage_pointsSubgroup]
  apply isZariskiClosedPoints_comap_affinePoints (fromScalar F k (Fin 7))
  intro z hz
  apply (mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal (formIdeal k) z).mpr
  intro a ha
  apply hz a
  rw [algPoints_eq_matrices]
  exact ha

end SplitG2
