import AlgGroups.Structure.MatrixGroup.ParameterImage

/-! # The scalar and special linear parameters for BMRT Example 5.7 -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix TensorProduct
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.AdjointExample

open AlgebraicGeometry.GroupScheme.MatrixGroups

variable (k : Type u) [Field k] [IsAlgClosed k]

noncomputable def scalars : Parameter k kˣ where
  A := GLHopf k (Fin 1)
  reductive := glHopf_isReductive k 1
  pt := Matrix.GeneralLinearGroup.det.comp (GLHopf.pointsEquiv k k (Fin 1)).toMonoidHom
  surjective := fun t =>
    ⟨GLHopf.glPoint (Matrix.GeneralLinearGroup.scalar (Fin 1) t),by
      simp [GLHopf.pointsEquiv_glPoint]⟩

theorem regular_scalar : (scalars k).Regular fun t => (t : k) := by
  refine ⟨glX k (Fin 1) 0 0,fun x => ?_⟩
  exact Matrix.det_fin_one (GLHopf.pointsEquiv k k (Fin 1) x).val

theorem regular_inv_scalar : (scalars k).Regular fun t => (↑t⁻¹ : k) := by
  obtain ⟨a,ha⟩ := regular_scalar k
  refine ⟨HopfAlgebra.antipode k a,fun x => ?_⟩
  have hi := ha x⁻¹
  rw [map_inv] at hi
  exact hi

noncomputable abbrev SL := slGroup k (Fin 2)
local notation "I₂" => slGroupIdeal k (Fin 2)
local notation "π" => kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I₂)

/-- The standard special linear group as a parameter group. -/
noncomputable def special : Parameter k (SL k) where
  A := GLHopf k (Fin 2) ⧸ I₂
  reductive := isReductive_sl k 2
  pt := ((GLHopf.pointsEquiv k k (Fin 2)).toMonoidHom.comp π).codRestrict (SL k)
    fun x => mem_slGroup_of_kills k (slIdeal_le_slGroupIdeal k _) _ (by
      rw [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,glPoint_pointsEquiv]
      exact killsIdeal_kPointsPullHom_mk I₂ x)
  surjective := by
    intro g
    obtain ⟨x,hx⟩ := exists_kPointsPullHom_mk_eq I₂ (killsIdeal_matrixGroupIdeal_of_mem g.property)
    refine ⟨x,Subtype.ext ?_⟩
    change GLHopf.pointsEquiv k k (Fin 2) (π x) = g.val
    rw [hx,GLHopf.pointsEquiv_glPoint]

theorem regular_entry (i j : Fin 2) : (special k).Regular fun g => g.val.val i j :=
  ⟨Ideal.Quotient.mk I₂ (glX k (Fin 2) i j),fun _ => rfl⟩

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.AdjointExample
