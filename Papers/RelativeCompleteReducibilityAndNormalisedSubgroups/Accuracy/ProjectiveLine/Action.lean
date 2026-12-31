import AlgGroups.Structure.Tori.TorusCent
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.ProjectiveLine.Representation

/-! # The orbit morphism for translation on the projective line -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj Matrix TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy.ProjectiveLine

variable {k : Type u} [Field k]
local notation "V" => Fin 2 → k
local notation "Pt" => WithConv (GaHopf k →ₐ[k] k)
variable {T S : Type u} [CommRing T] [CommRing S] [Algebra k T] [Algebra k S]
local notation:max "GaPts" R:max => WithConv (GaHopf k →ₐ[k] R)
local notation "e" => Pi.basisFun k (Fin 2)

private noncomputable def shear (k T : Type u) [Field k] [CommRing T] [Algebra k T] :
    WithConv (GaHopf k →ₐ[k] T) →* Matrix.GeneralLinearGroup (Fin 2) T :=
  (GLHopf.pointsEquiv k T (Fin 2)).toMonoidHom.comp
    (pointsPullHom (k := k) ((translation k).glBialgHom (Pi.basisFun k (Fin 2))) T)

/-- The projectivisation of the translation representation, over any
test algebra T. -/
noncomputable def action (g : GaPts T) : projSpace T 1 ⟶ projSpace T 1 :=
  projSpaceAct (shear k T g)

theorem action_one :
    action (1 : GaPts T) = 𝟙 (projSpace T 1) := by
  rw [action,map_one,projSpaceAct_one]

theorem action_mul (g h : GaPts T) : action (g * h) = action h ≫ action g := by
  rw [action,map_mul,projSpaceAct_mul]
  rfl

theorem action_over (g : GaPts T) :
    action g ≫ projSpaceToSpec T 1 = projSpaceToSpec T 1 := projSpaceAct_toSpec _

/-- The projective transformations commute with every change of test algebra. -/
theorem action_base_change (g : GaPts T) (φ : T →ₐ[k] S) :
    projSpaceBaseChange 1 φ.toRingHom ≫ action g =
      action (toConv (φ.comp g.ofConv)) ≫ projSpaceBaseChange 1 φ.toRingHom := by
  have hm : Matrix.GeneralLinearGroup.map φ.toRingHom (shear k T g) =
      shear k S (toConv (φ.comp g.ofConv)) := by
    apply Units.ext
    ext i j
    rfl
  rw [action,projSpaceBaseChange_projSpaceAct,hm]
  rfl

variable (k) in
/-- The point [0:1] in the affine chart. -/
noncomputable def origin : Spec ↧k ⟶ projSpace k 1 :=
  projPoint k 1 ![0,1] (by intro h; simpa using congrFun h 1)

private theorem shear_apply (g : Pt) (v : V) :
    (shear k k g).val.mulVec v = (translation k).toAutHom g v := by
  have h : (shear k k g).val =
      LinearMap.toMatrix e e ((translation k).toAutHom g).toLinearMap := by
    ext i j
    change g.ofConv ((translation k).glBialgHom e (glX k (Fin 2) i j)) = _
    rw [Comodule.glBialgHom_glX,eval_matrixCoeff_eq_toMatrix]
  rw [h,LinearMap.toMatrix_eq_toMatrix',LinearMap.toMatrix'_mulVec]
  rfl

/-- Translation by t sends the origin to [t:1]. -/
theorem origin_translate (g : Pt) :
    origin k ≫ action g = projPoint k 1 ![g.ofConv (GaHopf.X k),1]
      (by intro h; simpa using congrFun h 1) := by
  rw [origin,action,projPoint_comp_projSpaceAct]
  congr 1
  rw [shear_apply,moves_origin]

variable (k) in
/-- The orbit map is a scheme morphism. -/
noncomputable def orbitMap : Spec ↧(GaHopf k) ⟶ projSpace k 1 :=
  projSpaceOrbit (translation k) ![0,1] (by intro h; simpa using congrFun h 1)

theorem orbitMap_point (g : Pt) :
    Spec.map (CommRingCat.ofHom g.ofConv.toRingHom) ≫ orbitMap k = origin k ≫ action g := by
  rw [orbitMap,projSpaceOrbit_kPoint,origin_translate]
  congr 1
  exact moves_origin g

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy.ProjectiveLine
