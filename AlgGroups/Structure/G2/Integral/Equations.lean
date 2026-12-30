import AlgGroups.Structure.G2.Integral.FormTable
import AlgGroups.Structure.G2.Integral.LocalGeneration
import AlgGroups.Foundations.MatrixGroup.GLScalarEquiv
import AlgGroups.Structure.Algebra.LocalIdealTest

/-! # A closed subgroup of GL₇ defined over the integers by 63 equations -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme AlgebraicGeometry.GroupScheme.«GL»
open WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace SplitG2

variable {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]

variable (R T) in
noncomputable def algebraAction :
    WithConv (GLHopf R (Fin 7) →ₐ[R] T) ≃* Transform T :=
  (GLHopf.pointsEquiv R T _).trans
    (Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv T _))

lemma algebraAction_apply (z : WithConv (GLHopf R (Fin 7) →ₐ[R] T)) (i j : Fin 7) :
    algebraAction R T z (unitAxis T j) i = z.ofConv (glX R _ i j) := by
  change ((GLHopf.pointsEquiv R T _ z).val.mulVec (Pi.single j 1)) i = _
  rw [Matrix.mulVec_single_one]
  rfl

variable (R)

noncomputable def relation (a : Equation) : GLHopf R (Fin 7) :=
  defect (fun j i => glX R (Fin 7) i j) a

noncomputable def relationIdeal : Ideal (GLHopf R (Fin 7)) :=
  Ideal.span (Set.range (relation R))

lemma eval_relation (z : WithConv (GLHopf R (Fin 7) →ₐ[R] T)) (a : Equation) :
    z.ofConv (relation R a) = defect (fun i => algebraAction R T z (unitAxis T i)) a := by
  rw [relation,← AlgHom.coe_toRingHom, map_defect]
  simp only [← algebraAction_apply,AlgHom.coe_toRingHom]

theorem kills_relationIdeal (z : WithConv (GLHopf R (Fin 7) →ₐ[R] T)) :
    KillsIdeal R _ (relationIdeal R) z ↔ Preserves (algebraAction R T z) := by
  rw [relationIdeal,killsIdeal_span_iff,Set.forall_mem_range,← defect_iff]
  simp only [eval_relation]

def formSubgroup (T : Type u) [CommRing T] : Subgroup (Transform T) where
  carrier := {g | Preserves g}
  one_mem' := preserves_refl
  mul_mem' := fun hx hy => Preserves.mul hx hy
  inv_mem' := fun hx => Preserves.inv hx

instance relationIdeal_hopf : (relationIdeal R).IsHopfIdeal R := by
  apply isHopfIdeal_of_forall_subgroup R
  intro T _ _
  exact ⟨(formSubgroup T).comap (algebraAction R T).toMonoidHom,fun z =>
    (kills_relationIdeal R z).symm⟩

variable (T)

/-- No choice of base field is needed. -/
noncomputable def integralGroup :=
  ClosedSubgroupScheme.ofHopfIdeal R _ (relationIdeal R)

lemma fromScalar_relation (a : Equation) :
    fromScalar R T (Fin 7) (relation T a) = 1 ⊗ₜ[R] relation R a := by
  let j : GLHopf R (Fin 7) →ₐ[R] T ⊗[R] GLHopf R (Fin 7) := Algebra.TensorProduct.includeRight
  change (fromScalar R T (Fin 7)).toAlgHom.toRingHom (relation T a) =
    j.toRingHom (relation R a)
  rw [relation,relation,map_defect,map_defect]
  congr 1
  funext i l
  exact fromScalar_glX R T _ l i

theorem relationIdeal_baseChange :
    (relationIdeal T).map (fromScalar R T (Fin 7)).toAlgHom.toRingHom =
      (relationIdeal R).map
        (Algebra.TensorProduct.includeRight :
          GLHopf R (Fin 7) →ₐ[R] T ⊗[R] GLHopf R (Fin 7)).toRingHom := by
  rw [relationIdeal,relationIdeal,Ideal.map_span,Ideal.map_span,
    ← Set.range_comp,← Set.range_comp]
  exact congrArg (fun h => Ideal.span (Set.range h)) (funext (fromScalar_relation R T))

end SplitG2
