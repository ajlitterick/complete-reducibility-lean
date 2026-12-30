import AlgGroups.Structure.G2.Integral.LocalLifts

/-! # Base change on points of the integral isometry group -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme AlgebraicGeometry.GroupScheme.«GL»
open WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace SplitG2

variable {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]

variable (R T)

noncomputable def mapTransform : Transform R →* Transform T :=
  (algebraAction R T).toMonoidHom.comp
    ((convPost R _ (Algebra.ofId R T)).comp (algebraAction R R).symm.toMonoidHom)

lemma mapTransform_entry (g : Transform R) (i j : Fin 7) :
    mapTransform R T g (unitAxis T j) i = algebraMap R T (g (unitAxis R j) i) := by
  change algebraAction R T (convPost R _ (Algebra.ofId R T) ((algebraAction R R).symm g))
    (unitAxis T j) i = _
  rw [algebraAction_apply,convPost_ofConv_apply,← algebraAction_apply,
    MulEquiv.apply_symm_apply]
  rfl

theorem mapTransform_preserves {g : Transform R} (hg : Preserves g) :
    Preserves (mapTransform R T g) :=
  hg.change_ring (algebraMap R T) (fun i j => (mapTransform_entry R T g j i).symm)

noncomputable def mapForms : formSubgroup R →* formSubgroup T :=
  ((mapTransform R T).comp (formSubgroup R).subtype).codRestrict (formSubgroup T)
    (fun g => mapTransform_preserves R T g.property)

lemma mapForms_val (g : formSubgroup R) :
    (mapForms R T g).val = mapTransform R T g.val := rfl

theorem mapForms_surjective [IsLocalRing T] (h : Function.Surjective (algebraMap R T)) :
    Function.Surjective (mapForms R T) := by
  intro g
  let z := (algebraAction R T).symm g.val
  have hz : KillsIdeal R _ (relationIdeal R) z := by
    rw [kills_relationIdeal,show algebraAction R T z = g.val from
      (algebraAction R T).apply_symm_apply _]
    exact g.property
  obtain ⟨w,hw,he⟩ := local_point_lift (Algebra.ofId R T) h z hz
  refine ⟨⟨algebraAction R R w,(kills_relationIdeal R w).mp hw⟩,Subtype.ext ?_⟩
  change algebraAction R T (convPost R _ (Algebra.ofId R T)
    ((algebraAction R R).symm (algebraAction R R w))) = g.val
  rw [MulEquiv.symm_apply_apply,he]
  exact (algebraAction R T).apply_symm_apply _

end SplitG2
