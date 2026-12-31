import AlgGroups.Structure.Dynamic.Pushforward
import AlgGroups.Structure.Dynamic.Units.Centraliser
import AlgGroups.Structure.Isogeny.Cocharacters
import AlgGroups.Structure.Morphisms.AffinePoints

/-! # Transport of points and cocharacters across a change of coordinates -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A B : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  [CommRing B] [HopfAlgebra k B] (e : B ≃ₐc[k] A)

noncomputable def transferActor (K : ClosedSubgroupScheme (Spec[k] A)) :
    ClosedSubgroupScheme (Spec[k] B) where
  carrier := K.carrier
  incl := K.incl ≫ ofBialgHom e.toBialgHom
  isClosedImmersion := by
    have := isClosedImmersion_ofBialgHom_of_surjective e.toBialgHom e.surjective
    change IsClosedImmersion (K.incl.left ≫ (ofBialgHom e.toBialgHom).left)
    infer_instance

noncomputable abbrev transferPoints : Points (Spec[k] A) (baseSpec k) →* Points (Spec[k] B) (baseSpec k) := affinePoints e.toBialgHom

noncomputable abbrev transferCochar : Cocharacter k (Spec[k] A) → Cocharacter k (Spec[k] B) :=
  cocharPush e.toBialgHom

theorem transferPoints_cancel (x : Points (Spec[k] A) (baseSpec k)) :
    transferPoints e.symm (transferPoints e x) = x := by
  obtain ⟨u, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective x
  rw [transferPoints, transferPoints, affinePoints_apply, affinePoints_apply]
  apply congrArg Spec.mapMulEquiv
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro a
  change u.ofConv (e (e.symm a)) = u.ofConv a
  rw [e.apply_symm_apply]

theorem transferPoints_bijective : Function.Bijective (transferPoints e) :=
  ⟨affinePoints_injective e.toBialgHom e.surjective, fun x => ⟨_, transferPoints_cancel e.symm x⟩⟩

theorem transferActor_points (K : ClosedSubgroupScheme (Spec[k] A)) :
    (transferActor e K).pointsSubgroup (baseSpec k) =
      (K.pointsSubgroup (baseSpec k)).map (transferPoints e) := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨K.pointsHom _ a, ⟨a, rfl⟩, Category.assoc a K.incl (ofBialgHom e.toBialgHom)⟩
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, (Category.assoc a K.incl (ofBialgHom e.toBialgHom)).symm⟩

theorem transferPoints_mem_par (c : Cocharacter k (Spec[k] A)) (x : Points (Spec[k] A) (baseSpec k)) :
    transferPoints e x ∈ dynamicParabolic k B (transferCochar e c) ↔
      x ∈ dynamicParabolic k A c := by
  obtain ⟨u, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective x
  rw [transferPoints, affinePoints_apply, mem_dynamicParabolic_mapMulEquiv_iff,
    mem_dynamicParabolic_mapMulEquiv_iff]
  exact kPointsPullHom_mem_parSubgroup_cocharPush_iff _ e.surjective _ _

theorem transferPoints_mem_levi (c : Cocharacter k (Spec[k] A)) (x : Points (Spec[k] A) (baseSpec k)) :
    transferPoints e x ∈ dynamicLevi k B (transferCochar e c) ↔
      x ∈ dynamicLevi k A c := by
  obtain ⟨u, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective x
  rw [transferPoints, affinePoints_apply, mem_dynamicLevi_mapMulEquiv_iff,
    mem_dynamicLevi_mapMulEquiv_iff]
  exact kPointsPullHom_mem_leviSubgroup_cocharPush_iff _ e.surjective _ _

variable [IsAlgClosed k]

theorem transferCochar_cancel (c : Cocharacter k (Spec[k] A)) :
    transferCochar e.symm (transferCochar e c) = c := by
  apply cochar_ext_eval
  intro t
  apply Spec.mapMulEquiv.injective
  rw [transferCochar, transferCochar, ← affinePoints_cocharEval, ← affinePoints_cocharEval]
  exact transferPoints_cancel e _

theorem transferCochar_mem (K : ClosedSubgroupScheme (Spec[k] A))
    (c : Cocharacter k (Spec[k] A)) :
    (transferCochar e c).hom ∈ (transferActor e K).pointsSubgroup (Gm k) ↔
      c.hom ∈ K.pointsSubgroup (Gm k) := by
  have := infinite_units_of_infinite_field (k := k)
  rw [← ClosedSubgroupScheme.exists_cocharacter_iff_hom_mem,
    ← ClosedSubgroupScheme.exists_cocharacter_iff_hom_mem,
    ClosedSubgroupScheme.exists_cocharacter_iff_unitSections,
    ClosedSubgroupScheme.exists_cocharacter_iff_unitSections]
  simp only [mapPoints_unitSection_cocharacter, transferActor_points,
    transferCochar, ← affinePoints_cocharEval]
  exact forall_congr' fun _ => mem_map_iff_mem (transferPoints_bijective e).1

end AlgebraicGeometry.GroupScheme
