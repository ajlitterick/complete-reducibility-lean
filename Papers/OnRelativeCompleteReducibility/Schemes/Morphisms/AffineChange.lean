import Papers.OnRelativeCompleteReducibility.Schemes.Morphisms.AffinePoints
import AlgGroups.Structure.Classical.GLInSp

/-! # Change of affine presentation on points, cocharacters and parabolics -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A D : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  [CommRing D] [HopfAlgebra k D]

lemma cocharPush_conj_point (f : A →ₐc[k] D)
    (c : Cocharacter k (Spec[k] D)) (g : Points (Spec[k] D) (baseSpec k)) :
    cocharPush f (Cocharacter.conj k ((baseSpecIsoUnit k).inv ≫ g) c) =
      Cocharacter.conj k ((baseSpecIsoUnit k).inv ≫ affinePoints f g) (cocharPush f c) := by
  apply Cocharacter.ext
  change (c.hom ≫ conjBy ((baseSpecIsoUnit k).inv ≫ g)) ≫ ofBialgHom f =
    (c.hom ≫ ofBialgHom f) ≫ conjBy ((baseSpecIsoUnit k).inv ≫ g ≫ ofBialgHom f)
  rw [Category.assoc,conjBy_comp_hom,Category.assoc,Category.assoc]

namespace AffineChange

variable (e : A ≃ₐc[k] D)

lemma points_inverse (x : Points (Spec[k] A) (baseSpec k)) :
    affinePoints e.toBialgHom (affinePoints e.symm.toBialgHom x) = x := by
  obtain ⟨p,rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective x
  rw [affinePoints_apply,affinePoints_apply]
  apply congrArg Spec.mapMulEquiv
  apply WithConv.ofConv_injective
  ext a
  change p.ofConv (e.symm (e a)) = p.ofConv a
  rw [e.symm_apply_apply]

lemma points_bijective : Function.Bijective (affinePoints e.toBialgHom) :=
  ⟨affinePoints_injective _ e.toAlgEquiv.surjective, fun x => ⟨_,points_inverse e x⟩⟩

lemma cochar_inverse (c : Cocharacter k (Spec[k] A)) :
    cocharPush e.toBialgHom (cocharPush e.symm.toBialgHom c) = c := by
  apply FlagParabolics.eq_of_cocharAlg_eq
  apply AlgHom.ext
  intro a
  rw [cocharAlg_cocharPush,cocharAlg_cocharPush]
  exact congrArg (cocharAlg k c) (e.symm_apply_apply a)

lemma cochar_bijective : Function.Bijective (cocharPush e.toBialgHom) :=
  ⟨Function.LeftInverse.injective (g := cocharPush e.symm.toBialgHom)
    (fun c => cochar_inverse e.symm c),fun c => ⟨_, cochar_inverse e c⟩⟩

theorem map_parabolic (c : Cocharacter k (Spec[k] D)) :
    (dynamicParabolic k D c).map (affinePoints e.toBialgHom) =
      dynamicParabolic k A (cocharPush e.toBialgHom c) := by
  rw [← comap_affinePoints_parabolic e.toBialgHom e.toAlgEquiv.surjective,
    Subgroup.map_comap_eq_self_of_surjective (points_bijective e).2]

theorem map_levi (c : Cocharacter k (Spec[k] D)) :
    (dynamicLevi k D c).map (affinePoints e.toBialgHom) =
      dynamicLevi k A (cocharPush e.toBialgHom c) := by
  rw [← comap_affinePoints_levi e.toBialgHom e.toAlgEquiv.surjective,
    Subgroup.map_comap_eq_self_of_surjective (points_bijective e).2]

end AffineChange

end AlgebraicGeometry.GroupScheme
