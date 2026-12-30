import AlgGroups.Foundations.Action

/-! # Regular actions on affine points over a base ring -/

open AlgebraicGeometry AlgebraicGeometry.GroupScheme WithConv
open CategoryTheory
open scoped TensorProduct MonoidalCategory MonObj

universe u

namespace AffineDynamics

variable {F A D R S : Type u} [CommRing F] [CommRing A] [HopfAlgebra F A]
    [CommRing D] [Algebra F D] [CommRing R] [Algebra F R] [CommRing S] [Algebra F S]
    {α : Action (Spec[F] A) (Spec[F] D)}

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The affine points equivalence underlying the group-valued
Spec.mapMulEquiv, with no bialgebra structure on the target scheme. -/
noncomputable def affine : (D →ₐ[F] R) ≃ (Spec[F] R ⟶ Spec[F] D) where
  toFun f := (Spec.map (CommRingCat.ofHom f.toRingHom)).asOver _
  invFun f := { (Spec.preimage f.left).hom with
    commutes' := by
      suffices CommRingCat.ofHom (algebraMap F D) ≫ Spec.preimage f.left =
          CommRingCat.ofHom (algebraMap F R) from fun r => congr($this r)
      apply Spec.map_injective
      simpa [-comp_over] using! f.w }
  left_inv f := by
    apply AlgHom.toRingHom_injective
    simp
  right_inv f := by ext1; simp

lemma affine_comp (g : R →ₐ[F] S) (x : D →ₐ[F] R) :
    affine (g.comp x) = affine g ≫ affine x := by
  ext1
  change Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp]
  rfl

lemma affine_conv (g : WithConv (A →ₐ[F] R)) : affine g.ofConv = Spec.mapMulEquiv g :=
  rfl

noncomputable def actAlg (α : Action (Spec[F] A) (Spec[F] D))
    (g : WithConv (A →ₐ[F] R)) (x : D →ₐ[F] R) : D →ₐ[F] R :=
  affine.symm (α.smulPoints (Spec.mapMulEquiv g) (affine x))

lemma affine_actAlg (α : Action (Spec[F] A) (Spec[F] D))
    (g : WithConv (A →ₐ[F] R)) (x : D →ₐ[F] R) :
    affine (actAlg α g x) = α.smulPoints (Spec.mapMulEquiv g) (affine x) :=
  affine.apply_symm_apply _

lemma actAlg_one (α : Action (Spec[F] A) (Spec[F] D)) (x : D →ₐ[F] R) :
    actAlg α 1 x = x := by
  apply affine.injective
  rw [affine_actAlg,map_one,Action.smulPoints_one]

lemma actAlg_mul (α : Action (Spec[F] A) (Spec[F] D)) (g h : WithConv (A →ₐ[F] R))
    (x : D →ₐ[F] R) : actAlg α (g*h) x = actAlg α g (actAlg α h x) := by
  apply affine.injective
  rw [affine_actAlg,affine_actAlg,affine_actAlg,map_mul,Action.smulPoints_mul]

lemma actAlg_natural (α : Action (Spec[F] A) (Spec[F] D)) (g : WithConv (A →ₐ[F] R))
    (x : D →ₐ[F] R) (f : R →ₐ[F] S) :
    f.comp (actAlg α g x) = actAlg α (toConv (f.comp g.ofConv)) (f.comp x) := by
  apply affine.injective
  rw [affine_comp,affine_actAlg,Action.comp_smulPoints,affine_actAlg,affine_comp,
    ← affine_conv g,← affine_comp]
  rfl

end AffineDynamics
