import AlgGroups.Foundations.AffineActions.Sections

/-! # The group law under the Γ–Spec adjunction -/

open AlgebraicGeometry AlgebraicGeometry.GroupScheme WithConv
open CategoryTheory
open scoped TensorProduct MonoidalCategory MonObj

universe u

namespace AffineDynamics

open Opposite

variable {F D R : Type u} [CommRing F] [CommRing D] [Algebra F D]
    [CommRing R] [Algebra F R] {T : Over (Spec ↧F)}

noncomputable abbrev sectionsMap {U : Over (Spec ↧F)} (f : U ⟶ T) :
    sections T →ₐ[F] sections U := ((algΓ ↧F).map f).unop.hom

lemma gamma_pull {U : Over (Spec ↧F)} (f : U ⟶ T) (x : T ⟶ Spec[F] D) :
    gamma (f ≫ x) = (sectionsMap f).comp (gamma x) :=
  congrArg (fun q => q.unop.hom)
    ((algΓAlgSpecAdjunction ↧F).homEquiv_naturality_left_symm
      (Y := op (CommAlgCat.of F D)) f x)

noncomputable def unitMap (T : Over (Spec ↧F)) : T ⟶ Spec[F] (sections T) :=
  gamma.symm (AlgHom.id F (sections T))

lemma gamma_symm_eq (x : D →ₐ[F] sections T) :
    gamma.symm x = unitMap T ≫ affine x := by
  apply gamma.injective
  rw [gamma_comp,unitMap,Equiv.apply_symm_apply,Equiv.apply_symm_apply,AlgHom.id_comp]

lemma affine_id (F R : Type u) [CommRing F] [CommRing R] [Algebra F R] :
    affine (AlgHom.id F R) = 𝟙 (Spec[F] R) := by
  ext1
  exact Spec.map_id _

lemma gamma_affine (x : D →ₐ[F] R) :
    gamma (affine x) = (gamma (𝟙 (Spec[F] R))).comp x := by
  rw [← gamma_comp,Category.id_comp]

variable {A : Type u} [CommRing A] [HopfAlgebra F A]

lemma gamma_group_symm (x : WithConv (A →ₐ[F] sections T)) :
    gamma.symm x.ofConv = unitMap T ≫ Spec.mapMulEquiv x :=
  gamma_symm_eq _

/-- The multiplication on all T-points is precisely convolution
over the algebra of sections, also for non-affine T. -/
lemma gamma_mul (x y : Points (Spec[F] A) T) :
    toConv (gamma (x*y)) = toConv (gamma x) * toConv (gamma y) := by
  apply ofConv_injective
  apply gamma.symm.injective
  rw [ofConv_toConv,Equiv.symm_apply_apply,gamma_group_symm,map_mul,MonObj.comp_mul,
    ← gamma_group_symm,← gamma_group_symm]
  simp only [Equiv.symm_apply_apply]

lemma gamma_one :
    toConv (gamma (1 : Points (Spec[F] A) T)) = 1 := by
  apply ofConv_injective
  apply gamma.symm.injective
  rw [ofConv_toConv,Equiv.symm_apply_apply,gamma_group_symm,map_one,MonObj.comp_one]

end AffineDynamics
