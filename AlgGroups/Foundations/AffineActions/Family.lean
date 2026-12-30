import AlgGroups.Foundations.AffineActions.Sections

/-! # Arbitrary small products of affine schemes over an affine base -/

open AlgebraicGeometry AlgebraicGeometry.GroupScheme WithConv
open CategoryTheory
open scoped TensorProduct MonoidalCategory MonObj

universe u

namespace AffineDynamics

namespace Family

open CategoryTheory.Limits

variable {F : Type u} [CommRing F] {I : Type u}
    {D : I → CommAlgCat.{u} F} {T : Over (Spec ↧F)}
    {R : Type u} [CommRing R] [Algebra F R]

noncomputable abbrev ring (D : I → CommAlgCat.{u} F) : CommAlgCat F := ∐ D

noncomputable def inc (D : I → CommAlgCat.{u} F) (i : I) :
    D i →ₐ[F] ring D := (Sigma.ι D i).hom

noncomputable def pack (x : ∀ i, D i →ₐ[F] R) : ring D →ₐ[F] R :=
  (Sigma.desc (f := D) (P := CommAlgCat.of F R) (fun i => CommAlgCat.ofHom (x i))).hom

@[simp] theorem pack_comp (x : ∀ i, D i →ₐ[F] R) (i : I) :
    (pack (D := D) x).comp (inc D i) = x i :=
  congrArg CommAlgCat.Hom.hom
    (Sigma.ι_comp_desc (f := D) (P := CommAlgCat.of F R) (fun j => CommAlgCat.ofHom (x j)) i)

theorem ext {x y : ring D →ₐ[F] R} (h : ∀ i, x.comp (inc D i) = y.comp (inc D i)) : x = y :=
  congrArg CommAlgCat.Hom.hom (Sigma.hom_ext (f := D) (X := CommAlgCat.of F R)
    (CommAlgCat.ofHom x) (CommAlgCat.ofHom y) (fun i => CommAlgCat.hom_ext (h i)))

noncomputable def proj (D : I → CommAlgCat.{u} F) (i : I) :
    Spec[F] (ring D) ⟶ Spec[F] (D i) := affine (inc D i)

noncomputable def lift (x : ∀ i, T ⟶ Spec[F] (D i)) : T ⟶ Spec[F] (ring D) :=
  gamma.symm (pack (D := D) fun i => gamma (x i))

@[simp] lemma lift_proj (x : ∀ i, T ⟶ Spec[F] (D i)) (i : I) :
    lift (D := D) x ≫ proj D i = x i := by
  apply gamma.injective
  rw [proj,gamma_comp,lift,Equiv.apply_symm_apply,pack_comp]

lemma hom_ext {x y : T ⟶ Spec[F] (ring D)}
    (h : ∀ i, x ≫ proj D i = y ≫ proj D i) : x = y := by
  apply gamma.injective
  apply ext (D := D)
  intro i
  rw [← gamma_comp,← gamma_comp]
  exact congrArg gamma (h i)

end Family

end AffineDynamics
