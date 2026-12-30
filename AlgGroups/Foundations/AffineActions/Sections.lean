import AlgGroups.Foundations.AffineActions.ActAlg

/-! # Points of an affine scheme on arbitrary test schemes -/

open AlgebraicGeometry AlgebraicGeometry.GroupScheme WithConv
open CategoryTheory
open scoped TensorProduct MonoidalCategory MonObj

universe u

namespace AffineDynamics

open Opposite

variable {F D R : Type u} [CommRing F] [CommRing D] [Algebra F D]
    [CommRing R] [Algebra F R] {T : Over (Spec ↧F)}

/-- The algebra of global sections with its F-algebra structure. -/
noncomputable abbrev sections (T : Over (Spec ↧F)) : CommAlgCat F :=
  ((algΓ ↧F).obj T).unop

noncomputable def gamma :
    (T ⟶ Spec[F] D) ≃ (D →ₐ[F] sections T) where
  toFun x := ((algΓAlgSpecAdjunction ↧F).homEquiv T
    (op (CommAlgCat.of F D))).symm x |>.unop.hom
  invFun f := (algΓAlgSpecAdjunction ↧F).homEquiv T (op (CommAlgCat.of F D))
    (CommAlgCat.ofHom f).op
  left_inv x := ((algΓAlgSpecAdjunction ↧F).homEquiv T
    (op (CommAlgCat.of F D))).apply_symm_apply x
  right_inv f := by
    exact congrArg (fun q => q.unop.hom) (((algΓAlgSpecAdjunction ↧F).homEquiv T
      (op (CommAlgCat.of F D))).symm_apply_apply (CommAlgCat.ofHom f).op)

theorem gamma_comp (x : T ⟶ Spec[F] D) (f : R →ₐ[F] D) :
    gamma (x ≫ affine f) = (gamma x).comp f := by
  exact congrArg (fun q => q.unop.hom)
    ((algΓAlgSpecAdjunction ↧F).homEquiv_naturality_right_symm
      (Y := op (CommAlgCat.of F D)) (Y' := op (CommAlgCat.of F R)) x (CommAlgCat.ofHom f).op)

end AffineDynamics
