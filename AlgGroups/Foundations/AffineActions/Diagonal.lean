import AlgGroups.Foundations.AffineActions.Family
import AlgGroups.Foundations.AffineActions.ActionPointwise

/-! # Diagonal actions on arbitrary families of affine schemes -/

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

open CartesianMonoidalCategory

variable {G : Over (Spec ↧F)} [GrpObj G]
    (ρ : ∀ i, Action G (Spec[F] (D i)))

noncomputable def operation : G ⊗ Spec[F] (ring D) ⟶ Spec[F] (ring D) :=
  Family.lift (D := D) fun i => (ρ i).smulPoints (fst _ _) (snd _ _ ≫ proj D i)

lemma operation_proj (g : Points G T) (x : T ⟶ Spec[F] (ring D)) (i : I) :
    (CartesianMonoidalCategory.lift g x ≫ operation (D := D) ρ) ≫ proj D i =
      (ρ i).smulPoints g (x ≫ proj D i) := by
  rw [operation,Category.assoc,lift_proj,Action.comp_smulPoints,lift_fst,← Category.assoc,lift_snd]

noncomputable def action : Action G (Spec[F] (ring D)) :=
  Action.ofPointwise (operation (D := D) ρ) (by
    intro T x
    apply Family.hom_ext (D := D)
    intro i
    rw [operation_proj,Action.smulPoints_one]) (by
    intro T g h x
    apply Family.hom_ext (D := D)
    intro i
    rw [operation_proj,operation_proj,operation_proj,Action.smulPoints_mul])

theorem smul_proj (g : Points G T) (x : T ⟶ Spec[F] (ring D)) (i : I) :
    (action (D := D) ρ).smulPoints g x ≫ proj D i =
      (ρ i).smulPoints g (x ≫ proj D i) :=
  operation_proj ρ g x i

theorem actAlg_comp {A : Type u} [CommRing A] [HopfAlgebra F A]
    (β : ∀ i, Action (Spec[F] A) (Spec[F] (D i))) (g : WithConv (A →ₐ[F] R))
    (x : ring D →ₐ[F] R) (i : I) :
    (actAlg (action (D := D) β) g x).comp (inc D i) =
      actAlg (β i) g (x.comp (inc D i)) := by
  apply affine.injective
  rw [affine_comp,affine_actAlg,affine_actAlg,affine_comp]
  exact smul_proj β _ _ i

end Family

end AffineDynamics
