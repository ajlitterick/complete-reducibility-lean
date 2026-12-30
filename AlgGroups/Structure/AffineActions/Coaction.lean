import AlgGroups.Foundations.AffineActions.ActAlg
import AlgGroups.Structure.Dynamic.DynamicScheme

/-! # The universal affine right action -/

open AlgebraicGeometry AlgebraicGeometry.GroupScheme WithConv
open CategoryTheory
open scoped TensorProduct MonoidalCategory MonObj

universe u

namespace AffineDynamics

variable {F A D R S : Type u} [CommRing F] [CommRing A] [HopfAlgebra F A]
    [CommRing D] [Algebra F D] [CommRing R] [Algebra F R] [CommRing S] [Algebra F S]
    {α : Action (Spec[F] A) (Spec[F] D)}

open Algebra.TensorProduct

/-- Evaluation on a pair consisting of a scheme point and a group point. -/
noncomputable def joinAlg (x : D →ₐ[F] R) (g : WithConv (A →ₐ[F] R)) : D ⊗[F] A →ₐ[F] R :=
  lift x g.ofConv (fun _ _ => Commute.all _ _)

lemma joinAlg_tmul (x : D →ₐ[F] R) (g : WithConv (A →ₐ[F] R)) (d : D) (a : A) :
    joinAlg x g (d ⊗ₜ[F] a) = x d * g.ofConv a := lift_tmul ..

/-- Evaluation of the inverse action at the universal pair. -/
noncomputable def coactAlg (α : Action (Spec[F] A) (Spec[F] D)) : D →ₐ[F] D ⊗[F] A :=
  actAlg α (toConv includeRight)⁻¹ includeLeft

theorem coactAlg_eval (α : Action (Spec[F] A) (Spec[F] D))
    (x : D →ₐ[F] R) (g : WithConv (A →ₐ[F] R)) :
    (joinAlg x g).comp (coactAlg α) = actAlg α g⁻¹ x := by
  have he (a : WithConv (A →ₐ[F] D ⊗[F] A)) :
      toConv ((joinAlg x g).comp a.ofConv) = convPost F A (joinAlg x g) a :=
    (convPost_apply F A _ a.ofConv).symm
  rw [coactAlg,actAlg_natural,he,map_inv,convPost_apply]
  unfold joinAlg
  rw [lift_comp_includeLeft,lift_comp_includeRight']

lemma coactAlg_one (α : Action (Spec[F] A) (Spec[F] D)) :
    (joinAlg (AlgHom.id F D) (1 : WithConv (A →ₐ[F] D))).comp (coactAlg α) = AlgHom.id F D := by
  rw [coactAlg_eval,inv_one,actAlg_one]

lemma coactAlg_mul (α : Action (Spec[F] A) (Spec[F] D))
    (x : D →ₐ[F] R) (g h : WithConv (A →ₐ[F] R)) :
    (joinAlg ((joinAlg x g).comp (coactAlg α)) h).comp (coactAlg α) =
      (joinAlg x (g*h)).comp (coactAlg α) := by
  rw [coactAlg_eval,coactAlg_eval,coactAlg_eval,mul_inv_rev,actAlg_mul]

end AffineDynamics
