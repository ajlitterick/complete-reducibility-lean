import AlgGroups.Foundations.AffineActions.AlgebraAction
import Mathlib.RingTheory.HopfAlgebra.GroupLike

/-! # A group-like element acts on the affine line over any base -/

open AlgebraicGeometry AlgebraicGeometry.GroupScheme WithConv
open CategoryTheory
open scoped TensorProduct MonoidalCategory MonObj

universe u

namespace AffineDynamics

variable {F A D R S : Type u} [CommRing F] [CommRing A] [HopfAlgebra F A]
    [CommRing D] [Algebra F D] [CommRing R] [Algebra F R] [CommRing S] [Algebra F S]

open Polynomial

variable {a : A}

lemma character_one (ha : IsGroupLikeElem F a) :
    (1 : WithConv (A →ₐ[F] R)).ofConv a = 1 := by
  rw [AlgHom.convOne_apply,ha.counit_eq_one,map_one]

lemma character_mul (ha : IsGroupLikeElem F a) (g h : WithConv (A →ₐ[F] R)) :
    (g*h).ofConv a = g.ofConv a * h.ofConv a := by
  rw [AlgHom.convMul_apply,ha.comul_eq_tmul_self,Algebra.TensorProduct.lift_tmul]

lemma character_unit (ha : IsGroupLikeElem F a) (g : WithConv (A →ₐ[F] R)) :
    IsUnit (g.ofConv a) := by
  refine ⟨⟨_,g.ofConv (HopfAlgebra.antipode F a),?_,?_⟩,rfl⟩
  · rw [← map_mul,ha.mul_antipode_cancel,map_one]
  · rw [← map_mul,ha.antipode_mul_cancel,map_one]

noncomputable def characterPoints (ha : IsGroupLikeElem F a) :
    AlgebraAction F A (Polynomial F) where
  run g x := aeval (g.ofConv a * x X)
  one x := by
    apply algHom_ext
    rw [aeval_X,character_one ha,one_mul]
  mul g h x := by
    apply algHom_ext
    rw [aeval_X,character_mul ha,aeval_X,aeval_X,mul_assoc]
  natural f g x := by
    apply algHom_ext
    rw [AlgHom.comp_apply,aeval_X,map_mul,aeval_X,ofConv_toConv,
      AlgHom.comp_apply,AlgHom.comp_apply]

noncomputable def character (ha : IsGroupLikeElem F a) :
    Action (Spec[F] A) (Spec[F] (Polynomial F)) := (characterPoints ha).action

theorem actAlg_character (ha : IsGroupLikeElem F a)
    (g : WithConv (A →ₐ[F] R)) (x : Polynomial F →ₐ[F] R) :
    actAlg (character ha) g x = aeval (g.ofConv a * x X) :=
  (characterPoints ha).action_apply g x

end AffineDynamics
