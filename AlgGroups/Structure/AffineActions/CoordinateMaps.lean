import AlgGroups.Structure.AffineActions.Triple

/-! # The coordinate comodule of an action on an affine scheme -/

open AlgebraicGeometry AlgebraicGeometry.GroupScheme WithConv
open CategoryTheory
open scoped TensorProduct MonoidalCategory MonObj

universe u

namespace AffineDynamics

variable {F A D R S : Type u} [CommRing F] [CommRing A] [HopfAlgebra F A]
    [CommRing D] [Algebra F D] [CommRing R] [Algebra F R] [CommRing S] [Algebra F S]
    {α : Action (Spec[F] A) (Spec[F] D)}

lemma rid_counit (z : D ⊗[F] A) :
    TensorProduct.rid F D ((Coalgebra.counit (R := F) (A := A)).lTensor D z) =
      joinAlg (AlgHom.id F D) (1 : WithConv (A →ₐ[F] D)) z := by
  induction z using TensorProduct.inductionOn with
  | tmul d a =>
    rw [LinearMap.lTensor_tmul,TensorProduct.rid_tmul,joinAlg_tmul,AlgHom.id_apply,
      Algebra.smul_def,mul_comm]
    rfl
  | add u v hu hv => rw [map_add,map_add,hu,hv,map_add]

lemma coactAlg_assoc (α : Action (Spec[F] A) (Spec[F] D)) (d : D) :
    TensorProduct.assoc F D A A ((coactAlg α).toLinearMap.rTensor A (coactAlg α d)) =
      (Coalgebra.comul (R := F) (A := A)).lTensor D (coactAlg α d) := by
  have he (x : D →ₐ[F] D ⊗[F] (A ⊗[F] A)) (g h : WithConv (A →ₐ[F] D ⊗[F] (A ⊗[F] A))) :
      triple x g h (TensorProduct.assoc F D A A
        ((coactAlg α).toLinearMap.rTensor A (coactAlg α d))) =
      triple x g h ((Coalgebra.comul (R := F) (A := A)).lTensor D (coactAlg α d)) := by
    rw [triple_coact,triple_comul]
    exact AlgHom.congr_fun (coactAlg_mul α x g h) d
  apply (show Function.Injective (AlgHom.id F (D ⊗[F] (A ⊗[F] A))) from Function.injective_id)
  rw [← triple_id]
  exact he _ _ _

/-- The right comodule on regular functions associated to a left
action. Its coaction is pullback by the inverse action. -/
noncomputable def coordinates (α : Action (Spec[F] A) (Spec[F] D)) : Comodule F A D where
  coact := (coactAlg α).toLinearMap
  coassoc := LinearMap.ext (coactAlg_assoc α)
  counit := by
    apply LinearMap.ext
    intro d
    exact (rid_counit (coactAlg α d)).trans (AlgHom.congr_fun (coactAlg_one α) d)

end AffineDynamics
