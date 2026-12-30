import AlgGroups.Structure.AffineActions.Coaction

/-! # Evaluating the tensor identities at triples of points -/

open AlgebraicGeometry AlgebraicGeometry.GroupScheme WithConv
open CategoryTheory
open scoped TensorProduct MonoidalCategory MonObj

universe u

namespace AffineDynamics

variable {F A D R S : Type u} [CommRing F] [CommRing A] [HopfAlgebra F A]
    [CommRing D] [Algebra F D] [CommRing R] [Algebra F R] [CommRing S] [Algebra F S]
    {α : Action (Spec[F] A) (Spec[F] D)}

noncomputable def triple (x : D →ₐ[F] R) (g h : WithConv (A →ₐ[F] R)) :
    D ⊗[F] (A ⊗[F] A) →ₐ[F] R :=
  Algebra.TensorProduct.lift x (joinAlg g.ofConv h) (fun _ _ => Commute.all _ _)

lemma triple_tmul (x : D →ₐ[F] R) (g h : WithConv (A →ₐ[F] R)) (d : D) (a : A ⊗[F] A) :
    triple x g h (d ⊗ₜ[F] a) = x d * joinAlg g.ofConv h a := Algebra.TensorProduct.lift_tmul ..

lemma triple_comul (x : D →ₐ[F] R) (g h : WithConv (A →ₐ[F] R)) (z : D ⊗[F] A) :
    triple x g h ((Coalgebra.comul (R := F) (A := A)).lTensor D z) = joinAlg x (g*h) z := by
  induction z using TensorProduct.inductionOn with
  | tmul d a =>
    rw [LinearMap.lTensor_tmul,triple_tmul,joinAlg_tmul]
    exact congrArg (x d * ·) (AlgHom.convMul_apply g h a).symm
  | add u v hu hv => rw [map_add,map_add,hu,hv,map_add]

lemma triple_assoc_tmul (x : D →ₐ[F] R) (g h : WithConv (A →ₐ[F] R))
    (z : D ⊗[F] A) (a : A) :
    triple x g h (TensorProduct.assoc F D A A (z ⊗ₜ[F] a)) =
      joinAlg x g z * h.ofConv a := by
  induction z using TensorProduct.inductionOn with
  | tmul d b =>
    rw [TensorProduct.assoc_tmul,triple_tmul,joinAlg_tmul,joinAlg_tmul,mul_assoc]
  | add u v hu hv => rw [TensorProduct.add_tmul,map_add,map_add,hu,hv,map_add,add_mul]

lemma triple_coact (x : D →ₐ[F] R) (g h : WithConv (A →ₐ[F] R))
    (f : D →ₐ[F] D ⊗[F] A) (z : D ⊗[F] A) :
    triple x g h (TensorProduct.assoc F D A A (f.toLinearMap.rTensor A z)) =
      joinAlg ((joinAlg x g).comp f) h z := by
  induction z using TensorProduct.inductionOn with
  | tmul d a =>
    rw [LinearMap.rTensor_tmul,triple_assoc_tmul,joinAlg_tmul]
    rfl
  | add u v hu hv => rw [map_add,map_add,map_add,hu,hv,map_add]

open Algebra.TensorProduct in
lemma triple_id :
    triple (includeLeft : D →ₐ[F] D ⊗[F] (A ⊗[F] A))
      (toConv (includeRight.comp (includeLeft : A →ₐ[F] A ⊗[F] A)))
      (toConv (includeRight.comp (includeRight : A →ₐ[F] A ⊗[F] A))) = AlgHom.id F _ := by
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul d a =>
    rw [triple_tmul,includeLeft_apply,AlgHom.id_apply]
    induction a using TensorProduct.inductionOn with
    | tmul b c =>
      simp only [joinAlg_tmul,AlgHom.comp_apply,includeRight_apply,includeLeft_apply,
        tmul_mul_tmul,one_mul,mul_one]
    | add u v hu hv => rw [map_add,mul_add,hu,hv,TensorProduct.tmul_add]
  | add u v hu hv => rw [map_add,hu,hv,map_add]

end AffineDynamics
