import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.TensorProduct.Maps

/-! # Equations in scalar extensions by coefficient extraction -/

open scoped TensorProduct

universe u

namespace WeightedDescent

variable {F k A : Type u} [Field F] [CommRing k] [Algebra F k] [CommRing A] [Algebra F A]

/-- Apply a linear functional to the first tensor factor. -/
noncomputable def coeff (f : k →ₗ[F] F) : k ⊗[F] A →ₗ[F] A :=
  (TensorProduct.lid F A).toLinearMap.comp (f.rTensor A)

lemma coeff_tmul (f : k →ₗ[F] F) (a : k) (b : A) :
    coeff f (a ⊗ₜ[F] b) = f a • b := by
  rw [coeff,LinearMap.comp_apply,LinearMap.rTensor_tmul,LinearEquiv.coe_toLinearMap,TensorProduct.lid_tmul]

theorem eq_zero_of_coeff {x : k ⊗[F] A} (h : ∀ f : k →ₗ[F] F, coeff f x = 0) : x = 0 := by
  let b := Module.Free.chooseBasis F k
  let c := Module.Free.chooseBasis F A
  apply (b.tensorProduct c).ext_elem
  rintro ⟨i,j⟩
  have he (y : k ⊗[F] A) :
      (b.tensorProduct c).coord (i,j) y = c.coord j (coeff (b.coord i) y) := by
    induction y using TensorProduct.inductionOn with
    | tmul a d =>
      rw [coeff_tmul,map_smul,smul_eq_mul,Module.Basis.coord_apply,
        Module.Basis.tensorProduct_repr_tmul_apply]
      exact mul_comm _ _
    | add a d ha hd => rw [map_add,ha,hd,map_add,map_add]
  rw [← Module.Basis.coord_apply,he,h,map_zero,map_zero,zero_apply]

variable {B : Type u} [CommRing B] [Algebra F B]

lemma coeff_map (f : k →ₗ[F] F) (g : A →ₐ[F] B) (x : k ⊗[F] A) :
    coeff f (Algebra.TensorProduct.map (AlgHom.id k k) g x) = g (coeff f x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul,AlgHom.id_apply,coeff_tmul,coeff_tmul,map_smul]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]

theorem tensor_map_zero_iff (g : A →ₐ[F] B) (x : k ⊗[F] A) :
    Algebra.TensorProduct.map (AlgHom.id k k) g x = 0 ↔
      ∀ f : k →ₗ[F] F, g (coeff f x) = 0 :=
  ⟨fun h f => by rw [← coeff_map,h,map_zero],fun h => eq_zero_of_coeff fun f => by
    rw [coeff_map,h]⟩

end WeightedDescent
