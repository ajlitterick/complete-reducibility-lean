import AlgGroups.Structure.Rationality.CoefficientDescent
import AlgGroups.Structure.Rationality.Product

/-! # Field of definition of the derived subgroup

Every point is a word in commutators of a ground parametrisation.
Testing each word separately avoids any bound on the word length.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct commutatorElement
universe u
namespace AlgebraicGeometry.GroupScheme

variable {F k A : Type u} [Field F] [Field k] [Algebra F k]
  [CommRing A] [HopfAlgebra F A]
local notation:max "Gr" => (k ⊗[F] A)

private def Through (P : Subgroup (Points (Spec[k] Gr) (baseSpec k))) (x : (Points (Spec[k] Gr) (baseSpec k))) : Prop :=
  ∃ (D : Type u) (_ : CommRing D) (_ : Algebra F D) (_ : Algebra.FiniteType F D)
    (_ : _root_.IsReduced (k ⊗[F] D)) (u : WithConv (A →ₐ[F] D)) (g : D →ₐ[F] k),
    fromGround F k A (convPost F A g u) = x ∧
      ∀ h : D →ₐ[F] k, fromGround F k A (convPost F A h u) ∈ P

variable {P : Subgroup (Points (Spec[k] (k ⊗[F] A)) (baseSpec k))}

private theorem Through.joint [IsAlgClosed k] {x y : (Points (Spec[k] Gr) (baseSpec k))} (hx : Through P x) (hy : Through P y) :
    ∃ (D : Type u) (_ : CommRing D) (_ : Algebra F D) (_ : Algebra.FiniteType F D)
      (_ : _root_.IsReduced (k ⊗[F] D)) (u v : WithConv (A →ₐ[F] D)) (g : D →ₐ[F] k),
      fromGround F k A (convPost F A g u) = x ∧ fromGround F k A (convPost F A g v) = y ∧
      ∀ h : D →ₐ[F] k, fromGround F k A (convPost F A h u) ∈ P ∧
        fromGround F k A (convPost F A h v) ∈ P := by
  obtain ⟨D,_,_,_,_,u,f,rfl,hu⟩ := hx
  obtain ⟨E,_,_,_,_,v,g,rfl,hv⟩ := hy
  let m := Algebra.TensorProduct.productMap f g
  have hf : m.comp Algebra.TensorProduct.includeLeft = f := by
    apply AlgHom.ext
    intro a
    change Algebra.TensorProduct.productMap f g (a ⊗ₜ[F] (1 : E)) = f a
    rw [Algebra.TensorProduct.productMap_apply_tmul,map_one,mul_one]
  have hg : m.comp Algebra.TensorProduct.includeRight = g := by
    apply AlgHom.ext
    intro a
    change Algebra.TensorProduct.productMap f g ((1 : D) ⊗ₜ[F] a) = g a
    rw [Algebra.TensorProduct.productMap_apply_tmul,map_one,one_mul]
  refine ⟨D ⊗[F] E,inferInstance,inferInstance,algebraFiniteType_tensorProduct,
    isReduced_tensor_extended,convPost F A Algebra.TensorProduct.includeLeft u,
    convPost F A Algebra.TensorProduct.includeRight v,m,?_,?_,fun h => ?_⟩
  · rw [convPost_comp,hf]
  · rw [convPost_comp,hg]
  · rw [convPost_comp,convPost_comp]
    exact ⟨hu _,hv _⟩

private def throughSubgroup [IsAlgClosed k] (P : Subgroup (Points (Spec[k] Gr) (baseSpec k))) : Subgroup (Points (Spec[k] Gr) (baseSpec k)) where
  carrier := {x | Through P x}
  one_mem' := by
    have : _root_.IsReduced (k ⊗[F] F) := isReduced_of_injective
      (Algebra.TensorProduct.rid F k k) (Algebra.TensorProduct.rid F k k).injective
    exact ⟨F,inferInstance,inferInstance,inferInstance,this,1,Algebra.ofId F k,by simp,
      fun h => by simp⟩
  inv_mem' := by
    rintro x ⟨D,_,_,_,_,u,g,rfl,h⟩
    exact ⟨D,inferInstance,inferInstance,inferInstance,inferInstance,u⁻¹,g,by simp,
      fun f => by simpa using P.inv_mem (h f)⟩
  mul_mem' := by
    intro x y hx hy
    obtain ⟨D,_,_,_,_,u,v,g,rfl,rfl,h⟩ := Through.joint hx hy
    exact ⟨D,inferInstance,inferInstance,inferInstance,inferInstance,u*v,g,by simp,
      fun f => by simpa using P.mul_mem (h f).1 (h f).2⟩

private theorem through_commutator [IsAlgClosed k] [Algebra.FiniteType F A]
    (hp : IsDefinedOver F P) : ⁅P,P⁆ ≤ throughSubgroup ⁅P,P⁆ := by
  obtain ⟨I,hI,h⟩ := hp.parametrization
  have lift (x : (Points (Spec[k] Gr) (baseSpec k))) (hx : x ∈ P) : Through P x := by
    obtain ⟨g,hg⟩ := (h _).mp hx
    exact ⟨A ⧸ I,inferInstance,inferInstance,inferInstance,hI,_,g,hg,
      fun f => (h _).mpr ⟨f,rfl⟩⟩
  refine commutator_le.mpr fun x hx y hy => ?_
  obtain ⟨D,_,_,_,_,u,v,g,rfl,rfl,h⟩ := Through.joint (lift _ hx) (lift _ hy)
  refine ⟨D,inferInstance,inferInstance,inferInstance,inferInstance,⁅u,v⁆,g,
    by rw [map_commutatorElement,map_commutatorElement],fun f => ?_⟩
  rw [map_commutatorElement,map_commutatorElement]
  exact commutator_mem_commutator (h f).1 (h f).2

private theorem through_ideal [IsAlgClosed k] (h : P ≤ throughSubgroup P) :
    ∃ J : Ideal A, vanishingIdeal k Gr (algPoints (A := Gr) P) =
      J.map (Algebra.TensorProduct.includeRight : A →ₐ[F] Gr) := by
  apply descend_by_rows
  intro a ha ℓ x hx
  obtain ⟨D,_,_,_,_,u,g,hg,hu⟩ := h (show Spec.mapMulEquiv x ∈ P from hx)
  have he : extendAlgHom k u.ofConv a = 0 := by
    apply IsNilpotent.eq_zero
    apply isNilpotent_of_forall_algHom_eq_zero (k := k)
    intro f
    exact ha (toConv (f.comp (extendAlgHom k u.ofConv)))
      (show Spec.mapMulEquiv _ ∈ P from (fromGround_post u f) ▸ hu _)
  rw [← fromGround_extPts] at hg
  have hg' := (fromGround F k A).injective hg
  rw [← extPts_apply,hg'.symm,convPost_ofConv_apply,row_natural,he,map_zero,map_zero]

theorem defined_commutator_ideal [IsAlgClosed k] [Algebra.FiniteType F A]
    (hp : IsDefinedOver F P) :
    ∃ J : Ideal A, vanishingIdeal k Gr (algPoints (A := Gr) ⁅P,P⁆) =
      J.map (Algebra.TensorProduct.includeRight : A →ₐ[F] Gr) :=
  through_ideal (through_commutator hp)

end AlgebraicGeometry.GroupScheme
