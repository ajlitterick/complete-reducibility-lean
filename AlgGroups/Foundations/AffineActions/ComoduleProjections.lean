import AlgGroups.Foundations.AffineActions.ComodulePair

/-! # Projections and finite subcomodules -/

open AlgebraicGeometry AlgebraicGeometry.GroupScheme WithConv Matrix
open scoped TensorProduct

universe u v

namespace AffineDynamics

variable {F k A : Type u} [Field F] [Field k] [Algebra F k]
    [CommRing A] [HopfAlgebra F A]
    {M N : Type u} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    {ρ : Comodule F A M} {σ : Comodule F A N}

lemma left (ρ : Comodule F A M) (σ : Comodule F A N) :
    Intertwines (pair ρ σ) ρ (LinearMap.fst F M N) := by
  have hi (z : M ⊗[F] A) : (LinearMap.fst F M N).rTensor A ((LinearMap.inl F M N).rTensor A z)
      = z := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => rfl
    | add a b ha hb => rw [map_add,map_add,ha,hb]
  have hj (z : N ⊗[F] A) : (LinearMap.fst F M N).rTensor A ((LinearMap.inr F M N).rTensor A z)
      = 0 := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp
    | add a b ha hb => rw [map_add,map_add,ha,hb,add_zero]
  rintro ⟨x,y⟩
  change ρ.coact x = (LinearMap.fst F M N).rTensor A
    ((LinearMap.inl F M N).rTensor A (ρ.coact x) + (LinearMap.inr F M N).rTensor A (σ.coact y))
  rw [map_add,hi,hj,add_zero]

lemma right (ρ : Comodule F A M) (σ : Comodule F A N) :
    Intertwines (pair ρ σ) σ (LinearMap.snd F M N) := by
  have hi (z : M ⊗[F] A) : (LinearMap.snd F M N).rTensor A ((LinearMap.inl F M N).rTensor A z)
      = 0 := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp
    | add a b ha hb => rw [map_add,map_add,ha,hb,add_zero]
  have hj (z : N ⊗[F] A) : (LinearMap.snd F M N).rTensor A ((LinearMap.inr F M N).rTensor A z)
      = z := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => rfl
    | add a b ha hb => rw [map_add,map_add,ha,hb]
  rintro ⟨x,y⟩
  change σ.coact y = (LinearMap.snd F M N).rTensor A
    ((LinearMap.inl F M N).rTensor A (ρ.coact x) + (LinearMap.inr F M N).rTensor A (σ.coact y))
  rw [map_add,hi,hj,zero_add]

lemma Intertwines.restrict {p : M →ₗ[F] N} (h : Intertwines ρ σ p)
    (W : Comodule.Subcomodule ρ) :
    Intertwines W.toComodule σ (p.comp W.toSubmodule.subtype) := by
  intro x
  rw [LinearMap.comp_apply,h,LinearMap.rTensor_comp,LinearMap.comp_apply,W.toComodule_coact]
  rfl

def Invariant (ρ : Comodule F A M) (v : M) : Prop := ρ.coact v = v ⊗ₜ[F] 1

lemma Invariant.restrict {v : M} (hv : Invariant ρ v)
    {W : Comodule.Subcomodule ρ} (h : v ∈ W.toSubmodule) :
    Invariant W.toComodule ⟨v,h⟩ := by
  have hinj : Function.Injective (W.toSubmodule.subtype.rTensor A) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ W.toSubmodule.injective_subtype
  apply hinj
  rw [W.toComodule_coact,LinearMap.rTensor_tmul]
  exact hv

lemma invariant_one (ρ : Comodule F A M) :
    Invariant (pair (regularComodule F A) ρ) (1,0) := by
  change sumCoact (regularComodule F A) ρ (LinearMap.inl F A M 1) = _
  rw [sumCoact_left]
  have he : (regularComodule F A).coact 1 = (1 : A) ⊗ₜ[F] (1 : A) :=
    map_one (Bialgebra.comulAlgHom F A)
  rw [he,LinearMap.rTensor_tmul]
  rfl

end AffineDynamics
