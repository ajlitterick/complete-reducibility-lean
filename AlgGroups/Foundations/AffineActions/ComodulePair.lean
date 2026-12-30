import AlgGroups.Foundations.IdentityComponent

/-! # Direct sums of comodules -/

open AlgebraicGeometry AlgebraicGeometry.GroupScheme WithConv Matrix
open scoped TensorProduct

universe u v

namespace AffineDynamics

variable {F k A : Type u} [Field F] [Field k] [Algebra F k]
    [CommRing A] [HopfAlgebra F A]
    {M N : Type u} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    {ρ : Comodule F A M} {σ : Comodule F A N}

/-- An equivariant linear map, written in the direction of the
underlying linear map. -/
def Intertwines (ρ : Comodule F A M) (σ : Comodule F A N) (p : M →ₗ[F] N) :=
  ∀ x, σ.coact (p x) = p.rTensor A (ρ.coact x)

section Check

variable {p : M →ₗ[F] N} {τ : N →ₗ[F] N ⊗[F] A}

lemma coassoc_on (h : ∀ v, τ (p v) = p.rTensor A (ρ.coact v)) (x : M) :
    TensorProduct.assoc F N A A (τ.rTensor A (τ (p x))) =
      (Coalgebra.comul (R := F) (A := A)).lTensor N (τ (p x)) := by
  let Δ := Coalgebra.comul (R := F) (A := A)
  have h₁ (z : M ⊗[F] A) :
      TensorProduct.assoc F N A A (τ.rTensor A (p.rTensor A z)) =
        p.rTensor (A ⊗[F] A) (TensorProduct.assoc F M A A (ρ.coact.rTensor A z)) := by
    induction z using TensorProduct.inductionOn with
    | tmul v a =>
      rw [LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,h,LinearMap.rTensor_tmul]
      generalize ρ.coact v = y
      induction y using TensorProduct.inductionOn with
      | tmul b c => simp only [LinearMap.rTensor_tmul,TensorProduct.assoc_tmul]
      | add a b ha hb => rw [map_add,TensorProduct.add_tmul,map_add,ha,hb,TensorProduct.add_tmul,
          map_add,map_add]
    | add a b ha hb => simp only [map_add,ha,hb]
  have h₂ (z : M ⊗[F] A) : Δ.lTensor N (p.rTensor A z) =
      p.rTensor (A ⊗[F] A) (Δ.lTensor M z) := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp only [LinearMap.rTensor_tmul,LinearMap.lTensor_tmul]
    | add a b ha hb => simp only [map_add,ha,hb]
  rw [h,h₁,h₂]
  exact congrArg (p.rTensor _) (LinearMap.congr_fun ρ.coassoc x)

lemma counit_on (h : ∀ v, τ (p v) = p.rTensor A (ρ.coact v)) (x : M) :
    TensorProduct.rid F N ((Coalgebra.counit (R := F) (A := A)).lTensor N (τ (p x))) = p x := by
  let ε := Coalgebra.counit (R := F) (A := A)
  have he (z : M ⊗[F] A) : TensorProduct.rid F N (ε.lTensor N (p.rTensor A z)) =
      p (TensorProduct.rid F M (ε.lTensor M z)) := by
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [LinearMap.rTensor_tmul,LinearMap.lTensor_tmul,TensorProduct.rid_tmul,map_smul]
    | add a b ha hb => simp only [map_add,ha,hb]
  rw [h,he]
  exact congrArg p (LinearMap.congr_fun ρ.counit x)

end Check

noncomputable def sumCoact (ρ : Comodule F A M) (σ : Comodule F A N) :
    M × N →ₗ[F] (M × N) ⊗[F] A :=
  (((LinearMap.inl F M N).rTensor A).comp ρ.coact).coprod
    (((LinearMap.inr F M N).rTensor A).comp σ.coact)

lemma sumCoact_left (ρ : Comodule F A M) (σ : Comodule F A N) (x : M) :
    sumCoact ρ σ (LinearMap.inl F M N x) = (LinearMap.inl F M N).rTensor A (ρ.coact x) := by
  simp [sumCoact]

lemma sumCoact_right (ρ : Comodule F A M) (σ : Comodule F A N) (x : N) :
    sumCoact ρ σ (LinearMap.inr F M N x) = (LinearMap.inr F M N).rTensor A (σ.coact x) := by
  simp [sumCoact]

/-- Direct sum on the product module. -/
noncomputable def pair (ρ : Comodule F A M) (σ : Comodule F A N) : Comodule F A (M × N) where
  coact := sumCoact ρ σ
  coassoc := by
    apply LinearMap.ext
    rintro ⟨x,y⟩
    have he : (x,y) = LinearMap.inl F M N x + LinearMap.inr F M N y := by simp
    rw [he,map_add,map_add]
    exact congrArg₂ (· + ·) (coassoc_on (sumCoact_left ρ σ) x) (coassoc_on (sumCoact_right ρ σ) y)
  counit := by
    apply LinearMap.ext
    rintro ⟨x,y⟩
    have he : (x,y) = LinearMap.inl F M N x + LinearMap.inr F M N y := by simp
    rw [he,map_add,map_add]
    exact congrArg₂ (· + ·) (counit_on (sumCoact_left ρ σ) x) (counit_on (sumCoact_right ρ σ) y)

end AffineDynamics
