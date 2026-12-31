import ReductiveReps.SmallDimension.Alternating

/-! # The tensor product in the exterior square of a direct sum -/

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace AlgebraicGeometry.GroupScheme.BHMR

variable {k G V W E : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup E] [Module k E]
  {ρ : Representation k G V} {σ : Representation k G W} {τ : Representation k G E}

theorem tensor_of_wedge (e : (V × W) ≃ₗ[k] E)
    (he : ∀ g x, τ g (e x) = e ((ρ.prod σ) g x))
    (hs : (subRepOf (wedge τ)).IsSemisimpleRepresentation) :
    (ρ.tprod σ).IsSemisimpleRepresentation := by
  let f := e.toLinearMap.comp (LinearMap.inl k V W)
  let f' := (LinearMap.fst k V W).comp e.symm.toLinearMap
  let g := e.toLinearMap.comp (LinearMap.inr k V W)
  let g' := (LinearMap.snd k V W).comp e.symm.toLinearMap
  let a := (alt k E).comp (TensorProduct.map f g)
  let b := TensorProduct.map f' g'
  have hba : b.comp a = LinearMap.id := by
    apply TensorProduct.ext'
    intro v w
    rw [LinearMap.comp_apply,LinearMap.comp_apply,TensorProduct.map_tmul,
      alt_tmul,map_sub,TensorProduct.map_tmul,TensorProduct.map_tmul]
    simp [f,g,f',g']
  let j : V ⊗[k] W →ₗ[k] (wedge τ).toSubmodule :=
    a.codRestrict _ (fun x => ⟨TensorProduct.map f g x,rfl⟩)
  have hj : Function.Injective j := by
    intro x y h
    have he' : a x = a y := congrArg Subtype.val h
    exact (LinearMap.congr_fun hba x).symm.trans
      ((congrArg b he').trans (LinearMap.congr_fun hba y))
  refine hs.of_injective j hj ?_
  intro z x
  have hfg : TensorProduct.map (τ z) (τ z) (TensorProduct.map f g x) =
      TensorProduct.map f g (TensorProduct.map (ρ z) (σ z) x) := by
    have hf (v : V) : τ z (f v) = f (ρ z v) := by
      change τ z (e (v,0)) = e (ρ z v,0)
      rw [he]
      exact congrArg e (Prod.ext rfl (map_zero (σ z)))
    have hg (w : W) : τ z (g w) = g (σ z w) := by
      change τ z (e (0,w)) = e (0,σ z w)
      rw [he]
      exact congrArg e (Prod.ext (map_zero (ρ z)) rfl)
    induction x using TensorProduct.inductionOn with
    | tmul => rw [TensorProduct.map_tmul,TensorProduct.map_tmul,hf,hg,
        TensorProduct.map_tmul,TensorProduct.map_tmul]
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  apply Subtype.ext
  change TensorProduct.map (τ z) (τ z) (alt k E (TensorProduct.map f g x)) =
    alt k E (TensorProduct.map f g (TensorProduct.map (ρ z) (σ z) x))
  rw [← alt_map,hfg]

end AlgebraicGeometry.GroupScheme.BHMR
