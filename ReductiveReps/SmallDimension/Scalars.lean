import ReductiveReps.SmallDimension.Sums
import ReductiveReps.Weights.Splitting

/-! # Scalar changes of operators

This covers tensoring with a one-dimensional factor in the Steinberg
decomposition and adjoining the centre to the derived subgroup. -/

open Representation
open scoped TensorProduct
namespace AlgebraicGeometry.GroupScheme.BHMR

variable {k G D V W : Type*} [Field k] [Group G] [Group D]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

theorem semisimple_of_scalar_operators {ρ : Representation k G V} {τ : Representation k D V}
    (hρ : ρ.IsSemisimpleRepresentation)
    (h : ∀ g, ∃ d c, ρ g = (c : k) • τ d) (h' : ∀ d, ∃ g c, τ d = (c : k) • ρ g) :
    τ.IsSemisimpleRepresentation := by
  refine isSemisimpleRepresentation_of_exists_projection fun E hE => ?_
  obtain ⟨f,hf,hi,hc⟩ := hρ.exists_projection E fun g v hv => by
    obtain ⟨d,c,he⟩ := h g
    rw [he,LinearMap.smul_apply]
    exact E.smul_mem c (hE d v hv)
  refine ⟨f,hf,hi,fun d v => ?_⟩
  obtain ⟨g,c,he⟩ := h' d
  rw [he,LinearMap.smul_apply,LinearMap.smul_apply,map_smul,hc]

variable {ρ : Representation k G V} {σ : Representation k G W}
open TensorProduct

private theorem tensor_trivial_line (hρ : ρ.IsSemisimpleRepresentation)
    [FiniteDimensional k W] (hd : Module.finrank k W = 1) :
    (ρ.tprod (trivial k G W)).IsSemisimpleRepresentation := by
  obtain ⟨w,_,hw⟩ := finrank_eq_one_iff'.mp hd
  let f : V →ₗ[k] V ⊗[k] W := (TensorProduct.mk k V W).flip w
  refine isSemisimple_of_surjective hρ f ?_ (fun _ _ => rfl)
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul v z =>
    obtain ⟨c,rfl⟩ := hw z
    exact ⟨c • v,TensorProduct.smul_tmul _ _ _⟩
  | add a b ha hb =>
    obtain ⟨v,rfl⟩ := ha
    obtain ⟨u,rfl⟩ := hb
    exact ⟨v+u,map_add _ _ _⟩

theorem tensor_line (hρ : ρ.IsSemisimpleRepresentation)
    [FiniteDimensional k W] (hd : Module.finrank k W = 1) :
    (ρ.tprod σ).IsSemisimpleRepresentation := by
  have hs (g : G) : ∃ c : k, c ≠ 0 ∧ ρ.tprod σ g = c • ρ.tprod (trivial k G W) g := by
    obtain ⟨w,hw,h⟩ := finrank_eq_one_iff'.mp hd
    obtain ⟨c,hc⟩ := h (σ g w)
    refine ⟨c,?_,?_⟩
    · intro hz
      rw [hz,zero_smul] at hc
      have he := congrArg (σ g⁻¹) hc
      rw [map_zero,← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one] at he
      exact hw he.symm
    · apply TensorProduct.ext'
      intro v z
      obtain ⟨a,rfl⟩ := h z
      change ρ g v ⊗ₜ[k] σ g (a • w) = c • (ρ g v ⊗ₜ[k] (a • w))
      rw [map_smul,← hc,smul_comm a c,TensorProduct.tmul_smul]
  refine semisimple_of_scalar_operators (tensor_trivial_line hρ hd) ?_ ?_
  · intro g
    obtain ⟨c,hc,he⟩ := hs g
    exact ⟨g,c⁻¹,by rw [he,inv_smul_smul₀ hc]⟩
  · intro g
    obtain ⟨c,_,he⟩ := hs g
    exact ⟨g,c,he⟩

end AlgebraicGeometry.GroupScheme.BHMR
