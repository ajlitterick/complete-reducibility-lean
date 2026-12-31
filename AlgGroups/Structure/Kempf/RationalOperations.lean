/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Foundations.ComoduleRep
import AlgGroups.Structure.Kempf.RationalRep
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RepresentationTheory.Subrepresentation

/-! # Subquotients, tensors and duals of rational representations -/

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

section Closure

variable {ρ : Representation k (WithConv (A →ₐ[k] k)) V} {σ : Representation k (WithConv (A →ₐ[k] k)) W}

theorem IsRational.of_injective (h : IsRational σ) (φ : V →ₗ[k] W) (hφ : Function.Injective φ) (hc : ∀ g v, φ (ρ g v) = σ g (φ v)) :
    IsRational ρ := fun f v => by
  obtain ⟨ψ, hψ⟩ := φ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hφ)
  obtain ⟨F, hF⟩ := h (f ∘ₗ ψ) (φ v)
  refine ⟨F, fun g => ?_⟩
  rw [← hF, ← hc, LinearMap.comp_apply, ← LinearMap.comp_apply ψ φ, hψ, LinearMap.id_apply]

theorem IsRational.of_surjective (h : IsRational ρ) (φ : V →ₗ[k] W) (hφ : Function.Surjective φ) (hc : ∀ g v, φ (ρ g v) = σ g (φ v)) :
    IsRational σ := fun f w => by
  obtain ⟨v, rfl⟩ := hφ w
  obtain ⟨F, hF⟩ := h (f ∘ₗ φ) v
  exact ⟨F, fun g => by rw [← hF, ← hc]; rfl⟩

theorem IsRational.sub (h : IsRational ρ) (U : Submodule k V) (hU : ∀ g, U ≤ U.comap (ρ g)) : IsRational (ρ.subrepresentation U hU) :=
  h.of_injective U.subtype U.injective_subtype fun _ _ => rfl

theorem IsRational.quot (h : IsRational ρ) (U : Submodule k V) (hU : ∀ g, U ≤ U.comap (ρ g)) : IsRational (ρ.quotient U hU) :=
  h.of_surjective U.mkQ U.mkQ_surjective fun _ _ => rfl

theorem IsRational.dual [FiniteDimensional k V] (h : IsRational ρ) : IsRational ρ.dual := fun f φ => by
  obtain ⟨v, rfl⟩ := (Module.evalEquiv k V).surjective f
  obtain ⟨F, hF⟩ := h φ v
  refine ⟨HopfAlgebra.antipode k F, fun g => ?_⟩
  have := hF g⁻¹
  exact this

theorem IsRational.tprod [FiniteDimensional k V] [FiniteDimensional k W] (h : IsRational ρ) (h' : IsRational σ) : IsRational (ρ.tprod σ) := fun f x => by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨F, hF⟩ := hx; obtain ⟨F', hF'⟩ := hy
    exact ⟨F + F', fun g => by rw [map_add, map_add, hF, hF', map_add]⟩
  | tmul v w =>
    let b := Module.finBasis k V
    let c := Module.finBasis k W
    choose F hF using fun i => h (b.coord i) v
    choose F' hF' using fun i => h' (c.coord i) w
    refine ⟨∑ i, ∑ j, f (b i ⊗ₜ c j) • (F i * F' j), fun g => ?_⟩
    have h1 : ρ g v = ∑ i, g.ofConv (F i) • b i := by
      conv_lhs => rw [← b.sum_repr (ρ g v)]
      exact Finset.sum_congr rfl fun i _ => by rw [← hF]; rfl
    have h2 : σ g w = ∑ i, g.ofConv (F' i) • c i := by
      conv_lhs => rw [← c.sum_repr (σ g w)]
      exact Finset.sum_congr rfl fun i _ => by rw [← hF']; rfl
    rw [Representation.tprod_apply, TensorProduct.map_tmul, h1, h2, sum_tmul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tmul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_tmul_smul, map_smul, map_smul, map_mul, smul_eq_mul, smul_eq_mul, mul_comm]

end Closure

variable {ρ : Representation k (WithConv (A →ₐ[k] k)) V}

/-- The space of linear maps is a rational module. -/
theorem IsRational.linHom {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k V] [FiniteDimensional k W]
    {σ : Representation k (WithConv (A →ₐ[k] k)) W} (hρ : IsRational ρ) (hσ : IsRational σ) : IsRational (ρ.linHom σ) :=
  (hρ.dual.tprod hσ).of_surjective (dualTensorHom k V W) (dualTensorHomEquiv k V W).surjective
    fun g v => LinearMap.congr_fun (Representation.dualTensorHom_comm ρ σ g) v

/-- The representation on a comodule is rational. -/
theorem Comodule.isRational_rep (τ : Comodule k A V) : IsRational τ.rep := fun f v => by
  refine ⟨TensorProduct.lid k A (f.rTensor A (τ.coact v)), fun g => ?_⟩
  have h : f ∘ₗ (TensorProduct.rid k V).toLinearMap ∘ₗ g.ofConv.toLinearMap.lTensor V =
      g.ofConv.toLinearMap ∘ₗ (TensorProduct.lid k A).toLinearMap ∘ₗ f.rTensor A := by
    apply TensorProduct.ext'; intro w a; simp [mul_comm]
  exact LinearMap.congr_fun h (τ.coact v)

end AlgebraicGeometry.GroupScheme
