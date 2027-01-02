/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Foundations.Rational.Comodule
import ReductiveReps.Standard

/-! # Writing a rational representation as a homomorphism to GL -/

open AlgebraicGeometry TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

variable {V : Type*} [AddCommGroup V] [Module k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V}

/-- Express a rational representation in a given basis using its comodule. -/
theorem exists_glHopf (hρ : IsRational ρ) {m : ℕ} (b : Module.Basis (Fin m) k V) :
    ∃ σ : GLHopf k (Fin m) →ₐc[k] A, ∀ g v, b.equivFun (ρ g v) = stdRep σ g (b.equivFun v) := by
  obtain ⟨C, hC⟩ := exists_comodule_of_isRational hρ b
  refine ⟨C.glBialgHom b, fun g => ?_⟩
  have h : b.equivFun.toLinearMap ∘ₗ ρ g =
      stdRep (C.glBialgHom b) g ∘ₗ b.equivFun.toLinearMap := b.ext fun j => by
    funext i
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [stdRep_apply, ← hC g]
    simp only [Comodule.glBialgHom_glX, Module.Basis.equivFun_self, Module.Basis.equivFun_apply]
    change b.repr (TensorProduct.rid k V
      (g.ofConv.toLinearMap.lTensor V (C.coact (b j)))) i = _
    rw [C.coact_basis b]
    simp [Finsupp.single_apply]
  exact fun v => LinearMap.congr_fun h v

end AlgebraicGeometry.GroupScheme
