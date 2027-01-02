/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.Weights.Symplectic
import ReductiveReps.Linearisation

/-!
# Rational representations are given by homomorphisms to `GL_m`

* `ReductiveReps.Linearisation` supplies `exists_glHopf`, the construction
  of a Hopf homomorphism from a rational representation and a basis.
* `allSS_of_stdRep`: hence statements about all modules of small dimension need to be checked for standard representations only.
-/

universe u v

open CategoryTheory AlgebraicGeometry TensorProduct

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

/-- A tensor in `V ⊗ A` which vanishes at all points of the second factor is zero. -/
theorem tensor_eq_zero_of_points {V : Type*} [AddCommGroup V] [Module k V] {z : V ⊗[k] A}
    (h : ∀ g : WithConv (A →ₐ[k] k), TensorProduct.rid k V (g.ofConv.toLinearMap.lTensor V z) = 0) : z = 0 :=
  tensor_eq_zero_of_points_of_isReduced (k := k) h

/-- A regular function whose values form a homomorphism `G(k) → k` is group-like, i.e. a character of the algebraic group. -/
theorem isGroupLikeElem_of_monoidHom {F : A} (χ : WithConv (A →ₐ[k] k) →* k) (h : ∀ g, χ g = g.ofConv F) : IsGroupLikeElem k F where
  counit_eq_one := by
    have h1 := h 1
    rw [map_one] at h1
    exact h1.symm
  comul_eq_tmul_self := by
    refine sub_eq_zero.1 (tensor_eq_zero_of_points (k := k) fun g => eq_zero_of_forall_ofConv (k := k) fun g' => ?_)
    let 𝓡 := Coalgebra.Repr.arbitrary k F
    have h1 : χ (g' * g) = ∑ i ∈ 𝓡.index, g'.ofConv (𝓡.left i) * g.ofConv (𝓡.right i) := by
      rw [h, AlgHom.convMul_apply, ← 𝓡.eq]
      simp
    rw [map_mul, h, h] at h1
    rw [← 𝓡.eq]
    simp only [map_sub, map_sum, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, TensorProduct.rid_tmul, map_smul, smul_eq_mul]
    rw [sub_eq_zero, mul_comm (g.ofConv F), h1]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

variable {V : Type*} [AddCommGroup V] [Module k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V}

theorem allSS_of_stdRep {b : ℕ} (h : ∀ (m : ℕ) (E : GLHopf k (Fin m) →ₐc[k] A), m < b → (stdRep E).IsSemisimpleRepresentation) : AllSS.{u, v} k A b := by
  intro W _ _ _ σ hσ hd
  let e := Module.finBasis k W
  obtain ⟨s, hs⟩ := exists_glHopf hσ e
  exact (h _ s hd).of_injective e.equivFun.toLinearMap e.equivFun.injective fun g v => (hs g v).symm

end GroupScheme
end AlgebraicGeometry
