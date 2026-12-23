/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.Weights.Symplectic

/-!
# Rational representations are given by homomorphisms to `GL_m`

* `exists_glHopf`: a rational representation on `V`, together with a basis of `V`, is the standard representation for a homomorphism of Hopf algebras
  `GLHopf k (Fin m) → A`.
* `allSS_of_stdRep`: hence statements about all modules of small dimension need to be checked for standard representations only.
-/

universe u v

open CategoryTheory AlgebraicGeometry TensorProduct

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

/-- A regular function which vanishes at all points is zero. -/
theorem eq_zero_of_forall_ofConv {a : A} (h : ∀ g : WithConv (A →ₐ[k] k), g.ofConv a = 0) : a = 0 := by
  have : IsDomain (A ⧸ (⊥ : Ideal A)) := (Ideal.Quotient.isDomain_iff_prime _).2 Ideal.isPrime_bot
  have h1 := mem_of_forall_killsIdeal (k := k) (⊥ : Ideal A) (a := a) fun g _ => h g
  exact (Submodule.mem_bot A).1 h1

/-- A tensor in `V ⊗ A` which vanishes at all points of the second factor is zero. -/
theorem tensor_eq_zero_of_points {V : Type*} [AddCommGroup V] [Module k V] {z : V ⊗[k] A}
    (h : ∀ g : WithConv (A →ₐ[k] k), TensorProduct.rid k V (g.ofConv.toLinearMap.lTensor V z) = 0) : z = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace k V
  let e := b.baseChange A
  have h1 : TensorProduct.comm k V A z = 0 := by
    refine e.repr.injective (Finsupp.ext fun i => ?_)
    rw [map_zero, Finsupp.zero_apply]
    refine eq_zero_of_forall_ofConv (k := k) fun g => ?_
    have h2 : ∀ z : V ⊗[k] A, g.ofConv (e.repr (TensorProduct.comm k V A z) i) = b.repr (TensorProduct.rid k V (g.ofConv.toLinearMap.lTensor V z)) i := fun z => by
      induction z using TensorProduct.inductionOn with
      | tmul v a =>
        simp [e, Module.Basis.baseChange_repr_tmul, mul_comm]
      | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
    rw [h2, h]; simp
  exact (TensorProduct.comm k V A).injective (h1.trans (map_zero _).symm)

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

theorem exists_glHopf (hρ : IsRational ρ) {m : ℕ} (b : Module.Basis (Fin m) k V) :
    ∃ σ : GLHopf k (Fin m) →ₐc[k] A, ∀ g v, b.equivFun (ρ g v) = stdRep σ g (b.equivFun v) := by
  classical
  choose F hF using fun i j => hρ (b.coord i) (b j)
  have hb : ∀ g j, ρ g (b j) = ∑ i, g.ofConv (F i j) • b i := fun g j => by
    conv_lhs => rw [← b.sum_repr (ρ g (b j))]
    exact Finset.sum_congr rfl fun i _ => by rw [← hF]; rfl
  let c : V →ₗ[k] V ⊗[k] A := b.constr k fun j => ∑ i, b i ⊗ₜ F i j
  have hc : ∀ j, c (b j) = ∑ i, b i ⊗ₜ F i j := fun j => b.constr_basis k _ j
  have hcρ : ∀ (g : WithConv (A →ₐ[k] k)) v, TensorProduct.rid k V (g.ofConv.toLinearMap.lTensor V (c v)) = ρ g v := fun g => by
    have : (TensorProduct.rid k V).toLinearMap ∘ₗ g.ofConv.toLinearMap.lTensor V ∘ₗ c = ρ g := b.ext fun j => by
      simp [hc, hb]
    exact fun v => LinearMap.congr_fun this v
  have hcomul : ∀ i j, Coalgebra.comul (R := k) (F i j) = ∑ l, F i l ⊗ₜ[k] F l j := fun i j => by
    rw [← sub_eq_zero]
    refine tensor_eq_zero_of_points (k := k) fun h => ?_
    refine eq_zero_of_forall_ofConv (k := k) fun g => ?_
    have h1 : ∀ z : A ⊗[k] A, g.ofConv (TensorProduct.rid k A (h.ofConv.toLinearMap.lTensor A z)) =
        Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.map g.ofConv h.ofConv z) := fun z => by
      induction z using TensorProduct.inductionOn with
      | tmul x y => simp [mul_comm]
      | add x y hx hy => simp only [map_add, hx, hy]
    have h2 : (g * h).ofConv (F i j) = Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.map g.ofConv h.ofConv (Coalgebra.comul (R := k) (F i j))) := by
      rw [AlgHom.convMul_def]; rfl
    rw [map_sub, map_sub, map_sub, h1, h1, ← h2, ← hF, map_mul, mul_apply_eq_comp, hb h, map_sum, map_sum, map_sum, map_sum, ← sub_self (∑ l, g.ofConv (F i l) * h.ofConv (F l j))]
    congr 1
    · exact Finset.sum_congr rfl fun l _ => by rw [map_smul, map_smul, hF, smul_eq_mul, mul_comm]
  have hcounit : ∀ i j, Coalgebra.counit (R := k) (F i j) = if i = j then 1 else 0 := fun i j => by
    have h1 := hF i j 1
    rw [map_one] at h1
    have h2 : (1 : WithConv (A →ₐ[k] k)).ofConv (F i j) = Coalgebra.counit (R := k) (F i j) := rfl
    rw [← h2, ← h1]
    simp [Module.Basis.coord_apply, Finsupp.single_apply]
  let C : Comodule k A V :=
    { coact := c
      coassoc := b.ext fun j => by
        simp only [LinearMap.comp_apply, hc, map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.sum_tmul, hcomul, TensorProduct.tmul_sum,
          LinearEquiv.coe_toLinearMap, TensorProduct.assoc_tmul]
        rw [Finset.sum_comm]
      counit := b.ext fun j => by
        simp [hc, hcounit] }
  have hC : ∀ i j, C.matrixCoeff b i j = F i j := fun i j => by
    change TensorProduct.lid k A ((b.coord i).rTensor A (c (b j))) = _
    rw [hc]
    simp [Finsupp.single_apply]
  refine ⟨C.glBialgHom b, fun g => ?_⟩
  have h1 : b.equivFun.toLinearMap ∘ₗ ρ g = stdRep (C.glBialgHom b) g ∘ₗ b.equivFun.toLinearMap := b.ext fun j => by
    funext i
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [stdRep_apply]
    simp only [Comodule.glBialgHom_glX, hC, Module.Basis.equivFun_self]
    rw [Module.Basis.equivFun_apply, show b.repr (ρ g (b j)) i = g.ofConv (F i j) from hF i j g]
    simp
  exact fun v => LinearMap.congr_fun h1 v

theorem allSS_of_stdRep {b : ℕ} (h : ∀ (m : ℕ) (E : GLHopf k (Fin m) →ₐc[k] A), m < b → (stdRep E).IsSemisimpleRepresentation) : AllSS.{u, v} k A b := by
  intro W _ _ _ σ hσ hd
  let e := Module.finBasis k W
  obtain ⟨s, hs⟩ := exists_glHopf hσ e
  exact (h _ s hd).of_injective e.equivFun.toLinearMap e.equivFun.injective fun g v => (hs g v).symm

end GroupScheme
end AlgebraicGeometry
