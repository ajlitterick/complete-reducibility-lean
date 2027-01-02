/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Foundations.ComoduleRep
import AlgGroups.Foundations.Rational.Basic
import AlgGroups.Foundations.HopfPoints
import AlgGroups.Foundations.Hopf.PointExt

/-! # Rational representations and comodules on a reduced group -/

open CategoryTheory AlgebraicGeometry TensorProduct Polynomial
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

section Rational

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [_root_.IsReduced A]

/-- A tensor in `V ⊗ A` which vanishes at all points of the second factor is zero. -/
theorem tensor_eq_zero_of_points_of_isReduced {V : Type*} [AddCommGroup V] [Module k V] {z : V ⊗[k] A}
    (h : ∀ g : WithConv (A →ₐ[k] k), TensorProduct.rid k V (g.ofConv.toLinearMap.lTensor V z) = 0) : z = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace k V
  let e := b.baseChange A
  have h1 : TensorProduct.comm k V A z = 0 := by
    refine e.repr.injective (Finsupp.ext fun i => ?_)
    rw [map_zero, zero_apply]
    refine eq_zero_of_forall_ofConv (k := k) fun g => ?_
    have h2 : ∀ z : V ⊗[k] A, g.ofConv (e.repr (TensorProduct.comm k V A z) i) = b.repr (TensorProduct.rid k V (g.ofConv.toLinearMap.lTensor V z)) i := fun z => by
      induction z using TensorProduct.inductionOn with
      | tmul v a =>
        simp [e, Module.Basis.baseChange_repr_tmul, mul_comm]
      | add x y hx hy => simp only [map_add, add_apply, hx, hy]
    rw [h2, h]; simp
  exact (TensorProduct.comm k V A).injective (h1.trans (map_zero _).symm)

/-- A finite-dimensional rational representation comes from a comodule. -/
theorem exists_comodule_of_isRational {V : Type*} [AddCommGroup V] [Module k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V} (hρ : IsRational ρ) {m : ℕ}
    (b : Module.Basis (Fin m) k V) : ∃ C : Comodule k A V, ∀ g, C.rep g = ρ g := by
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
    refine tensor_eq_zero_of_points_of_isReduced (k := k) fun h => ?_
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
  exact ⟨C, fun g => LinearMap.ext fun v => hcρ g v⟩

/-- Recover a comodule from a finite-dimensional rational representation,
without choosing a basis in the calling code. -/
theorem IsRational.exists_comodule {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {ρ : Representation k (GPoints k A) V} (hρ : IsRational ρ) :
    ∃ C : Comodule k A V, C.rep = ρ := by
  obtain ⟨C, h⟩ := exists_comodule_of_isRational hρ (Module.finBasis k V)
  exact ⟨C, MonoidHom.ext h⟩

end Rational

end AlgebraicGeometry.GroupScheme
