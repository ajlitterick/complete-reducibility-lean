/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.ReductiveModule
import ReductiveReps.SL2.TensorFactor

/-!
# Comodules and representations of the group of points

Let `A` be a reduced Hopf algebra of finite type over an algebraically closed field.

* `Comodule.isCompletelyReducible_iff_rep`: a comodule is completely reducible iff the representation of the group of `k`-points is semisimple;
* `Comodule.rep_tprod`: the representation on a tensor product of comodules;
* `Comodule.isSemisimpleRepresentation_of_tprod_sl2`: if `p` is odd and `E ⊗ C` is semisimple for `SL₂(k)`, with `C ≠ 0`, then `E` is semisimple.
-/

open TensorProduct

universe u

namespace AlgebraicGeometry
namespace GroupScheme

namespace Comodule

variable {k A V W : Type u} [Field k] [CommRing A] [HopfAlgebra k A] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

theorem rep_eq (ρ : Comodule k A V) (g : WithConv (A →ₐ[k] k)) (v : V) :
    ρ.rep g v = TensorProduct.rid k V (g.ofConv.toLinearMap.lTensor V (ρ.coact v)) := rfl

/-- A subcomodule is stable under the points of the group. -/
theorem Subcomodule.rep_mem {ρ : Comodule k A V} (U : ρ.Subcomodule) (g : WithConv (A →ₐ[k] k)) {u : V} (hu : u ∈ U.toSubmodule) :
    ρ.rep g u ∈ U.toSubmodule := by
  obtain ⟨z, hz⟩ := U.coact_mem u hu
  rw [rep_eq, ← hz]
  have h : (TensorProduct.rid k V).toLinearMap ∘ₗ g.ofConv.toLinearMap.lTensor V ∘ₗ U.toSubmodule.subtype.rTensor A =
      U.toSubmodule.subtype ∘ₗ (TensorProduct.rid k U.toSubmodule).toLinearMap ∘ₗ g.ofConv.toLinearMap.lTensor U.toSubmodule := by
    apply TensorProduct.ext'; intro u a; simp
  have h2 := LinearMap.congr_fun h z
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h2
  rw [h2]
  exact Subtype.property _

theorem rid_lTensor_mm (g : A →ₐ[k] k) (x : V ⊗[k] A) (y : W ⊗[k] A) :
    TensorProduct.rid k (V ⊗[k] W) (g.toLinearMap.lTensor (V ⊗[k] W) (mm k V W A (x ⊗ₜ y))) =
      TensorProduct.rid k V (g.toLinearMap.lTensor V x) ⊗ₜ[k] TensorProduct.rid k W (g.toLinearMap.lTensor W y) := by
  refine ind₂ (P := fun x y => TensorProduct.rid k (V ⊗[k] W) (g.toLinearMap.lTensor (V ⊗[k] W) (mm k V W A (x ⊗ₜ y))) =
      TensorProduct.rid k V (g.toLinearMap.lTensor V x) ⊗ₜ[k] TensorProduct.rid k W (g.toLinearMap.lTensor W y))
    (fun x x' y h h' => ?_) (fun x y y' h h' => ?_) (fun v b w b' => ?_) x y
  · simp only [add_tmul, map_add, h, h']
  · simp only [tmul_add, map_add, h, h']
  · simp [mul_smul, smul_tmul', smul_comm (g b)]

/-- The points act on `V ⊗ W` diagonally. -/
theorem rep_tprod (ρ : Comodule k A V) (σ : Comodule k A W) (g : WithConv (A →ₐ[k] k)) :
    (ρ.tprod σ).rep g = (ρ.rep.tprod σ.rep) g := by
  apply TensorProduct.ext'
  intro v w
  rw [Representation.tprod_apply, TensorProduct.map_tmul, rep_eq, tprod_coact, rep_eq, rep_eq]
  exact rid_lTensor_mm g.ofConv _ _

variable [IsAlgClosed k] [Algebra.FiniteType k A] [_root_.IsReduced A]

/-- Complete reducibility can be read on the `k`-points. -/
theorem isCompletelyReducible_iff_rep (ρ : Comodule k A V) : ρ.IsCompletelyReducible ↔ ρ.rep.IsSemisimpleRepresentation := by
  constructor
  · intro h
    refine ⟨fun U => ?_⟩
    obtain ⟨U', hU'⟩ := h ⟨U.toSubmodule, subcomodule_of_invariant_kPoints ρ _ fun g u hu => U.apply_mem_toSubmodule g hu⟩
    refine ⟨⟨U'.toSubmodule, fun g u hu => U'.rep_mem g hu⟩, ?_⟩
    rw [isCompl_iff, disjoint_iff, codisjoint_iff] at hU' ⊢
    exact ⟨Subrepresentation.toSubmodule_injective hU'.1, Subrepresentation.toSubmodule_injective hU'.2⟩
  · intro h U
    obtain ⟨U', hU'⟩ := h.exists_isCompl ⟨U.toSubmodule, fun g u hu => U.rep_mem g hu⟩
    refine ⟨⟨U'.toSubmodule, subcomodule_of_invariant_kPoints ρ _ fun g u hu => U'.apply_mem_toSubmodule g hu⟩, ?_⟩
    rw [isCompl_iff, disjoint_iff, codisjoint_iff] at hU' ⊢
    exact ⟨congrArg Subrepresentation.toSubmodule hU'.1, congrArg Subrepresentation.toSubmodule hU'.2⟩

/-- **Tensor factors of semisimple modules for `SL₂(k)`**, `p` odd. -/
theorem isSemisimpleRepresentation_of_tprod_sl2 (p : ℕ) [Fact p.Prime] [CharP k p] (hp2 : p ≠ 2) [Module.Finite k V] [Module.Finite k W]
    [Nontrivial W] (ρ : Comodule k (SLHopf k (Fin 2)) V) (σ : Comodule k (SLHopf k (Fin 2)) W)
    (h : (ρ.rep.tprod σ.rep).IsSemisimpleRepresentation) : ρ.rep.IsSemisimpleRepresentation := by
  rw [← isCompletelyReducible_iff_rep]
  refine SL2.isCompletelyReducible_of_tprod p hp2 ρ σ ((isCompletelyReducible_iff_rep _).2 ?_)
  rwa [show (ρ.tprod σ).rep = ρ.rep.tprod σ.rep from MonoidHom.ext fun g => rep_tprod ρ σ g]

end Comodule

end GroupScheme
end AlgebraicGeometry
