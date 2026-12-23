/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.SL2.Functionals

/-!
# Tensor products and restriction of comodules

* `Comodule.tprod ρ σ`: the tensor product of two comodules for a commutative Hopf algebra;
* `Comodule.push π ρ`: the comodule for `B` obtained from `ρ` and a homomorphism `π : A → B`. This is the restriction of a representation
  along a homomorphism of groups;
* `Comodule.push_tprod`: restriction commutes with tensor products;
* `Comodule.ac_tprod`: the action of a functional on a tensor product.
-/

open TensorProduct

namespace AlgebraicGeometry

namespace GroupScheme

namespace Comodule

section mm
variable {k V W B B' : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B']

variable (k V W B) in
/-- The map `(v ⊗ b, w ⊗ b') ↦ (v ⊗ w) ⊗ b b'`. -/
noncomputable def mm : (V ⊗[k] B) ⊗[k] (W ⊗[k] B) →ₗ[k] (V ⊗[k] W) ⊗[k] B :=
  (LinearMap.mul' k B).lTensor (V ⊗[k] W) ∘ₗ (TensorProduct.tensorTensorTensorComm k V B W B).toLinearMap

@[simp]
theorem mm_tmul (v : V) (b : B) (w : W) (b' : B) : mm k V W B ((v ⊗ₜ b) ⊗ₜ (w ⊗ₜ b')) = (v ⊗ₜ w) ⊗ₜ (b * b') := by simp [mm]

/-- It is enough to compare bilinear maps on pure tensors. -/
theorem ind₂ {P : V ⊗[k] B → W ⊗[k] B' → Prop} (h1 : ∀ x x' y, P x y → P x' y → P (x + x') y) (h2 : ∀ x y y', P x y → P x y' → P x (y + y'))
    (h : ∀ v b w b', P (v ⊗ₜ b) (w ⊗ₜ b')) (x : V ⊗[k] B) (y : W ⊗[k] B') : P x y := by
  induction x with
  | add x x' hx hx' => exact h1 _ _ _ hx hx'
  | tmul v b =>
    induction y with
    | add y y' hy hy' => exact h2 _ _ _ hy hy'
    | tmul w b' => exact h v b w b'

theorem lTensor_mm (π : B →ₐ[k] B') (x : V ⊗[k] B) (y : W ⊗[k] B) :
    π.toLinearMap.lTensor (V ⊗[k] W) (mm k V W B (x ⊗ₜ y)) = mm k V W B' (π.toLinearMap.lTensor V x ⊗ₜ π.toLinearMap.lTensor W y) := by
  refine ind₂ (P := fun x y => π.toLinearMap.lTensor (V ⊗[k] W) (mm k V W B (x ⊗ₜ y)) =
    mm k V W B' (π.toLinearMap.lTensor V x ⊗ₜ π.toLinearMap.lTensor W y))
    (fun x x' y h h' => ?_) (fun x y y' h h' => ?_) (fun v b w b' => ?_) x y
  · simp only [add_tmul, map_add, h, h']
  · simp only [tmul_add, map_add, h, h']
  · simp

end mm

variable {k A B V W : Type*} [Field k] [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

theorem ext' {ρ σ : Comodule k A V} (h : ∀ v, ρ.coact v = σ.coact v) : ρ = σ := by
  cases ρ; cases σ
  congr
  exact LinearMap.ext h

/-- The tensor product of two comodules. -/
noncomputable def tprod (ρ : Comodule k A V) (σ : Comodule k A W) : Comodule k A (V ⊗[k] W) where
  coact := mm k V W A ∘ₗ TensorProduct.map ρ.coact σ.coact
  coassoc := by
    refine TensorProduct.ext' fun v w => ?_
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap]
    have h1 : ∀ (x : V ⊗[k] A) (y : W ⊗[k] A), TensorProduct.assoc k (V ⊗[k] W) A A
        ((mm k V W A ∘ₗ TensorProduct.map ρ.coact σ.coact).rTensor A (mm k V W A (x ⊗ₜ y))) =
        mm k V W (A ⊗[k] A) (TensorProduct.assoc k V A A (ρ.coact.rTensor A x) ⊗ₜ TensorProduct.assoc k W A A (σ.coact.rTensor A y)) := by
      refine ind₂ (fun x x' y h h' => ?_) (fun x y y' h h' => ?_) (fun v b w b' => ?_)
      · simp only [add_tmul, map_add, h, h']
      · simp only [tmul_add, map_add, h, h']
      · simp only [mm_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply, TensorProduct.map_tmul]
        refine ind₂ (P := fun x y => TensorProduct.assoc k (V ⊗[k] W) A A (mm k V W A (x ⊗ₜ y) ⊗ₜ (b * b')) =
          mm k V W (A ⊗[k] A) (TensorProduct.assoc k V A A (x ⊗ₜ b) ⊗ₜ TensorProduct.assoc k W A A (y ⊗ₜ b')))
          (fun x x' y h h' => ?_) (fun x y y' h h' => ?_) (fun v b w b' => ?_) (ρ.coact v) (σ.coact w)
        · simp only [add_tmul, map_add, h, h']
        · simp only [tmul_add, add_tmul, map_add, h, h']
        · simp
    have h2 : ∀ (x : V ⊗[k] A) (y : W ⊗[k] A), (Coalgebra.comul (R := k) (A := A)).lTensor (V ⊗[k] W) (mm k V W A (x ⊗ₜ y)) =
        mm k V W (A ⊗[k] A) ((Coalgebra.comul (R := k) (A := A)).lTensor V x ⊗ₜ (Coalgebra.comul (R := k) (A := A)).lTensor W y) :=
      lTensor_mm (Bialgebra.comulAlgHom k A)
    have h3 := LinearMap.congr_fun ρ.coassoc v
    have h4 := LinearMap.congr_fun σ.coassoc w
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h3 h4
    rw [h1, h2, h3, h4]
  counit := by
    refine TensorProduct.ext' fun v w => ?_
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, LinearMap.id_apply]
    have h1 : ∀ (x : V ⊗[k] A) (y : W ⊗[k] A), TensorProduct.rid k (V ⊗[k] W)
        ((Coalgebra.counit (R := k) (A := A)).lTensor (V ⊗[k] W) (mm k V W A (x ⊗ₜ y))) =
        TensorProduct.rid k V ((Coalgebra.counit (R := k) (A := A)).lTensor V x) ⊗ₜ
          TensorProduct.rid k W ((Coalgebra.counit (R := k) (A := A)).lTensor W y) := by
      refine ind₂ (fun x x' y h h' => ?_) (fun x y y' h h' => ?_) (fun v b w b' => ?_)
      · simp only [add_tmul, map_add, h, h']
      · simp only [tmul_add, map_add, h, h']
      · simp [smul_tmul', smul_smul, mul_comm]
    have h3 := LinearMap.congr_fun ρ.counit v
    have h4 := LinearMap.congr_fun σ.counit w
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply] at h3 h4
    rw [h1, h3, h4]

theorem tprod_coact (ρ : Comodule k A V) (σ : Comodule k A W) (v : V) (w : W) :
    (ρ.tprod σ).coact (v ⊗ₜ w) = mm k V W A (ρ.coact v ⊗ₜ σ.coact w) := rfl

/-- If `f(ab) = ∑ g(a) h(b)` then `f` acts on `v ⊗ w` as `∑ g(v) ⊗ h(w)`. -/
theorem ac_tprod (ρ : Comodule k A V) (σ : Comodule k A W) {ι : Type*} (S : Finset ι) (f : A →ₗ[k] k) (g h : ι → A →ₗ[k] k)
    (hf : ∀ a b, f (a * b) = ∑ z ∈ S, g z a * h z b) (v : V) (w : W) :
    (ρ.tprod σ).ac f (v ⊗ₜ w) = ∑ z ∈ S, ρ.ac (g z) v ⊗ₜ σ.ac (h z) w := by
  simp only [ac, LinearMap.comp_apply, tprod_coact, LinearEquiv.coe_toLinearMap]
  refine ind₂ (P := fun x y => TensorProduct.rid k (V ⊗[k] W) (f.lTensor (V ⊗[k] W) (mm k V W A (x ⊗ₜ y))) =
    ∑ z ∈ S, TensorProduct.rid k V ((g z).lTensor V x) ⊗ₜ TensorProduct.rid k W ((h z).lTensor W y))
    (fun x x' y h h' => ?_) (fun x y y' h h' => ?_) (fun v b w b' => ?_) (ρ.coact v) (σ.coact w)
  · simp only [add_tmul, map_add, h, h', Finset.sum_add_distrib]
  · simp only [tmul_add, map_add, h, h', Finset.sum_add_distrib]
  · simp only [mm_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, hf, Finset.sum_smul, smul_tmul_smul]

/-- The comodule for `B` obtained from a homomorphism `π : A → B`. -/
noncomputable def push (π : A →ₐc[k] B) (ρ : Comodule k A V) : Comodule k B V where
  coact := (π : A →ₗ[k] B).lTensor V ∘ₗ ρ.coact
  coassoc := by
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    have h1 : ∀ x : V ⊗[k] A, TensorProduct.assoc k V B B (((π : A →ₗ[k] B).lTensor V ∘ₗ ρ.coact).rTensor B ((π : A →ₗ[k] B).lTensor V x)) =
        (TensorProduct.map (π : A →ₗ[k] B) (π : A →ₗ[k] B)).lTensor V (TensorProduct.assoc k V A A (ρ.coact.rTensor A x)) := fun x => by
      induction x with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul v a =>
        simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply]
        generalize ρ.coact v = z
        induction z with
        | add x y hx hy => simp only [map_add, add_tmul, hx, hy]
        | tmul w b => simp
    have h2 : ∀ x : V ⊗[k] A, (Coalgebra.comul (R := k) (A := B)).lTensor V ((π : A →ₗ[k] B).lTensor V x) =
        (TensorProduct.map (π : A →ₗ[k] B) (π : A →ₗ[k] B)).lTensor V ((Coalgebra.comul (R := k) (A := A)).lTensor V x) := fun x => by
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp]
      congr 2
      exact (CoalgHomClass.map_comp_comul π).symm
    have h3 := LinearMap.congr_fun ρ.coassoc v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h3
    rw [h1, h2, h3]
  counit := by
    refine LinearMap.ext fun v => ?_
    have h3 := LinearMap.congr_fun ρ.counit v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h3 ⊢
    rw [← h3, ← LinearMap.comp_apply (LinearMap.lTensor V _), ← LinearMap.lTensor_comp]
    congr 3
    exact CoalgHomClass.counit_comp π

theorem push_coact (π : A →ₐc[k] B) (ρ : Comodule k A V) (v : V) : (ρ.push π).coact v = (π : A →ₗ[k] B).lTensor V (ρ.coact v) := rfl

theorem push_tprod (π : A →ₐc[k] B) (ρ : Comodule k A V) (σ : Comodule k A W) : (ρ.tprod σ).push π = (ρ.push π).tprod (σ.push π) := by
  refine ext' fun t => ?_
  induction t with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul v w => exact lTensor_mm (π : A →ₐ[k] B) _ _

theorem coeffL_push (π : A →ₐc[k] B) (ρ : Comodule k A V) (φ : Module.Dual k V) (v : V) : (ρ.push π).coeffL φ v = π (ρ.coeffL φ v) := by
  simp only [coeffL, LinearMap.comp_apply, push_coact]
  generalize ρ.coact v = z
  induction z with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul w a => simp

/-- A subcomodule for `A` is a subcomodule for `B`. -/
theorem push_coact_mem (π : A →ₐc[k] B) (ρ : Comodule k A V) {U : Submodule k V} {u : V}
    (h : ρ.coact u ∈ LinearMap.range (U.subtype.rTensor A)) : (ρ.push π).coact u ∈ LinearMap.range (U.subtype.rTensor B) := by
  obtain ⟨z, hz⟩ := h
  refine ⟨(π : A →ₗ[k] B).lTensor U z, ?_⟩
  rw [push_coact, ← hz, ← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]

theorem coeffL_eq_zero (ρ : Comodule k A V) {U : Submodule k V} {u : V} (h : ρ.coact u ∈ LinearMap.range (U.subtype.rTensor A))
    {φ : Module.Dual k V} (hφ : ∀ w ∈ U, φ w = 0) : ρ.coeffL φ u = 0 := by
  obtain ⟨z, hz⟩ := h
  simp only [coeffL, LinearMap.comp_apply, ← hz]
  clear hz
  induction z with
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | tmul w a => simp [hφ w w.2]

/-- The space of matrix coefficients. -/
theorem exists_coeff_space (ρ : Comodule k A V) [Module.Finite k V] : ∃ M : Submodule k A, Module.Finite k M ∧ ∀ φ v, ρ.coeffL φ v ∈ M := by
  let β : Module.Dual k V →ₗ[k] V →ₗ[k] A := LinearMap.mk₂ k (fun φ v => ρ.coeffL φ v)
    (fun φ ψ v => by simp [coeffL, LinearMap.rTensor_add]) (fun c φ v => by simp [coeffL, LinearMap.rTensor_smul])
    (fun φ v w => map_add _ _ _) (fun c φ v => map_smul _ _ _)
  exact ⟨LinearMap.range (TensorProduct.lift β), inferInstance, fun φ v => ⟨φ ⊗ₜ v, by rw [TensorProduct.lift.tmul]; rfl⟩⟩

end Comodule

end GroupScheme

end AlgebraicGeometry
