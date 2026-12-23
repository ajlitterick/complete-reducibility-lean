/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Cited.CitedIsogeny
import AlgGroups.RootData.ExceptionalCartanData
import AlgGroups.Structure.RootDatum.RootDatumBridge

/-!
# Semisimple groups with unimodular Cartan matrix are simply connected

Let `G = Spec A` be connected reductive with maximal torus `T = Spec (A ⧸ I)`, semisimple
(`IsSemisimpleGroup`: no nonzero character of `T` is orthogonal to every coroot) and of Dynkin type
`t` (`IsOfDynkinType`). If `det (t.cartanMatrix) = ±1` (types `G₂`, `F₄`, `E₈`), then `G` is simply
connected (`IsSimplyConnected`: the coroots span `Y(T)`).

Proof. Let `C` be the Cartan matrix of a base, `C i j = ⟨α_i, α_j^∨⟩`, invertible over `ℤ`.
* `X(T) = ℤΦ`: for `x ∈ X(T)` solve `a C = (⟨x, α_j^∨⟩)_j` over `ℤ`; then `x - ∑ a_i α_i` is
  orthogonal to every simple coroot, hence to every coroot, hence `0` by semisimplicity.
* `Y(T) = ℤΦ^∨`: for `y ∈ Y(T)` solve `C a = (y(α_i))_i`; then `y - ∑ a_j α_j^∨` vanishes on the
  simple roots, hence on `ℤΦ = X(T)`.

Semisimplicity cannot be dropped: `G₂ × 𝔾ₘ` has type `G₂` but its coroots do not span `Y(T)`.

Main results: `span_coroot_eq_top_of_isUnit_det` (abstract root data),
`isSimplyConnected_of_isUnit_det`, and the instances `isSimplyConnected_of_G2`, `_F4`, `_E8`.
-/

open RootPairing Matrix

universe u

namespace AlgebraicGeometry
namespace GroupScheme

section Abstract

variable {ι X : Type*} [Finite ι] [DecidableEq ι] [AddCommGroup X] {P : RootDatum ι X (X →+ ℤ)}

/-- **A semisimple root datum with unimodular Cartan matrix has `ℤΦ^∨ = Y`.** Here the pairing of
`P` is evaluation (`hpair`), and semisimplicity (`hss`) says that no nonzero `x ∈ X` is orthogonal
to every coroot. -/
theorem span_coroot_eq_top_of_isUnit_det
    (hpair : ∀ (x : X) (y : X →+ ℤ), P.toLinearMap x y = y x)
    (b : P.Base) (hdet : IsUnit b.cartanMatrix.det)
    (hss : ∀ x : X, (∀ i, P.coroot i x = 0) → x = 0) :
    Submodule.span ℤ (Set.range P.coroot) = ⊤ := by
  classical
  set C := b.cartanMatrix with hCdef
  have hC : ∀ i j : b.support, C i j = P.coroot j (P.root i) := by
    intro i j
    rw [hCdef, RootPairing.Base.cartanMatrix_eq_pairing]
    exact hpair _ _
  -- a character orthogonal to the simple coroots is trivial
  have hcor : ∀ x : X, (∀ j : b.support, P.coroot j x = 0) → x = 0 := by
    intro x hx
    refine hss x fun i => ?_
    suffices h : ∀ z ∈ Submodule.span ℤ (P.coroot '' b.support), z x = 0 from
      h _ (b.coroot_mem_span_int i)
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, hj, rfl⟩ := hz
      exact hx ⟨j, hj⟩
    | zero => rfl
    | add a c _ _ ha hc => simp [ha, hc]
    | smul n a _ ha => simp [ha]
  -- a cocharacter vanishing on the simple roots vanishes on every root
  have hroot : ∀ y : X →+ ℤ, (∀ j : b.support, y (P.root j) = 0) → ∀ i, y (P.root i) = 0 := by
    intro y hy i
    suffices h : ∀ z ∈ Submodule.span ℤ (P.root '' b.support), y z = 0 from
      h _ (b.root_mem_span_int i)
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, hj, rfl⟩ := hz
      exact hy ⟨j, hj⟩
    | zero => exact map_zero y
    | add a c _ _ ha hc => rw [map_add, ha, hc, add_zero]
    | smul n a _ ha => rw [map_zsmul, ha, smul_zero]
  have hinvl : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul C hdet
  have hinvr : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C hdet
  -- Step 1: every character is an integral combination of the simple roots
  have hX : ∀ x : X, ∃ a : b.support → ℤ, x = ∑ i, a i • P.root (i : ι) := by
    intro x
    let v : b.support → ℤ := fun j => P.coroot j x
    refine ⟨v ᵥ* C⁻¹, ?_⟩
    rw [← sub_eq_zero]
    refine hcor _ fun j => ?_
    have hv : ((v ᵥ* C⁻¹) ᵥ* C) j = v j := by
      rw [Matrix.vecMul_vecMul, hinvl, Matrix.vecMul_one]
    rw [map_sub, map_sum, sub_eq_zero]
    simp only [map_zsmul, smul_eq_mul]
    change v j = _
    rw [← hv]
    simp only [Matrix.vecMul, dotProduct, hC]
  rw [eq_top_iff]
  intro y _
  -- Step 2: solve `C a = (y(α_i))_i`
  let w : b.support → ℤ := fun i => y (P.root i)
  let a : b.support → ℤ := C⁻¹ *ᵥ w
  have ha : C *ᵥ a = w := by
    simp only [a, Matrix.mulVec_mulVec, hinvr, Matrix.one_mulVec]
  let q : X →+ ℤ := ∑ j : b.support, a j • P.coroot (j : ι)
  have hq : ∀ i : b.support, q (P.root i) = y (P.root i) := by
    intro i
    have := congrFun ha i
    simp only [Matrix.mulVec, dotProduct, hC, w] at this
    rw [← this]
    simp only [q, AddMonoidHom.finsetSum_apply, AddMonoidHom.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hyq : y = q := by
    have h0 := hroot (y - q) (fun j => by
      rw [AddMonoidHom.sub_apply, hq, sub_self])
    ext x
    obtain ⟨c, rfl⟩ := hX x
    have : (y - q) (∑ i, c i • P.root (i : ι)) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [map_zsmul, h0, smul_zero]
    rwa [AddMonoidHom.sub_apply, sub_eq_zero] at this
  rw [hyq]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

end Abstract

section Group

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)

/-- **A semisimple group of type `t` with `det (t.cartanMatrix) = ±1` is simply connected.**
(Semisimplicity is needed: `G₂ × 𝔾ₘ` has type `G₂` and is not simply connected.) -/
theorem isSimplyConnected_of_isUnit_det (hss : IsSemisimpleGroup I hred hT)
    {t : SimpleDynkinType} (ht : IsOfDynkinType I hred hT t) (hdet : IsUnit t.cartanMatrix.det) :
    IsSimplyConnected I hred hT := by
  classical
  have : Finite (rootSet I hT.isTorus) := finite_rootSet_subtype I hT
  obtain ⟨b, e, he⟩ := ht
  have hb : IsUnit b.cartanMatrix.det := by
    rw [← Matrix.det_submatrix_equiv_self e, he]; exact hdet
  exact span_coroot_eq_top_of_isUnit_det (fun _ _ => rfl) b (by convert hb) hss

namespace SimpleDynkinType

theorem isUnit_det_cartanMatrixG2 : IsUnit (SimpleDynkinType.G2.cartanMatrix).det := by
  show IsUnit (cartanMatrixG2).det
  refine Matrix.isUnit_det_of_left_inverse (B := !![2, 3; 1, 2]) ?_
  rw [cartanMatrixG2_eq]; decide

theorem isUnit_det_cartanMatrixF4 : IsUnit (SimpleDynkinType.F4.cartanMatrix).det := by
  show IsUnit (cartanMatrixF4).det
  refine Matrix.isUnit_det_of_left_inverse
    (B := !![2, 3, 4, 2; 3, 6, 8, 4; 2, 4, 6, 3; 1, 2, 3, 2]) ?_
  rw [cartanMatrixF4_eq]; decide +kernel

theorem isUnit_det_cartanMatrixE8 : IsUnit (SimpleDynkinType.E8.cartanMatrix).det := by
  show IsUnit (cartanMatrixE8).det
  refine Matrix.isUnit_det_of_left_inverse
    (B := !![4, 5, 7, 10, 8, 6, 4, 2; 5, 8, 10, 15, 12, 9, 6, 3; 7, 10, 14, 20, 16, 12, 8, 4;
      10, 15, 20, 30, 24, 18, 12, 6; 8, 12, 16, 24, 20, 15, 10, 5; 6, 9, 12, 18, 15, 12, 8, 4;
      4, 6, 8, 12, 10, 8, 6, 3; 2, 3, 4, 6, 5, 4, 3, 2]) ?_
  rw [cartanMatrixE8_eq]; decide +kernel

end SimpleDynkinType

/-- A semisimple group of type `G₂` is simply connected. -/
theorem isSimplyConnected_of_G2 (hss : IsSemisimpleGroup I hred hT)
    (ht : IsOfDynkinType I hred hT .G2) : IsSimplyConnected I hred hT :=
  isSimplyConnected_of_isUnit_det I hred hT hss ht SimpleDynkinType.isUnit_det_cartanMatrixG2

/-- A semisimple group of type `F₄` is simply connected. -/
theorem isSimplyConnected_of_F4 (hss : IsSemisimpleGroup I hred hT)
    (ht : IsOfDynkinType I hred hT .F4) : IsSimplyConnected I hred hT :=
  isSimplyConnected_of_isUnit_det I hred hT hss ht SimpleDynkinType.isUnit_det_cartanMatrixF4

/-- A semisimple group of type `E₈` is simply connected. -/
theorem isSimplyConnected_of_E8 (hss : IsSemisimpleGroup I hred hT)
    (ht : IsOfDynkinType I hred hT .E8) : IsSimplyConnected I hred hT :=
  isSimplyConnected_of_isUnit_det I hred hT hss ht SimpleDynkinType.isUnit_det_cartanMatrixE8

end Group

end GroupScheme
end AlgebraicGeometry
