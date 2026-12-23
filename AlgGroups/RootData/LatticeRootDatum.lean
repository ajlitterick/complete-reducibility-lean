/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.RootData.DynkinClassification
import AlgGroups.RootData.ReflectionParabolic
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.RootSystem.BaseExists

/-!
# The root datum of a lattice reflection datum

`LatticeReflectionDatum.toRootDatum` makes a reduced Mathlib `RootDatum` from a finite reduced `LatticeReflectionDatum W X` on a finite free
`ℤ`-module `X`, and `LatticeReflectionDatum.toRootDatumAut` maps `W` to its Weyl group.
-/

open Matrix
open scoped TensorProduct Matrix
open ReflectionParabolic

universe u

namespace AlgebraicGeometry
namespace GroupScheme

/-! ### From `LatticeReflectionDatum` to Mathlib `RootDatum` -/

section LatticeToRootDatum

/-- Linear equivalence between `X →+ ℤ` and `Module.Dual ℤ X`. -/
def addMonoidHomIntLinearEquiv (X : Type*) [AddCommGroup X] :
    (X →+ ℤ) ≃ₗ[ℤ] Module.Dual ℤ X where
  toFun y := y.toIntLinearMap
  invFun f := f.toAddMonoidHom
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The canonical evaluation pairing `X × (X →+ ℤ) → ℤ`. -/
def evalPerfPair (X : Type*) [AddCommGroup X] : X →ₗ[ℤ] (X →+ ℤ) →ₗ[ℤ] ℤ :=
  (Module.Dual.eval ℤ X).compl₁₂ (LinearEquiv.refl ℤ X) (addMonoidHomIntLinearEquiv X)

@[simp]
lemma evalPerfPair_apply {X : Type*} [AddCommGroup X] (x : X) (y : X →+ ℤ) :
    evalPerfPair X x y = y x := rfl

instance isPerfPair_evalPerfPair (X : Type*) [AddCommGroup X]
    [Module.Finite ℤ X] [Module.Free ℤ X] : (evalPerfPair X).IsPerfPair := by
  unfold evalPerfPair
  infer_instance

section BuildRootDatum

variable {W X : Type*} [Group W] [Finite W] [AddCommGroup X] [DistribMulAction W X]
  [Module.Finite ℤ X] [Module.Free ℤ X]

/-- A strictly positive-definite `W`-invariant symmetric bilinear form on a finite free `ℤ`-module
`X` with an action of a finite group `W`. -/
private noncomputable def invPosDefForm (W : Type*) [Group W] [Finite W]
    {X : Type*} [AddCommGroup X] [DistribMulAction W X]
    [Module.Finite ℤ X] [Module.Free ℤ X] (x x' : X) : ℤ :=
  letI : Fintype W := Fintype.ofFinite W
  let b := Module.Free.chooseBasis ℤ X
  ∑ w : W, ∑ i, b.repr (w • x) i * b.repr (w • x') i

private lemma invPosDefForm_comm (x x' : X) :
    invPosDefForm W x x' = invPosDefForm W x' x := by
  classical
  simp only [invPosDefForm, mul_comm]

private lemma invPosDefForm_add_left (x₁ x₂ x' : X) :
    invPosDefForm W (x₁ + x₂) x' = invPosDefForm W x₁ x' + invPosDefForm W x₂ x' := by
  classical
  simp only [invPosDefForm, smul_add, map_add, add_apply, add_mul, Finset.sum_add_distrib]

private lemma invPosDefForm_zsmul_left (n : ℤ) (x x' : X) :
    invPosDefForm W (n • x) x' = n * invPosDefForm W x x' := by
  classical
  simp only [invPosDefForm, smul_comm _ n, map_zsmul, smul_apply, smul_eq_mul,
    mul_assoc, Finset.mul_sum]

private lemma invPosDefForm_sub_left (x₁ x₂ x' : X) :
    invPosDefForm W (x₁ - x₂) x' = invPosDefForm W x₁ x' - invPosDefForm W x₂ x' := by
  rw [sub_eq_add_neg, invPosDefForm_add_left, ← neg_one_zsmul, invPosDefForm_zsmul_left]
  ring

private lemma invPosDefForm_smul (w₀ : W) (x x' : X) :
    invPosDefForm W (w₀ • x) (w₀ • x') = invPosDefForm W x x' := by
  classical
  let : Fintype W := Fintype.ofFinite W
  simp only [invPosDefForm, ← mul_smul]
  exact Fintype.sum_equiv (Equiv.mulRight w₀) _ _ fun _ => rfl

private lemma invPosDefForm_self_nonneg (x : X) : 0 ≤ invPosDefForm W x x := by
  classical
  let : Fintype W := Fintype.ofFinite W
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private lemma invPosDefForm_self_pos {x : X} (hx : x ≠ 0) : 0 < invPosDefForm W x x := by
  classical
  let : Fintype W := Fintype.ofFinite W
  let b := Module.Free.chooseBasis ℤ X
  have hne : b.repr x ≠ 0 := fun h => hx (b.repr.injective (h.trans (map_zero _).symm))
  obtain ⟨i₀, hi₀⟩ : ∃ i, b.repr x i ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (Finsupp.ext hall)
  refine Finset.sum_pos' (fun w _ => Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    ⟨1, Finset.mem_univ _, Finset.sum_pos' (fun i _ => mul_self_nonneg _)
      ⟨i₀, Finset.mem_univ _, by rw [one_smul]; exact mul_self_pos.mpr hi₀⟩⟩

private lemma invPosDefForm_self_eq_zero_iff (x : X) :
    invPosDefForm W x x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    linarith [invPosDefForm_self_pos (W := W) hx]
  · rintro rfl
    have := invPosDefForm_zsmul_left (W := W) 0 (0 : X) (0 : X)
    simpa using this

private lemma coroot_mul_invPosDefForm (D : LatticeReflectionDatum W X)
    {α : X} (hα : α ∈ D.Φ) (x : X) :
    D.coroot α x * invPosDefForm W α α = 2 * invPosDefForm W x α := by
  have h1 : invPosDefForm W (D.s α • x) α = -invPosDefForm W x α := by
    have h2 := invPosDefForm_smul (W := W) (D.s α) x (D.s α • α)
    rw [D.s_smul_s_smul hα, D.s_smul_self hα] at h2
    rw [h2, invPosDefForm_comm, ← neg_one_zsmul, invPosDefForm_zsmul_left, invPosDefForm_comm]
    ring
  rw [D.s_smul hα, invPosDefForm_sub_left, invPosDefForm_zsmul_left] at h1
  linarith

/-- For any `LatticeReflectionDatum` on a finite free `ℤ`-module `X`, the coroots transform
equivariantly under `W`: `a_{w • β}(x) = a_β(w⁻¹ • x)`. -/
lemma _root_.ReflectionParabolic.LatticeReflectionDatum.coroot_smul_eq (D : LatticeReflectionDatum W X)
    (w : W) {β : X} (hβ : β ∈ D.Φ) (x : X) :
    D.coroot (w • β) x = D.coroot β (w⁻¹ • x) := by
  have hβ0 : β ≠ 0 := fun h => D.zero_notMem (h ▸ hβ)
  have hpos : invPosDefForm W β β ≠ 0 := ne_of_gt (invPosDefForm_self_pos (W := W) hβ0)
  have h1 := coroot_mul_invPosDefForm D (D.smul_mem w hβ) x
  have h2 := coroot_mul_invPosDefForm D hβ (w⁻¹ • x)
  have hlen : invPosDefForm W (w • β) (w • β) = invPosDefForm W β β :=
    invPosDefForm_smul w β β
  have hpair : invPosDefForm W x (w • β) = invPosDefForm W (w⁻¹ • x) β := by
    have := invPosDefForm_smul w⁻¹ x (w • β)
    rw [inv_smul_smul] at this
    exact this.symm
  rw [hlen, hpair] at h1
  exact mul_right_cancel₀ hpos (h1.trans h2.symm)

/-- The map `α ↦ D.coroot α` is injective on `D.Φ`. -/
lemma _root_.ReflectionParabolic.LatticeReflectionDatum.coroot_injOn (D : LatticeReflectionDatum W X) :
    Set.InjOn D.coroot D.Φ := by
  intro α hα β hβ hab
  have hαβ : D.coroot α β = 2 := by rw [hab]; exact D.coroot_self hβ
  have hβα : D.coroot β α = 2 := by rw [← hab]; exact D.coroot_self hα
  have h1 := coroot_mul_invPosDefForm D hα β
  have h2 := coroot_mul_invPosDefForm D hβ α
  rw [hαβ] at h1
  rw [hβα] at h2
  have hdiff : invPosDefForm W (α - β) (α - β) = 0 := by
    rw [invPosDefForm_sub_left, invPosDefForm_comm α (α - β), invPosDefForm_sub_left,
      invPosDefForm_comm β (α - β), invPosDefForm_sub_left, invPosDefForm_comm β α]
    rw [invPosDefForm_comm β α] at h1
    linarith
  exact sub_eq_zero.mp ((invPosDefForm_self_eq_zero_iff (W := W) _).mp hdiff)

/-- Coreflection identity for `LatticeReflectionDatum`. -/
lemma _root_.ReflectionParabolic.LatticeReflectionDatum.coroot_s_smul (D : LatticeReflectionDatum W X)
    {α β : X} (hα : α ∈ D.Φ) (hβ : β ∈ D.Φ) :
    D.coroot (D.s α • β) = D.coroot β - D.coroot β α • D.coroot α := by
  ext x
  change D.coroot (D.s α • β) x = D.coroot β x - D.coroot β α * D.coroot α x
  rw [D.coroot_smul_eq (D.s α) hβ x, D.s_inv_smul hα, D.s_smul hα, map_sub, map_zsmul,
    smul_eq_mul]
  ring

/-- Construct a Mathlib `RootDatum` (`RootPairing D.Φ ℤ X (X →+ ℤ)`) from a
`LatticeReflectionDatum W X` on a finite free `ℤ`-module `X` with finite `W`. -/
noncomputable def _root_.ReflectionParabolic.LatticeReflectionDatum.toRootDatum (D : LatticeReflectionDatum W X) :
    RootDatum D.Φ X (X →+ ℤ) where
  toLinearMap := evalPerfPair X
  isPerfPair_toLinearMap := inferInstance
  root := ⟨Subtype.val, Subtype.val_injective⟩
  coroot := ⟨fun α => D.coroot α.1, fun α β h => Subtype.ext (D.coroot_injOn α.2 β.2 h)⟩
  root_coroot_two α := D.coroot_self α.2
  reflectionPerm α :=
    { toFun := fun β => ⟨D.s α.1 • β.1, D.smul_mem _ β.2⟩
      invFun := fun β => ⟨D.s α.1 • β.1, D.smul_mem _ β.2⟩
      left_inv := fun β => Subtype.ext (D.s_smul_s_smul α.2 β.1)
      right_inv := fun β => Subtype.ext (D.s_smul_s_smul α.2 β.1) }
  reflectionPerm_root α β := (D.s_smul α.2 β.1).symm
  reflectionPerm_coroot α β := (D.coroot_s_smul α.2 β.2).symm

@[simp]
lemma _root_.ReflectionParabolic.LatticeReflectionDatum.toRootDatum_root (D : LatticeReflectionDatum W X) (α : D.Φ) :
    D.toRootDatum.root α = α.1 := rfl

@[simp]
lemma _root_.ReflectionParabolic.LatticeReflectionDatum.toRootDatum_coroot (D : LatticeReflectionDatum W X) (α : D.Φ) :
    D.toRootDatum.coroot α = D.coroot α.1 := rfl

@[simp]
lemma _root_.ReflectionParabolic.LatticeReflectionDatum.toRootDatum_pairing (D : LatticeReflectionDatum W X) (α β : D.Φ) :
    D.toRootDatum.pairing α β = D.coroot β.1 α.1 := rfl

lemma _root_.ReflectionParabolic.LatticeReflectionDatum.isReduced_toRootDatum (D : LatticeReflectionDatum W X)
    (hred : ∀ α ∈ D.Φ, ∀ β ∈ D.Φ, ∀ m n : ℤ, m ≠ 0 → m • β = n • α → β = α ∨ β = -α) :
    D.toRootDatum.IsReduced := by
  constructor
  intro α β hnot
  rw [LinearIndependent.pair_iff] at hnot
  push Not at hnot
  obtain ⟨s, t, hst, hne⟩ := hnot
  change s • α.1 + t • β.1 = 0 at hst
  have hs0 : s ≠ 0 ∨ t ≠ 0 := by tauto
  change α.1 = β.1 ∨ α.1 = -β.1
  rcases hs0 with hs | ht
  · have heq : s • α.1 = (-t) • β.1 := by
      rw [neg_smul, eq_neg_iff_add_eq_zero]; exact hst
    exact hred β.1 β.2 α.1 α.2 s (-t) hs heq
  · have heq : t • β.1 = (-s) • α.1 := by
      rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm]; exact hst
    rcases hred α.1 α.2 β.1 β.2 t (-s) ht heq with h | h
    · exact Or.inl h.symm
    · exact Or.inr (by rw [h, neg_neg])

/-- The canonical group homomorphism `W →* Aut D.toRootDatum`, induced by the action of `W`
on `X`, `X →+ ℤ`, and `D.Φ`. -/
noncomputable def _root_.ReflectionParabolic.LatticeReflectionDatum.toRootDatumAut (D : LatticeReflectionDatum W X) :
    W →* RootPairing.Aut D.toRootDatum where
  toFun w :=
    { weightMap :=
        { toFun := fun x => w • x
          map_add' := fun x y => smul_add w x y
          map_smul' := fun r x => smul_comm w r x }
      coweightMap :=
        { toFun := fun y => y.comp (DistribSMul.toAddMonoidHom X w)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      indexEquiv :=
        { toFun := fun α => ⟨w • α.1, D.smul_mem w α.2⟩
          invFun := fun α => ⟨w⁻¹ • α.1, D.smul_mem w⁻¹ α.2⟩
          left_inv := fun α => Subtype.ext (inv_smul_smul w α.1)
          right_inv := fun α => Subtype.ext (smul_inv_smul w α.1) }
      weight_coweight_transpose := by
        ext y x; rfl
      root_weightMap := funext fun _ => rfl
      coroot_coweightMap := funext fun α => AddMonoidHom.ext fun x => by
        change D.coroot α.1 (w • x) = D.coroot (w⁻¹ • α.1) x
        rw [D.coroot_smul_eq w⁻¹ α.2 x, inv_inv]
      bijective_weightMap := Function.bijective_iff_has_inverse.mpr
        ⟨fun x => w⁻¹ • x, fun x => inv_smul_smul w x, fun x => smul_inv_smul w x⟩
      bijective_coweightMap := Function.bijective_iff_has_inverse.mpr
        ⟨fun y => y.comp (DistribSMul.toAddMonoidHom X w⁻¹),
         fun y => AddMonoidHom.ext fun x => by change y (w • w⁻¹ • x) = y x; rw [smul_inv_smul],
         fun y => AddMonoidHom.ext fun x => by change y (w⁻¹ • w • x) = y x; rw [inv_smul_smul]⟩ }
  map_one' := by
    apply RootPairing.Equiv.ext
    · ext x; exact one_smul W x
    · ext y x; change y ((1 : W) • x) = y x; rw [one_smul]
    · ext α; exact one_smul W α.1
  map_mul' w₁ w₂ := by
    apply RootPairing.Equiv.ext
    · ext x; exact mul_smul w₁ w₂ x
    · ext y x; change y ((w₁ * w₂) • x) = y (w₁ • w₂ • x); rw [mul_smul]
    · ext α; exact mul_smul w₁ w₂ α.1

lemma _root_.ReflectionParabolic.LatticeReflectionDatum.toRootDatumAut_s (D : LatticeReflectionDatum W X) (α : D.Φ) :
    D.toRootDatumAut (D.s α.1) = RootPairing.Equiv.reflection D.toRootDatum α := by
  apply RootPairing.Equiv.ext
  · ext x; exact D.s_smul α.2 x
  · ext y x
    change y (D.s α.1 • x) = y x - y α.1 * D.coroot α.1 x
    rw [D.s_smul α.2, map_sub, map_zsmul, smul_eq_mul, mul_comm]
  · ext β; rfl

lemma _root_.ReflectionParabolic.LatticeReflectionDatum.toRootDatumAut_injective (D : LatticeReflectionDatum W X)
    [FaithfulSMul W X] : Function.Injective D.toRootDatumAut := by
  intro w₁ w₂ h
  apply eq_of_smul_eq_smul (α := X)
  intro x
  exact congrArg (fun e : RootPairing.Aut D.toRootDatum => e.weightMap x) h

lemma _root_.ReflectionParabolic.LatticeReflectionDatum.range_toRootDatumAut (D : LatticeReflectionDatum W X)
    (hgen : Subgroup.closure (D.s '' D.Φ) = ⊤) :
    D.toRootDatumAut.range = D.toRootDatum.weylGroup := by
  have htop : D.toRootDatumAut.range =
      (Subgroup.closure (D.s '' D.Φ)).map D.toRootDatumAut := by
    rw [hgen, ← MonoidHom.range_eq_map]
  rw [htop, MonoidHom.map_closure, RootPairing.weylGroup]
  congr 1
  ext e
  constructor
  · rintro ⟨_, ⟨α, hα, rfl⟩, rfl⟩
    exact ⟨⟨α, hα⟩, (D.toRootDatumAut_s ⟨α, hα⟩).symm⟩
  · rintro ⟨α, rfl⟩
    exact ⟨D.s α.1, ⟨α.1, α.2, rfl⟩, D.toRootDatumAut_s α⟩

end BuildRootDatum


end LatticeToRootDatum

end GroupScheme

end AlgebraicGeometry
