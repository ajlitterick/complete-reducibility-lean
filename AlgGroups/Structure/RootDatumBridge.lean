import AlgGroups.RootData.DynkinClassification
import AlgGroups.Structure.LeviParabolic
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.RootSystem.BaseExists

/-!
# Bridging Reductive Algebraic Groups to Mathlib `RootDatum` and the Dynkin Classification

This file connects the structure theory of connected reductive groups (`weylRootDatum`,
`CharLattice`, `CocharLattice`, `WeylGroup`) with Mathlib's `RootDatum` (`RootPairing ι ℤ X Y`)
and the classification of indecomposable finite-type Cartan matrices proved in
`DynkinClassification.lean`.

## Main definitions & results

1. **Lattice reflection datum to Mathlib `RootDatum`**:
   * `evalPerfPair`: canonical perfect pairing `X →ₗ[ℤ] (X →+ ℤ) →ₗ[ℤ] ℤ` for finite free `X`.
   * `LatticeReflectionDatum.toRootDatum`: constructs a reduced crystallographic Mathlib
     `RootDatum D.Φ X (X →+ ℤ)` from any finite reduced `LatticeReflectionDatum W X` on a
     finite free `ℤ`-module `X`.
   * `reductiveRootDatum`: the Mathlib `RootDatum` of a connected reductive group `G = Spec A`
     with maximal torus `T = Spec (A ⧸ I)`.
   * `LatticeReflectionDatum.toRootDatumAut`, `weylGroupEquivRootDatum`: the Weyl group `W(G, T)` maps
     isomorphically onto `(reductiveRootDatum I hred hT).weylGroup`, compatibly with the actions
     on `X(T)` and `Y(T)`.

2. **Bases and Cartan matrices for any finite reduced `RootDatum`**:
   * `exists_regular_covector_of_free`: every finite `RootDatum` on a finite-rank free lattice has a
     regular covector `f : X →+ ℤ`.
   * `nonempty_base_of_rootDatum`: every finite reduced `RootDatum` over `ℤ` admits a
     `RootPairing.Base` (without requiring `[P.IsRootSystem]` or field coefficients).
   * `isFiniteCartan_cartanMatrix_of_rootDatum`: `b.cartanMatrix.IsFiniteCartan`.

3. **Irreducible components, highest root/coroot, and connection index**:
   * `cartanSetoid`, `Component`, `compSupport`, `compCartan`, `compDynkinType`: decomposes the
     Dynkin diagram of `b` into connected components, each classified by a unique canonical
     `SimpleDynkinType`.
   * `compOfRoot`, `compRoots`: every root lies in a unique irreducible component.
   * `highestRootOfComp`: the unique root of maximal height in a component `C`; proved dominant,
     strictly positive on `compSupport b C`, of maximal root length, dominating every root in `C`
     coordinatewise, with root and coroot coordinates literally equal to `t.highestRootCoeff` and
     `t.highestCorootCoeff` (via `SimpleDynkinType.eq_highestCorootCoeff_of_dominant`).
   * `natCard_weightQuot_eq_natAbs_det`, `card_torsion_rootQuot_dvd_det`,
     `card_rootQuot_dvd_det_of_finite`: the fundamental group `P(Φ) ⧸ ℤΦ` has order `|det C_Φ|`,
     and `Tors(X ⧸ ℤΦ)` (hence all of `X ⧸ ℤΦ` when finite) embeds into `P(Φ) ⧸ ℤΦ`, so its order
     divides `|det C_Φ|`.

4. **Intrinsic prime predicates and agreement with Dynkin tables**:
   * `IsClosedSubsystem`: symmetric subset of roots closed under root addition.
   * `IsBadPrimeRootDatum`, `IsGoodCharRootDatum`, `IsVeryGoodCharRootDatum`,
     `IsTorsionPrimeRootSystem`, `IsTorsionPrimeRootDatum`: intrinsic predicates via highest
     root/coroot coefficients and torsion of `Y ⧸ ℤΦ^∨`.
   * Equivalence with `SimpleDynkinType.{IsBadPrime, IsGoodChar, IsVeryGoodChar, IsTorsionPrime}`
     on every irreducible component.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix
open scoped TensorProduct Matrix MonoidalCategory
open ReflectionParabolic

universe u

namespace AlgebraicGeometry
namespace GroupScheme

/-! ### Part 1: From `LatticeReflectionDatum` to Mathlib `RootDatum` -/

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
  letI : Fintype W := Fintype.ofFinite W
  simp only [invPosDefForm, ← mul_smul]
  exact Fintype.sum_equiv (Equiv.mulRight w₀) _ _ fun _ => rfl

private lemma invPosDefForm_self_nonneg (x : X) : 0 ≤ invPosDefForm W x x := by
  classical
  letI : Fintype W := Fintype.ofFinite W
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private lemma invPosDefForm_self_pos {x : X} (hx : x ≠ 0) : 0 < invPosDefForm W x x := by
  classical
  letI : Fintype W := Fintype.ofFinite W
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

/-! ### Specialization to a connected reductive group `(G, T)` -/

section ReductiveGroupRootDatum

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]

omit [IsDomain A] in
lemma moduleFinite_charLattice (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))) :
    Module.Finite ℤ (CharLattice k I) := by
  obtain ⟨r, ⟨e⟩⟩ := exists_charLattice_addEquiv I hT
  exact Module.Finite.equiv e.symm.toIntLinearEquiv

lemma moduleFinite_cocharLattice (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))) :
    Module.Finite ℤ (CocharLattice k I) := by
  haveI : Module.Finite ℤ (CharLattice k I) := moduleFinite_charLattice I hT
  haveI : Module.Free ℤ (CharLattice k I) := free_charLattice I hT
  exact Module.Finite.equiv (addMonoidHomIntLinearEquiv (CharLattice k I)).symm

lemma faithfulSMul_weylGroup_charLattice (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))) :
    FaithfulSMul (WeylGroup k I) (CharLattice k I) := by
  haveI : FaithfulSMul (WeylGroup k I) (CocharLattice k I) :=
    faithfulSMul_weylGroup_cocharLattice I hT
  constructor
  intro w₁ w₂ h
  apply eq_of_smul_eq_smul (α := CocharLattice k I)
  intro y
  refine AddMonoidHom.ext fun (x : CharLattice k I) => ?_
  change y (w₁⁻¹ • x) = y (w₂⁻¹ • x)
  have hinv : w₁⁻¹ • x = w₂⁻¹ • x := by
    have h1 : w₁ • (w₂⁻¹ • x) = x := by
      have := h (w₂⁻¹ • x)
      rwa [smul_inv_smul] at this
    have h2 := congrArg (w₁⁻¹ • ·) h1
    simpa [inv_smul_smul] using h2.symm
  rw [hinv]

variable (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)

/-- **The Mathlib `RootDatum` of a connected reductive group `G = Spec A` with maximal torus
`T = Spec (A ⧸ I)`.** Its character lattice is `CharLattice k I`, its cocharacter lattice is
`CocharLattice k I`, its roots are `rootSet I hT.isTorus`, and its coroots are the coroots
from `weylRootDatum I hred hT`. -/
noncomputable def reductiveRootDatum :
    RootDatum (rootSet I hT.isTorus) (CharLattice k I) (CocharLattice k I) :=
  letI : Finite (WeylGroup k I) := finite_weylGroup I hT.isTorus
  letI : Module.Finite ℤ (CharLattice k I) := moduleFinite_charLattice I hT.isTorus
  letI : Module.Free ℤ (CharLattice k I) := free_charLattice I hT.isTorus
  (weylRootDatum I hred hT).toRootDatum

lemma finite_rootSet_subtype : Finite (rootSet I hT.isTorus) :=
  (finite_rootSet I hT.isTorus).to_subtype

lemma isReduced_reductiveRootDatum : (reductiveRootDatum I hred hT).IsReduced := by
  letI : Finite (WeylGroup k I) := finite_weylGroup I hT.isTorus
  letI : Module.Finite ℤ (CharLattice k I) := moduleFinite_charLattice I hT.isTorus
  letI : Module.Free ℤ (CharLattice k I) := free_charLattice I hT.isTorus
  exact (weylRootDatum I hred hT).isReduced_toRootDatum fun α hα β hβ m n hm hmn =>
    eq_or_eq_neg_of_mem_rootSet_of_zsmul_eq' I hred hT hα hβ hm hmn

lemma isCrystallographic_reductiveRootDatum :
    (reductiveRootDatum I hred hT).IsCrystallographic := inferInstance

/-- The Weyl group `W(G, T)` is canonically isomorphic to the Mathlib Weyl group of
`reductiveRootDatum I hred hT`. -/
noncomputable def weylGroupEquivRootDatum :
    WeylGroup k I ≃* (reductiveRootDatum I hred hT).weylGroup := by
  letI : Finite (WeylGroup k I) := finite_weylGroup I hT.isTorus
  letI : Module.Finite ℤ (CharLattice k I) := moduleFinite_charLattice I hT.isTorus
  letI : Module.Free ℤ (CharLattice k I) := free_charLattice I hT.isTorus
  letI : FaithfulSMul (WeylGroup k I) (CharLattice k I) :=
    faithfulSMul_weylGroup_charLattice I hT.isTorus
  have hgen : Subgroup.closure ((weylRootDatum I hred hT).s '' (weylRootDatum I hred hT).Φ) = ⊤ := by
    obtain ⟨y, hy⟩ := exists_isRegularCochar I hT.isTorus
    rw [eq_top_iff, ← closure_weyl_simple_reflections_eq_top I hred hT hy]
    exact Subgroup.closure_mono (Set.image_mono LatticeReflectionDatum.simple_subset)
  let φ := (weylRootDatum I hred hT).toRootDatumAut
  have hrange : φ.range = (reductiveRootDatum I hred hT).weylGroup :=
    (weylRootDatum I hred hT).range_toRootDatumAut hgen
  let e1 : WeylGroup k I ≃* φ.range :=
    MulEquiv.ofBijective φ.rangeRestrict
      ⟨fun a b h => (weylRootDatum I hred hT).toRootDatumAut_injective (congrArg Subtype.val h),
       φ.rangeRestrict_surjective⟩
  exact e1.trans (MulEquiv.subgroupCongr hrange)

lemma weylGroupEquivRootDatum_coe (w : WeylGroup k I) :
    letI : Finite (WeylGroup k I) := finite_weylGroup I hT.isTorus
    letI : Module.Finite ℤ (CharLattice k I) := moduleFinite_charLattice I hT.isTorus
    letI : Module.Free ℤ (CharLattice k I) := free_charLattice I hT.isTorus
    (weylGroupEquivRootDatum I hred hT w : RootPairing.Aut (reductiveRootDatum I hred hT)) =
      (weylRootDatum I hred hT).toRootDatumAut w := rfl

@[simp]
lemma weylGroupEquivRootDatum_weightMap (w : WeylGroup k I) (x : CharLattice k I) :
    (weylGroupEquivRootDatum I hred hT w : RootPairing.Aut (reductiveRootDatum I hred hT)).weightMap x =
      w • x := rfl

lemma weylGroupEquivRootDatum_coweightMap (w : WeylGroup k I) (y : CocharLattice k I) :
    (weylGroupEquivRootDatum I hred hT w : RootPairing.Aut (reductiveRootDatum I hred hT)).coweightMap y =
      w⁻¹ • y := by
  ext x
  change y (w • x) = y ((w⁻¹)⁻¹ • x)
  rw [inv_inv]

lemma weylGroupEquivRootDatum_s (α : rootSet I hT.isTorus) :
    (weylGroupEquivRootDatum I hred hT ((weylRootDatum I hred hT).s α.1) :
        RootPairing.Aut (reductiveRootDatum I hred hT)) =
      RootPairing.Equiv.reflection (reductiveRootDatum I hred hT) α := by
  letI : Finite (WeylGroup k I) := finite_weylGroup I hT.isTorus
  letI : Module.Finite ℤ (CharLattice k I) := moduleFinite_charLattice I hT.isTorus
  letI : Module.Free ℤ (CharLattice k I) := free_charLattice I hT.isTorus
  exact (weylRootDatum I hred hT).toRootDatumAut_s α

end ReductiveGroupRootDatum

end LatticeToRootDatum

/-! ### Part 2: Bases and Cartan matrices for any finite reduced `RootDatum` over `ℤ` -/

section RootDatumBases

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- Every finite family of nonzero vectors in a finite-rank free `ℤ`-module `X` admits a linear
functional `f : X →+ ℤ` vanishing on none of them. -/
lemma exists_regular_covector_of_free {ι X : Type*} [Finite ι] [AddCommGroup X]
    [Module.Finite ℤ X] [Module.Free ℤ X] (v : ι → X) (hv : ∀ i, v i ≠ 0) :
    ∃ f : X →+ ℤ, ∀ i, f (v i) ≠ 0 := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  let b := Module.Free.chooseBasis ℤ X
  let κ := Module.Free.ChooseBasisIndex ℤ X
  letI : Fintype κ := inferInstance
  let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  let r := Fintype.card κ
  let M : ℤ := 1 + ∑ i : ι, ∑ j : Fin r, |b.repr (v i) (e j)|
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ i : ι, ∑ j : Fin r, |b.repr (v i) (e j)| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    omega
  have hM_gt : ∀ (i : ι) (j : Fin r), |b.repr (v i) (e j)| < M := fun i j => by
    have h1 : |b.repr (v i) (e j)| ≤ ∑ j' : Fin r, |b.repr (v i) (e j')| :=
      Finset.single_le_sum (f := fun j' : Fin r => |b.repr (v i) (e j')|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h2 : (∑ j' : Fin r, |b.repr (v i) (e j')|) ≤
        ∑ i' : ι, ∑ j' : Fin r, |b.repr (v i') (e j')| :=
      Finset.single_le_sum (f := fun i' : ι => ∑ j' : Fin r, |b.repr (v i') (e j')|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    omega
  let f : X →+ ℤ :=
    { toFun := fun x => ∑ j : Fin r, b.repr x (e j) * M ^ j.val
      map_zero' := by simp
      map_add' := fun x y => by simp [add_mul, Finset.sum_add_distrib] }
  refine ⟨f, fun i => ?_⟩
  have hne : ∃ j : Fin r, b.repr (v i) (e j) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv i
    apply b.repr.injective
    ext k
    simpa [e.apply_symm_apply] using hall (e.symm k)
  let S : Finset (Fin r) := Finset.univ.filter fun j => b.repr (v i) (e j) ≠ 0
  have hSne : S.Nonempty := by
    obtain ⟨j, hj⟩ := hne
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let jmax := S.max' hSne
  have hjmax_mem : jmax ∈ S := Finset.max'_mem S hSne
  have hjmax_ne : b.repr (v i) (e jmax) ≠ 0 := (Finset.mem_filter.mp hjmax_mem).2
  have hhi : ∀ j : Fin r, jmax.val < j.val → b.repr (v i) (e j) = 0 := by
    intro j hj
    by_contra hne'
    have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩
    have hle : j ≤ jmax := Finset.le_max' S j hmem
    exact not_lt_of_ge hle hj
  -- Split `f (v i)` at `jmax`: `|∑_{j < jmax} c_j M^j| < M^{jmax} ≤ |c_{jmax} M^{jmax}|`.
  have hbound : |∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < jmax.val),
      b.repr (v i) (e j) * M ^ j.val| < M ^ jmax.val := by
    have hsum_le : |∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < jmax.val),
        b.repr (v i) (e j) * M ^ j.val| ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < jmax.val),
          (M - 1) * M ^ j.val := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, abs_pow, abs_of_pos hM_pos]
      have hcj : |b.repr (v i) (e j)| ≤ M - 1 := by linarith [hM_gt i j]
      exact mul_le_mul_of_nonneg_right hcj (pow_nonneg (le_of_lt hM_pos) _)
    have hgeom : ∀ k : ℕ, ∑ m ∈ Finset.range k, (M - 1) * M ^ m = M ^ k - 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; ring
    have hinj : ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < jmax.val),
        (M - 1) * M ^ j.val = ∑ m ∈ Finset.range jmax.val, (M - 1) * M ^ m := by
      refine Finset.sum_bij (fun j _ => j.val)
        (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
        (fun j₁ _ j₂ _ h => Fin.ext h)
        (fun m hm => ⟨⟨m, lt_trans (Finset.mem_range.mp hm) jmax.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [hinj, hgeom] at hsum_le
    omega
  have hsplit : f (v i) = b.repr (v i) (e jmax) * M ^ jmax.val +
      ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < jmax.val),
        b.repr (v i) (e j) * M ^ j.val := by
    change ∑ j : Fin r, b.repr (v i) (e j) * M ^ j.val = _
    rw [← Finset.sum_subset (s₁ := insert jmax (Finset.univ.filter fun j : Fin r => j.val < jmax.val))
      (Finset.subset_univ _)]
    · rw [Finset.sum_insert (by simp)]
    · intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
        not_lt] at hj
      have hgt : jmax.val < j.val := lt_of_le_of_ne hj.2 fun h => hj.1 (Fin.ext h.symm)
      rw [hhi j hgt, zero_mul]
  intro hf0
  rw [hsplit] at hf0
  have heq : |b.repr (v i) (e jmax) * M ^ jmax.val| =
      |∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < jmax.val),
        b.repr (v i) (e j) * M ^ j.val| := by
    rw [eq_neg_of_add_eq_zero_left hf0, abs_neg]
  rw [abs_mul, abs_pow, abs_of_pos hM_pos] at heq
  have hge1 : 1 ≤ |b.repr (v i) (e jmax)| := Int.one_le_abs hjmax_ne
  have hge : M ^ jmax.val ≤ |b.repr (v i) (e jmax)| * M ^ jmax.val :=
    le_mul_of_one_le_left (pow_nonneg (le_of_lt hM_pos) _) hge1
  linarith

/-- Helper: direct `ℤ`-proof of `baseOf P.root f ⊆ baseOf P.coroot g` using
`P.corootForm_self_smul_root`: `l i • α_i = l j • α_j + l k • α_k`! -/
private lemma baseOf_root_subset_baseOf_coroot_datum [Finite ι]
    (P : RootDatum ι X Y) [P.IsReduced]
    (f : X →+ ℤ) (hf : ∀ i, f (P.root i) ≠ 0)
    (g : Y →+ ℤ) (hfg : ∀ i, 0 < f (P.root i) ↔ 0 < g (P.coroot i)) :
    IsAddIndecomposable.baseOf P.root f ⊆ IsAddIndecomposable.baseOf P.coroot g := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  letI : Module.IsReflexive ℤ X := .of_isPerfPair P.toLinearMap
  letI : Module.IsReflexive ℤ Y := .of_isPerfPair P.flip.toLinearMap
  let s := IsAddIndecomposable.baseOf P.root f
  have hli : LinearIndepOn ℤ P.root s := P.linearIndepOn_root_baseOf' (S := ℤ) f.toIntLinearMap hf
  intro i hi
  refine ⟨(hfg i).mp hi.1, fun j hj k hk contra => ?_⟩
  let l : ι → ℤ := fun u => P.CorootForm (P.coroot u) (P.coroot u)
  have hl_pos : ∀ u : ι, 0 < l u := fun u => by
    obtain ⟨t, ht, hteq⟩ := (P.flip.posRootForm ℤ).exists_pos_eq u
    have : l u = t := hteq.symm
    omega
  have hrel : l i • P.root i = l j • P.root j + l k • P.root k := by
    have hcop := congrArg (fun y => (2 : ℕ) • P.CoPolarization y) contra
    simp only [map_add, smul_add] at hcop
    have hsm : ∀ u : ι, (2 : ℕ) • P.CoPolarization (P.coroot u) = l u • P.root u := fun u =>
      (P.corootForm_self_smul_root u).symm
    rw [hsm i, hsm j, hsm k] at hcop
    exact hcop
  have hexp : ∀ u : ι, 0 < f (P.root u) →
      ∃ c : s → ℕ, ∑ x : s, (c x : ℤ) • P.root x = P.root u := by
    intro u hu
    have hmem : P.root u ∈ AddSubmonoid.closure (P.root '' s) := by
      rw [AddSubmonoid.closure_image_isAddIndecomposable_baseOf]
      exact AddSubmonoid.subset_closure ⟨u, hu, rfl⟩
    rw [← Submodule.span_nat_eq_addSubmonoidClosure, Submodule.mem_toAddSubmonoid,
      Fintype.mem_span_image_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact ⟨c, by simpa [natCast_zsmul] using hc⟩
  obtain ⟨a, ha⟩ := hexp j ((hfg j).mpr hj)
  obtain ⟨b, hb⟩ := hexp k ((hfg k).mpr hk)
  let si : s := ⟨i, hi⟩
  have hsum_eq : ∑ x : s, (if x = si then l i else 0) • P.root x =
      ∑ x : s, (l j * a x + l k * b x) • P.root x := by
    have hlhs : ∑ x : s, (if x = si then l i else 0) • P.root x = l i • P.root i := by
      rw [Finset.sum_eq_single si]
      · simp [si]
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hrhs : ∑ x : s, (l j * a x + l k * b x) • P.root x =
        l j • P.root j + l k • P.root k := by
      rw [← ha, ← hb, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [add_smul, mul_smul, mul_smul]
    rw [hlhs, hrhs, hrel]
  have hcoeff : ∀ x : s, (if x = si then l i else 0) = l j * a x + l k * b x :=
    Fintype.linearIndependent_iffₛ.mp hli _ _ hsum_eq
  have ha_zero : ∀ x : s, x ≠ si → a x = 0 := by
    intro x hx
    have hcx := hcoeff x
    simp only [hx, ↓reduceIte] at hcx
    have h1 : 0 ≤ l j * a x := mul_nonneg (le_of_lt (hl_pos j)) (Nat.cast_nonneg _)
    have h2 : 0 ≤ l k * b x := mul_nonneg (le_of_lt (hl_pos k)) (Nat.cast_nonneg _)
    have h3 : l j * a x = 0 := by omega
    exact Int.ofNat_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (ne_of_gt (hl_pos j)))
  have hrootj : P.root j = (a si : ℤ) • P.root i := by
    rw [← ha]
    refine Finset.sum_eq_single si ?_ ?_
    · intro x _ hx; rw [ha_zero x hx, Nat.cast_zero, zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdep : ¬ LinearIndependent ℤ ![P.root i, P.root j] := by
    rw [LinearIndependent.pair_iff]
    push Not
    exact ⟨a si, -1, by simp [hrootj], fun _ h => by omega⟩
  rcases RootPairing.IsReduced.eq_or_eq_neg i j hdep with hij | hij
  · have hEq : i = j := P.root.injective hij
    subst hEq
    have hk0 : P.coroot k = 0 := by
      have := congrArg (fun y => y - P.coroot i) contra
      simpa using this.symm
    exact (P.flip.ne_zero k hk0).elim
  · have hpos_i : 0 < f (P.root i) := hi.1
    have hpos_j : 0 < f (P.root j) := (hfg j).mpr hj
    rw [hij, map_neg] at hpos_i
    omega

/-- **Every finite reduced `RootDatum` over `ℤ` admits a `RootPairing.Base`** (without requiring
field coefficients or `[P.IsRootSystem]`). -/
theorem nonempty_base_of_rootDatum [Finite ι] [Module.Finite ℤ X]
    (P : RootDatum ι X Y) [P.IsReduced] : Nonempty P.Base := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  letI : Module.IsReflexive ℤ X := .of_isPerfPair P.toLinearMap
  letI : Module.IsReflexive ℤ Y := .of_isPerfPair P.flip.toLinearMap
  letI : Module.Free ℤ X := Module.free_of_finite_type_torsion_free'
  obtain ⟨f, hf⟩ := exists_regular_covector_of_free P.root (fun i => P.ne_zero i)
  let g : Y →+ ℤ := (f.toIntLinearMap ∘ₗ P.CoPolarization).toAddMonoidHom
  have hgf : ∀ i : ι, 2 * g (P.coroot i) = P.CorootForm (P.coroot i) (P.coroot i) * f (P.root i) := by
    intro i
    change 2 * f (P.CoPolarization (P.coroot i)) = _
    have h := congrArg f (P.corootForm_self_smul_root i)
    simp only [map_zsmul, map_nsmul, zsmul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at h
    exact h.symm
  have hl_pos : ∀ i : ι, 0 < P.CorootForm (P.coroot i) (P.coroot i) := fun i => by
    obtain ⟨t, ht, hteq⟩ := (P.flip.posRootForm ℤ).exists_pos_eq i
    have : P.CorootForm (P.coroot i) (P.coroot i) = t := hteq.symm
    omega
  have hfg : ∀ i : ι, 0 < f (P.root i) ↔ 0 < g (P.coroot i) := fun i => by
    have h1 := hgf i
    have h2 := hl_pos i
    constructor <;> intro h
    · nlinarith
    · nlinarith
  have hg : ∀ i : ι, g (P.coroot i) ≠ 0 := fun i h0 => by
    have h1 := hgf i
    rw [h0, mul_zero] at h1
    exact hf i ((mul_eq_zero.mp h1.symm).resolve_left (ne_of_gt (hl_pos i)))
  have hbase_eq : IsAddIndecomposable.baseOf P.root f = IsAddIndecomposable.baseOf P.coroot g :=
    Set.Subset.antisymm
      (baseOf_root_subset_baseOf_coroot_datum P f hf g hfg)
      (baseOf_root_subset_baseOf_coroot_datum P.flip g hg f fun i => (hfg i).symm)
  let s := (Set.toFinite (IsAddIndecomposable.baseOf P.root f)).toFinset
  have hs_coe : (s : Set ι) = IsAddIndecomposable.baseOf P.root f := by simp [s]
  letI := P.indexNeg
  exact ⟨{
    support := s
    linearIndepOn_root := by
      rw [hs_coe]; exact P.linearIndepOn_root_baseOf' (S := ℤ) f.toIntLinearMap hf
    linearIndepOn_coroot := by
      rw [hs_coe, hbase_eq]
      exact P.flip.linearIndepOn_root_baseOf' (S := ℤ) g.toIntLinearMap hg
    root_mem_or_neg_mem := fun i => by
      rw [hs_coe]
      exact IsAddIndecomposable.mem_or_neg_mem_closure_baseOf P.root f i (hf i) (by simp)
    coroot_mem_or_neg_mem := fun i => by
      rw [hs_coe, hbase_eq]
      exact IsAddIndecomposable.mem_or_neg_mem_closure_baseOf P.coroot g i (hg i) (by simp) }⟩

/-- For any base `b` of a finite `RootDatum P` over `ℤ`, its Cartan matrix `b.cartanMatrix`
satisfies `Matrix.IsFiniteCartan` (without requiring `[P.IsRootSystem]`). -/
theorem isFiniteCartan_cartanMatrix_of_rootDatum [Finite ι] [DecidableEq ι]
    (P : RootDatum ι X Y) (b : P.Base) : b.cartanMatrix.IsFiniteCartan := by
  letI : Fintype ι := Fintype.ofFinite ι
  letI : Module.IsReflexive ℤ X := .of_isPerfPair P.toLinearMap
  letI : Module.IsReflexive ℤ Y := .of_isPerfPair P.flip.toLinearMap
  have hdiag : ∀ i : b.support, b.cartanMatrix i i = 2 := b.cartanMatrix_apply_same
  have hoff : ∀ i j : b.support, i ≠ j → b.cartanMatrix i j ≤ 0 := b.cartanMatrix_le_zero_of_ne
  -- Symmetrizer `d i := P.CorootForm (P.coroot i) (P.coroot i) > 0`:
  -- `(diagonal d * b.cartanMatrix) i j = d i * P.pairing i j = 2 * P.CorootForm (P.coroot i) (P.coroot j)`.
  let d : b.support → ℤ := fun i => P.CorootForm (P.coroot i) (P.coroot i)
  have hd_pos : ∀ i : b.support, 0 < d i := fun i => by
    obtain ⟨t, ht, hteq⟩ := (P.flip.posRootForm ℤ).exists_pos_eq i
    have : d i = t := hteq.symm
    omega
  have hQ_eq : ∀ i j : b.support,
      (diagonal d * b.cartanMatrix) i j = 2 * P.CorootForm (P.coroot i) (P.coroot j) := by
    intro i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, d, RootPairing.Base.cartanMatrix, RootPairing.Base.cartanMatrixIn_def]
    have h1 := (P.flip.posRootForm ℤ).toInvariantForm.two_mul_apply_root_root j i
    change 2 * P.CorootForm (P.coroot j) (P.coroot i) =
      P.pairing i j * P.CorootForm (P.coroot i) (P.coroot i) at h1
    have hsym : P.CorootForm (P.coroot j) (P.coroot i) = P.CorootForm (P.coroot i) (P.coroot j) :=
      P.flip.rootForm_symmetric.eq _ _
    have hp : P.pairingIn ℤ i j = P.pairing i j := P.algebraMap_pairingIn ℤ i j
    rw [hp, ← hsym, h1, mul_comm]
  have hQ_posDef : (diagonal d * b.cartanMatrix).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, hQ_eq]
      exact congrArg (2 * ·) (P.flip.rootForm_symmetric.eq _ _)
    · let v : Y := ∑ i : b.support, x i • P.coroot i
      have hv_ne : v ≠ 0 := by
        intro hv0
        apply hx; funext i
        exact Fintype.linearIndependent_iff.mp b.linearIndepOn_coroot x hv0 i
      have hquad : star x ⬝ᵥ (diagonal d * b.cartanMatrix) *ᵥ x = 2 * P.CorootForm v v := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum, hQ_eq]
        have hbil : P.CorootForm v v =
            ∑ i : b.support, ∑ j : b.support, x i * x j * P.CorootForm (P.coroot i) (P.coroot j) := by
          simp only [v, map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply,
            smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [hbil, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hquad]
      have hv_mem : v ∈ P.flip.rootSpan ℤ :=
        Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.1, rfl⟩)
      have hv_pos : 0 < P.CorootForm v v := by
        have hv' : (⟨v, hv_mem⟩ : P.flip.rootSpan ℤ) ≠ 0 := fun h =>
          hv_ne (congrArg Subtype.val h)
        have hpos := P.flip.posRootForm_posForm_pos_of_ne_zero ℤ hv'
        have heq := P.flip.algebraMap_posRootForm_posForm ℤ ⟨v, hv_mem⟩ ⟨v, hv_mem⟩
        change ((P.flip.posRootForm ℤ).posForm ⟨v, hv_mem⟩) ⟨v, hv_mem⟩ = P.CorootForm v v at heq
        linarith
      linarith
  exact Matrix.IsFiniteCartan.mk_of_exists_posDef hdiag hoff ⟨d, hd_pos, hQ_posDef⟩

end RootDatumBases

/-! ### Part 3: Irreducible Components, Highest Root/Coroot, and Connection Index -/

section ComponentsAndHighestRoot

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
variable {P : RootDatum ι X Y} (b : P.Base)

/-- The Cartan-matrix connectedness relation on simple roots `b.support`. -/
def cartanRel (i j : b.support) : Prop :=
  Relation.ReflTransGen (fun u v : b.support => b.cartanMatrix u v ≠ 0) i j

lemma cartanRel_symm {i j : b.support} (h : cartanRel b i j) : cartanRel b j i := by
  induction h with
  | refl => exact .refl
  | @tail a c _ hac ih =>
    have hca : b.cartanMatrix c a ≠ 0 :=
      (not_iff_not.mpr b.cartanMatrix_apply_eq_zero_iff_symm).mp hac
    exact Relation.ReflTransGen.head hca ih

/-- Setoid of connected components of the Dynkin diagram of `b`. -/
def cartanSetoid : Setoid b.support where
  r := cartanRel b
  iseqv :=
    { refl := fun _ => .refl
      symm := fun h => cartanRel_symm b h
      trans := fun h1 h2 => h1.trans h2 }

/-- The type of irreducible components of a base `b`. -/
abbrev Component := Quotient (cartanSetoid b)

instance : Finite (Component b) := Quotient.finite _

/-- The simple-root indices belonging to component `C`. -/
abbrev compSupport (C : Component b) : Type _ :=
  {i : b.support // Quotient.mk (cartanSetoid b) i = C}

instance (C : Component b) : Nonempty (compSupport b C) := by
  obtain ⟨i, rfl⟩ := Quotient.exists_rep C
  exact ⟨⟨i, rfl⟩⟩

noncomputable instance (C : Component b) : Fintype (compSupport b C) :=
  Fintype.ofFinite _

/-- The Cartan submatrix on component `C`. -/
noncomputable def compCartan (C : Component b) : Matrix (compSupport b C) (compSupport b C) ℤ :=
  b.cartanMatrix.submatrix Subtype.val Subtype.val

lemma isFiniteCartan_compCartan [DecidableEq ι] (C : Component b) :
    (compCartan b C).IsFiniteCartan :=
  (isFiniteCartan_cartanMatrix_of_rootDatum P b).submatrix Subtype.val_injective

lemma isIndecomposable_compCartan (C : Component b) : (compCartan b C).IsIndecomposable := by
  rw [isIndecomposable_iff_reflTransGen]
  intro i j
  have hrel : cartanRel b i.1 j.1 := Quotient.exact (i.2.trans j.2.symm)
  have hstep : ∀ u v : b.support, cartanRel b u v →
      ∀ (hu : Quotient.mk (cartanSetoid b) u = C) (hv : Quotient.mk (cartanSetoid b) v = C),
        Relation.ReflTransGen (fun x y : compSupport b C => compCartan b C x y ≠ 0)
          ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro u v huv
    induction huv with
    | refl => intro hu hv; exact .refl
    | @tail a c hua hac ih =>
      intro hu hc
      have ha : Quotient.mk (cartanSetoid b) a = C := (Quotient.sound hua).symm.trans hu
      exact (ih hu ha).tail hac
  exact hstep i.1 j.1 hrel i.2 j.2

/-- The unique canonical `SimpleDynkinType` of irreducible component `C`. -/
noncomputable def compDynkinType (C : Component b) : SimpleDynkinType :=
  letI : DecidableEq ι := Classical.decEq _
  ((isFiniteCartan_compCartan b C).existsUnique_canonical_type
    (isIndecomposable_compCartan b C)).choose

lemma compDynkinType_spec (C : Component b) :
    (compDynkinType b C).IsCanonical ∧
    ∃ e : Fin (compDynkinType b C).rank ≃ compSupport b C,
      (compCartan b C).submatrix e e = (compDynkinType b C).cartanMatrix := by
  haveI : DecidableEq ι := Classical.decEq _
  exact ((isFiniteCartan_compCartan b C).existsUnique_canonical_type
    (isIndecomposable_compCartan b C)).choose_spec.1

/-- An explicit index equivalence `Fin (t.rank) ≃ compSupport b C` realizing the canonical Cartan
matrix of component `C`. -/
noncomputable def compEquiv (C : Component b) :
    Fin (compDynkinType b C).rank ≃ compSupport b C :=
  (compDynkinType_spec b C).2.choose

lemma compCartan_submatrix_compEquiv (C : Component b) :
    (compCartan b C).submatrix (compEquiv b C) (compEquiv b C) =
      (compDynkinType b C).cartanMatrix :=
  (compDynkinType_spec b C).2.choose_spec

lemma compDynkinType_isCanonical (C : Component b) : (compDynkinType b C).IsCanonical :=
  (compDynkinType_spec b C).1

/-- The `ℤ`-coordinates of a root `i : ι` in the simple-root basis `b.toWeightBasisInt`. -/
noncomputable def rootCoeff (i : ι) (j : b.support) : ℤ :=
  b.toWeightBasisInt.repr (P.rootSpanMem ℤ i) j

lemma root_eq_sum_rootCoeff (i : ι) :
    P.root i = ∑ j : b.support, rootCoeff b i j • P.root j := by
  have h := b.toWeightBasisInt.sum_repr (P.rootSpanMem ℤ i)
  have hcoe := congrArg Subtype.val h
  simpa only [rootCoeff, Submodule.coe_sum, SetLike.val_smul, RootPairing.Base.coe_toWeightBasisInt_apply]
    using hcoe.symm

lemma rootCoeff_unique {i : ι} {f : b.support → ℤ}
    (hf : P.root i = ∑ j : b.support, f j • P.root j) (j : b.support) :
    rootCoeff b i j = f j :=
  Fintype.linearIndependent_iffₛ.mp b.linearIndepOn_root (rootCoeff b i) f
    ((root_eq_sum_rootCoeff b i).symm.trans hf) j

lemma rootCoeff_of_mem_support [DecidableEq ι] (j k : b.support) :
    rootCoeff b j.1 k = if k = j then 1 else 0 := by
  have h := rootCoeff_unique b (i := j.1) (f := fun k => if k = j then 1 else 0) (by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h) k
  exact h

lemma rootCoeff_nonneg_of_isPos {i : ι} (hi : b.IsPos i) (j : b.support) :
    0 ≤ rootCoeff b i j := by
  obtain ⟨f, hf₀, hf₁, hf₂⟩ := b.exists_root_eq_sum_int i
  have hf_eq : ∀ k : b.support, rootCoeff b i k = f k := fun k =>
    rootCoeff_unique b (f := fun l : b.support => f l.1) (by rw [hf₂, ← b.support.sum_finset_coe]; rfl) k
  rw [hf_eq j]
  rcases hf₁ with hpos | hneg
  · exact hpos.le j
  · exfalso
    have hht : b.height i ≤ 0 := by
      rw [b.height_eq_sum hf₂]
      exact Finset.sum_nonpos fun l _ => hneg.le l
    exact not_lt_of_ge hht hi

lemma rootCoeff_neg (i : ι) (j : b.support) :
    rootCoeff b (P.reflectionPerm i i) j = -rootCoeff b i j := by
  refine rootCoeff_unique b (f := fun k => -rootCoeff b i k) ?_ j
  rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, root_eq_sum_rootCoeff b i]
  simp [Finset.sum_neg_distrib]

lemma rootCoeff_add {i j k : ι} (h : P.root k = P.root i + P.root j) (l : b.support) :
    rootCoeff b k l = rootCoeff b i l + rootCoeff b j l := by
  refine rootCoeff_unique b (f := fun m => rootCoeff b i m + rootCoeff b j m) ?_ l
  rw [h, root_eq_sum_rootCoeff b i, root_eq_sum_rootCoeff b j, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => (add_smul _ _ _).symm

lemma height_eq_sum_rootCoeff (i : ι) :
    b.height i = ∑ j : b.support, rootCoeff b i j := by
  classical
  let f : ι → ℤ := fun u => if h : u ∈ b.support then rootCoeff b i ⟨u, h⟩ else 0
  have heq : P.root i = ∑ j ∈ b.support, f j • P.root j := by
    rw [root_eq_sum_rootCoeff b i, ← b.support.sum_finset_coe]
    refine Finset.sum_congr rfl fun j hj => by simp [f, hj]
  rw [b.height_eq_sum heq, ← b.support.sum_finset_coe]
  refine Finset.sum_congr rfl fun j _ => by simp [f, j.2]

/-- The `ℤ`-coordinates of a coroot `i : ι` in the simple-coroot basis `b.flip.toWeightBasisInt`. -/
noncomputable def corootCoeff (i : ι) (j : b.support) : ℤ :=
  rootCoeff b.flip i j

lemma coroot_eq_sum_corootCoeff (i : ι) :
    P.coroot i = ∑ j : b.support, corootCoeff b i j • P.coroot j :=
  root_eq_sum_rootCoeff b.flip i

/-- Key relation: `L_i * corootCoeff b i k = rootCoeff b i k * L_k` for every root `i` and simple
root `k`. -/
lemma rootForm_mul_corootCoeff (i : ι) (k : b.support) :
    letI : Fintype ι := Fintype.ofFinite ι
    P.RootForm (P.root i) (P.root i) * corootCoeff b i k =
      rootCoeff b i k * P.RootForm (P.root k) (P.root k) := by
  letI : Fintype ι := Fintype.ofFinite ι
  have h1 := P.rootForm_self_smul_coroot i
  have hlhs : P.RootForm (P.root i) (P.root i) • P.coroot i =
      ∑ l : b.support, (P.RootForm (P.root i) (P.root i) * corootCoeff b i l) • P.coroot l := by
    rw [coroot_eq_sum_corootCoeff b i, Finset.smul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [mul_smul]
  have hrhs : (2 : ℕ) • P.Polarization (P.root i) =
      ∑ l : b.support, (rootCoeff b i l * P.RootForm (P.root l) (P.root l)) • P.coroot l := by
    rw [root_eq_sum_rootCoeff b i, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_zsmul, smul_comm, mul_smul]
    exact congrArg (rootCoeff b i l • ·) (P.rootForm_self_smul_coroot l).symm
  have h2 : ∑ l : b.support, (P.RootForm (P.root i) (P.root i) * corootCoeff b i l) • P.coroot l =
      ∑ l : b.support, (rootCoeff b i l * P.RootForm (P.root l) (P.root l)) • P.coroot l :=
    hlhs.symm.trans (h1.trans hrhs)
  exact Fintype.linearIndependent_iffₛ.mp b.linearIndepOn_coroot _ _ h2 k

lemma corootCoeff_nonneg_of_isPos {i : ι} (hi : b.IsPos i) (j : b.support) :
    0 ≤ corootCoeff b i j := by
  letI : Fintype ι := Fintype.ofFinite ι
  have hrel := rootForm_mul_corootCoeff b i j
  have hli_pos : 0 < P.RootForm (P.root i) (P.root i) := by
    obtain ⟨t, ht, hteq⟩ := (P.posRootForm ℤ).exists_pos_eq i
    have : P.RootForm (P.root i) (P.root i) = t := by simpa [RootPairing.posRootForm] using hteq.symm
    omega
  have hlj_pos : 0 < P.RootForm (P.root j) (P.root j) := by
    obtain ⟨t, ht, hteq⟩ := (P.posRootForm ℤ).exists_pos_eq j
    have : P.RootForm (P.root j) (P.root j) = t := by simpa [RootPairing.posRootForm] using hteq.symm
    omega
  have hr := rootCoeff_nonneg_of_isPos b hi j
  have hnn : 0 ≤ P.RootForm (P.root i) (P.root i) * corootCoeff b i j := by
    rw [hrel]
    exact mul_nonneg hr (le_of_lt hlj_pos)
  exact nonneg_of_mul_nonneg_right hnn hli_pos

/-- **Every root is supported on a single irreducible component of `b`.** -/
theorem existsUnique_component_support (i : ι) :
    ∃! C : Component b, ∀ j : b.support, rootCoeff b i j ≠ 0 →
      Quotient.mk (cartanSetoid b) j = C := by
  classical
  have hpos_ex : ∀ u : ι, b.IsPos u →
      ∃ C : Component b, ∀ j : b.support, rootCoeff b u j ≠ 0 →
        Quotient.mk (cartanSetoid b) j = C := by
    intro u hu
    have hrec : b.IsPos u ∧ ∃ C : Component b, ∀ j : b.support, rootCoeff b u j ≠ 0 →
        Quotient.mk (cartanSetoid b) j = C := by
      refine hu.induction_on_add
        (p := fun x => b.IsPos x ∧ ∃ C : Component b, ∀ j : b.support, rootCoeff b x j ≠ 0 →
          Quotient.mk (cartanSetoid b) j = C)
        (fun v hv => ⟨b.isPos_of_mem_support hv,
          ⟨Quotient.mk (cartanSetoid b) ⟨v, hv⟩, fun j hj => ?_⟩⟩)
        (fun a v w hw ⟨ha_pos, C, hC⟩ hv => ⟨ha_pos.add (b.isPos_of_mem_support hv) hw, C, ?_⟩)
      · rw [rootCoeff_of_mem_support b ⟨v, hv⟩ j] at hj
        have : j = ⟨v, hv⟩ := by by_contra h; simp [h] at hj
        rw [this]
      · -- Show `v` must lie in component `C`:
        have hvC : Quotient.mk (cartanSetoid b) ⟨v, hv⟩ = C := by
          by_contra hvne
          have hpair : P.pairing a v = 0 := by
            rw [← RootPairing.root_coroot_eq_pairing, root_eq_sum_rootCoeff b a, map_sum,
              LinearMap.sum_apply]
            refine Finset.sum_eq_zero fun l _ => ?_
            rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul, RootPairing.root_coroot_eq_pairing]
            by_cases hl : rootCoeff b a l = 0
            · rw [hl, zero_mul]
            · have hlC : Quotient.mk (cartanSetoid b) l = C := hC l hl
              have h0 : b.cartanMatrix l ⟨v, hv⟩ = 0 := by
                by_contra hne
                exact hvne ((Quotient.sound (Relation.ReflTransGen.single hne)).symm.trans hlC)
              have hp0 : P.pairing l.1 v = 0 :=
                (b.cartanMatrix_apply_eq_zero_iff_pairing (i := l) (j := ⟨v, hv⟩)).mp h0
              rw [hp0, mul_zero]
          have hpwv : P.pairing w v = 2 := by
            rw [← RootPairing.root_coroot_eq_pairing, hw, map_add, LinearMap.add_apply,
              RootPairing.root_coroot_eq_pairing, RootPairing.root_coroot_eq_pairing, hpair,
              P.pairing_same, zero_add]
          have hsub : P.root (P.reflectionPerm v w) = P.root a - P.root v := by
            rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply,
              RootPairing.root_coroot'_eq_pairing, hpwv, hw]
            module
          -- Express `P.root a - P.root v` in `b.support`: positive at some `l₀ ∈ C`, `-1` at `v`!
          let f : ι → ℤ := fun x =>
            if hx : x ∈ b.support then
              (if x = v then -1 else rootCoeff b a ⟨x, hx⟩)
            else 0
          have hv_zero : rootCoeff b a ⟨v, hv⟩ = 0 := by
            by_contra hne; exact hvne (hC ⟨v, hv⟩ hne)
          have hsum_f : ∑ x ∈ b.support, f x • P.root x = P.root a - P.root v := by
            rw [root_eq_sum_rootCoeff b a, ← b.support.sum_finset_coe]
            have hsub' : (∑ x ∈ b.support, f x • P.root x) + P.root v =
                ∑ x ∈ b.support, (if hx : x ∈ b.support then rootCoeff b a ⟨x, hx⟩ else 0) • P.root x := by
              rw [← Finset.add_sum_erase _ _ hv, ← Finset.add_sum_erase _ _ hv]
              simp only [f, hv, ↓reduceDIte, ↓reduceIte, hv_zero, neg_one_smul, zero_smul]
              have hrest : ∑ x ∈ b.support.erase v,
                  (if hx : x ∈ b.support then (if x = v then (-1 : ℤ) else rootCoeff b a ⟨x, hx⟩) else 0) • P.root x =
                  ∑ x ∈ b.support.erase v,
                    (if hx : x ∈ b.support then rootCoeff b a ⟨x, hx⟩ else 0) • P.root x := by
                refine Finset.sum_congr rfl fun x hx => ?_
                have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
                have hxs : x ∈ b.support := (Finset.mem_erase.mp hx).2
                simp [hxs, hxv]
              rw [hrest]; abel
            have hrhs : ∑ x ∈ b.support, (if hx : x ∈ b.support then rootCoeff b a ⟨x, hx⟩ else 0) • P.root x =
                ∑ x : b.support, rootCoeff b a x • P.root x := by
              rw [← b.support.sum_finset_coe]
              refine Finset.sum_congr rfl fun x hx => by simp [hx]
            rw [hrhs] at hsub'
            rw [← b.support.sum_finset_coe] at hsub'
            exact eq_sub_of_add_eq hsub'
          have hsupp : f.support ⊆ b.support := fun x hx => by
            by_contra hnot
            have hnot' : x ∉ b.support := hnot
            exact (Function.mem_support.mp hx) (by simp [f, hnot'])
          have hmem_range : ∑ x ∈ b.support, f x • P.root x ∈ Set.range P.root :=
            ⟨P.reflectionPerm v w, hsub.trans hsum_f.symm⟩
          -- `f v = -1 < 0` and some `l₀ ∈ b.support` has `f l₀ > 0`!
          have hf_v : f v = -1 := by simp [f, hv]
          have hex_pos : ∃ l₀ : b.support, 0 < rootCoeff b a l₀ := by
            by_contra hall
            push Not at hall
            have hle : b.height a ≤ 0 := by
              rw [height_eq_sum_rootCoeff]
              exact Finset.sum_nonpos fun l _ => hall l
            exact not_lt_of_ge hle ha_pos
          obtain ⟨l₀, hl₀⟩ := hex_pos
          have hl₀_ne : l₀.1 ≠ v := fun h => by
            have : l₀ = ⟨v, hv⟩ := Subtype.ext h
            rw [this, hv_zero] at hl₀; omega
          have hf_l₀ : 0 < f l₀.1 := by
            simpa [f, l₀.2, hl₀_ne] using hl₀
          rcases b.pos_or_neg_of_sum_smul_root_mem f hmem_range hsupp with hpos | hneg
          · have hfv0 : 0 ≤ f v := hpos.le v; rw [hf_v] at hfv0; omega
          · have hfl0 : f l₀.1 ≤ 0 := hneg.le l₀.1; omega
        intro j hj
        rw [rootCoeff_add b hw j, rootCoeff_of_mem_support b ⟨v, hv⟩ j] at hj
        by_cases hjv : j = ⟨v, hv⟩
        · rw [hjv, hvC]
        · simp only [hjv, ↓reduceIte, add_zero] at hj
          exact hC j hj
    exact hrec.2
  have hex : ∃ C : Component b, ∀ j : b.support, rootCoeff b i j ≠ 0 →
      Quotient.mk (cartanSetoid b) j = C := by
    letI := P.indexNeg
    rcases RootPairing.Base.IsPos.or_neg b i with hi | hi
    · exact hpos_ex i hi
    · obtain ⟨C, hC⟩ := hpos_ex (-i) hi
      refine ⟨C, fun j hj => hC j ?_⟩
      change rootCoeff b (P.reflectionPerm i i) j ≠ 0
      rw [rootCoeff_neg]
      exact neg_ne_zero.mpr hj
  obtain ⟨C, hC⟩ := hex
  refine ⟨C, hC, fun C' hC' => ?_⟩
  have hne : ∃ j : b.support, rootCoeff b i j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply P.ne_zero i
    rw [root_eq_sum_rootCoeff b i]
    exact Finset.sum_eq_zero fun j _ => by rw [hall j, zero_smul]
  obtain ⟨j, hj⟩ := hne
  exact (hC' j hj).symm.trans (hC j hj)

/-- The unique irreducible component of `b` supporting a root `i : ι`. -/
noncomputable def compOfRoot (i : ι) : Component b :=
  (existsUnique_component_support b i).choose

lemma compOfRoot_eq_of_rootCoeff_ne_zero {i : ι} {j : b.support} (hj : rootCoeff b i j ≠ 0) :
    Quotient.mk (cartanSetoid b) j = compOfRoot b i :=
  (existsUnique_component_support b i).choose_spec.1 j hj

lemma rootCoeff_eq_zero_of_comp_ne {i : ι} {j : b.support}
    (h : Quotient.mk (cartanSetoid b) j ≠ compOfRoot b i) : rootCoeff b i j = 0 := by
  by_contra hne
  exact h (compOfRoot_eq_of_rootCoeff_ne_zero b hne)

lemma compOfRoot_of_mem_support (j : b.support) :
    compOfRoot b j.1 = Quotient.mk (cartanSetoid b) j := by
  classical
  symm
  apply compOfRoot_eq_of_rootCoeff_ne_zero
  rw [rootCoeff_of_mem_support]; simp

lemma compOfRoot_neg (i : ι) : compOfRoot b (P.reflectionPerm i i) = compOfRoot b i := by
  have hne : ∃ j : b.support, rootCoeff b i j ≠ 0 := by
    by_contra hall; push Not at hall
    exact P.ne_zero i (by rw [root_eq_sum_rootCoeff b i]; exact Finset.sum_eq_zero fun j _ => by rw [hall j, zero_smul])
  obtain ⟨j, hj⟩ := hne
  have h1 := compOfRoot_eq_of_rootCoeff_ne_zero b hj
  have h2 := compOfRoot_eq_of_rootCoeff_ne_zero b (i := P.reflectionPerm i i) (j := j)
    (by rw [rootCoeff_neg]; exact neg_ne_zero.mpr hj)
  exact h2.symm.trans h1

lemma pairing_eq_zero_of_compOfRoot_ne {i j : ι} (h : compOfRoot b i ≠ compOfRoot b j) :
    P.pairing i j = 0 := by
  -- Expand `P.root i` in `b.support` and `P.coroot j` in `b.support`:
  -- every simple root in `compOfRoot b i` pairs to `0` with every simple coroot in `compOfRoot b j`!
  letI : Fintype ι := Fintype.ofFinite ι
  have hcor : ∀ l : b.support, Quotient.mk (cartanSetoid b) l ≠ compOfRoot b j →
      corootCoeff b j l = 0 := by
    intro l hl
    have hrel := rootForm_mul_corootCoeff b j l
    rw [rootCoeff_eq_zero_of_comp_ne b hl, zero_mul] at hrel
    have hpos : P.RootForm (P.root j) (P.root j) ≠ 0 := by
      obtain ⟨t, ht, hteq⟩ := (P.posRootForm ℤ).exists_pos_eq j
      have : P.RootForm (P.root j) (P.root j) = t := by simpa [RootPairing.posRootForm] using hteq.symm
      omega
    exact (mul_eq_zero.mp hrel).resolve_left hpos
  rw [← RootPairing.root_coroot_eq_pairing, root_eq_sum_rootCoeff b i,
    map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul, coroot_eq_sum_corootCoeff b j, map_sum]
  by_cases hl : rootCoeff b i l = 0
  · rw [hl, zero_mul]
  · have hlC : Quotient.mk (cartanSetoid b) l = compOfRoot b i :=
      compOfRoot_eq_of_rootCoeff_ne_zero b hl
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m _ => ?_)
    rw [map_zsmul, smul_eq_mul, RootPairing.root_coroot_eq_pairing]
    by_cases hm : corootCoeff b j m = 0
    · rw [hm, zero_mul]
    · have hmC : Quotient.mk (cartanSetoid b) m = compOfRoot b j := by
        by_contra hne; exact hm (hcor m hne)
      have h0 : b.cartanMatrix l m = 0 := by
        by_contra hne
        exact h (hlC.symm.trans ((Quotient.sound (Relation.ReflTransGen.single hne)).trans hmC))
      have hp0 : P.pairing l.1 m.1 = 0 :=
        (b.cartanMatrix_apply_eq_zero_iff_pairing (i := l) (j := m)).mp h0
      rw [hp0, mul_zero]

lemma compOfRoot_reflectionPerm_of_mem_support {i : ι} {j : b.support} :
    compOfRoot b (P.reflectionPerm j.1 i) = compOfRoot b i := by
  classical
  by_cases hC : Quotient.mk (cartanSetoid b) j = compOfRoot b i
  · by_cases hpi : P.pairing i j.1 = 0
    · have heq : P.reflectionPerm j.1 i = i := P.root.injective (by
        rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply,
          RootPairing.root_coroot'_eq_pairing, hpi, zero_smul, sub_zero])
      rw [heq]
    · have hne : ∃ l : b.support, rootCoeff b (P.reflectionPerm j.1 i) l ≠ 0 := by
        by_contra hall; push Not at hall
        exact P.ne_zero _ (by rw [root_eq_sum_rootCoeff b _]; exact Finset.sum_eq_zero fun l _ => by rw [hall l, zero_smul])
      obtain ⟨l, hl⟩ := hne
      have hcoeff : rootCoeff b (P.reflectionPerm j.1 i) l =
          rootCoeff b i l - P.pairing i j.1 * (if l = j then 1 else 0) := by
        refine rootCoeff_unique b (f := fun m => rootCoeff b i m - P.pairing i j.1 * (if m = j then 1 else 0)) ?_ l
        rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply,
          RootPairing.root_coroot'_eq_pairing, root_eq_sum_rootCoeff b i]
        simp only [sub_smul, Finset.sum_sub_distrib]
        congr 1
        rw [Finset.sum_eq_single j]
        · simp
        · intro m _ hm; simp [hm]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hlC : Quotient.mk (cartanSetoid b) l = compOfRoot b i := by
        by_cases hlj : l = j
        · rw [hlj, hC]
        · simp only [hlj, ↓reduceIte, mul_zero, sub_zero] at hcoeff
          rw [hcoeff] at hl
          exact compOfRoot_eq_of_rootCoeff_ne_zero b hl
      exact (compOfRoot_eq_of_rootCoeff_ne_zero b hl).symm.trans hlC
  · have hpi : P.pairing i j.1 = 0 :=
      pairing_eq_zero_of_compOfRoot_ne b (by rw [compOfRoot_of_mem_support]; exact Ne.symm hC)
    have heq : P.reflectionPerm j.1 i = i := P.root.injective (by
      rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply,
        RootPairing.root_coroot'_eq_pairing, hpi, zero_smul, sub_zero])
    rw [heq]

/-- The set of roots belonging to component `C`. -/
def compRoots (C : Component b) : Set ι :=
  {i : ι | compOfRoot b i = C}

/-- Every root length in component `C` equals the length of some simple root in `C`. -/
lemma exists_mem_compSupport_rootForm_eq [P.IsReduced] {C : Component b}
    {i : ι} (hi : i ∈ compRoots b C) :
    letI : Fintype ι := Fintype.ofFinite ι
    ∃ j : compSupport b C, P.RootForm (P.root i) (P.root i) = P.RootForm (P.root j.1.1) (P.root j.1.1) := by
  letI : Fintype ι := Fintype.ofFinite ι
  have hrec : ∀ u : ι, compOfRoot b u = C →
      ∃ j : compSupport b C, P.RootForm (P.root u) (P.root u) = P.RootForm (P.root j.1.1) (P.root j.1.1) := by
    intro u
    refine b.induction_reflect
      (p := fun x => compOfRoot b x = C →
        ∃ j : compSupport b C, P.RootForm (P.root x) (P.root x) = P.RootForm (P.root j.1.1) (P.root j.1.1))
      u (fun a ih ha => ?_) (fun a ha haC => ?_) (fun a v ih hv ha => ?_)
    · rw [compOfRoot_neg] at ha
      obtain ⟨j, hj⟩ := ih ha
      refine ⟨j, ?_⟩
      rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
      simpa using hj
    · exact ⟨⟨⟨a, ha⟩, (compOfRoot_of_mem_support b ⟨a, ha⟩).symm.trans haC⟩, rfl⟩
    · have haC : compOfRoot b a = C := by
        rwa [compOfRoot_reflectionPerm_of_mem_support (j := ⟨v, hv⟩)] at ha
      obtain ⟨j, hj⟩ := ih haC
      refine ⟨j, ?_⟩
      rw [RootPairing.root_reflectionPerm, P.rootForm_reflection_reflection_apply]
      exact hj
  exact hrec i hi

/-- The unique highest root of irreducible component `C`: maximizes `b.height` among all roots
in `compRoots b C`. -/
noncomputable def highestRootOfComp [P.IsReduced] (C : Component b) : ι := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  let S : Finset ι := Finset.univ.filter fun i => compOfRoot b i = C
  have hSne : S.Nonempty := by
    obtain ⟨j⟩ : Nonempty (compSupport b C) := inferInstance
    exact ⟨j.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (compOfRoot_of_mem_support b j.1).trans j.2⟩⟩
  exact (Finset.exists_max_image S (b.height) hSne).choose

lemma highestRootOfComp_mem (C : Component b) [P.IsReduced] :
    highestRootOfComp b C ∈ compRoots b C := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  let S : Finset ι := Finset.univ.filter fun i => compOfRoot b i = C
  have hSne : S.Nonempty := by
    obtain ⟨j⟩ : Nonempty (compSupport b C) := inferInstance
    exact ⟨j.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (compOfRoot_of_mem_support b j.1).trans j.2⟩⟩
  exact (Finset.mem_filter.mp (Finset.exists_max_image S b.height hSne).choose_spec.1).2

lemma height_le_highestRootOfComp [P.IsReduced] {C : Component b} {i : ι}
    (hi : i ∈ compRoots b C) : b.height i ≤ b.height (highestRootOfComp b C) := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  let S : Finset ι := Finset.univ.filter fun i => compOfRoot b i = C
  have hSne : S.Nonempty := by
    obtain ⟨j⟩ : Nonempty (compSupport b C) := inferInstance
    exact ⟨j.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (compOfRoot_of_mem_support b j.1).trans j.2⟩⟩
  exact (Finset.exists_max_image S b.height hSne).choose_spec.2 i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)

lemma isPos_highestRootOfComp [P.IsReduced] (C : Component b) :
    b.IsPos (highestRootOfComp b C) := by
  obtain ⟨j⟩ : Nonempty (compSupport b C) := inferInstance
  have hj : j.1.1 ∈ compRoots b C := (compOfRoot_of_mem_support b j.1).trans j.2
  have hle := height_le_highestRootOfComp b hj
  rw [b.height_one_of_mem_support j.1.2] at hle
  rw [RootPairing.Base.isPos_iff]; omega

/-- Any root `β ∈ compRoots b C` that is dominant (`∀ j ∈ b.support, 0 ≤ P.pairing β j`) and
positive has strictly positive simple-root coordinates on every vertex of `C`. -/
lemma rootCoeff_pos_of_dominant {C : Component b} {β : ι}
    (hβC : β ∈ compRoots b C) (hβ_pos : b.IsPos β)
    (hdom : ∀ j : b.support, 0 ≤ P.pairing β j.1) (j : compSupport b C) :
    0 < rootCoeff b β j.1 := by
  have hex : ∃ j₀ : compSupport b C, 0 < rootCoeff b β j₀.1 := by
    by_contra hall; push Not at hall
    have hle : b.height β ≤ 0 := by
      rw [height_eq_sum_rootCoeff]
      refine Finset.sum_nonpos fun l _ => ?_
      by_cases hl : Quotient.mk (cartanSetoid b) l = C
      · exact hall ⟨l, hl⟩
      · rw [rootCoeff_eq_zero_of_comp_ne b (by rw [hβC]; exact hl)]
    exact not_lt_of_ge hle hβ_pos
  obtain ⟨j₀, hj₀⟩ := hex
  have hreach : Relation.ReflTransGen (fun u v : compSupport b C => compCartan b C u v ≠ 0) j₀ j :=
    (isIndecomposable_iff_reflTransGen (compCartan b C)).mp (isIndecomposable_compCartan b C) j₀ j
  induction hreach with
  | refl => exact hj₀
  | @tail u v _ huv ih =>
    by_contra hle0
    have hv0 : rootCoeff b β v.1 = 0 :=
      le_antisymm (not_lt.mp hle0) (rootCoeff_nonneg_of_isPos b hβ_pos v.1)
    have hne_uv : u.1 ≠ v.1 := by
      rintro heq
      have : u = v := Subtype.ext heq
      subst this; omega
    have hcart_neg : P.pairing u.1.1 v.1.1 < 0 := by
      have hle : b.cartanMatrix u.1 v.1 ≤ 0 := b.cartanMatrix_le_zero_of_ne u.1 v.1 hne_uv
      have hne : b.cartanMatrix u.1 v.1 ≠ 0 := huv
      have hp : P.pairing u.1.1 v.1.1 = b.cartanMatrix u.1 v.1 := (P.algebraMap_pairingIn ℤ _ _).symm
      omega
    have hpair_neg : P.pairing β v.1.1 < 0 := by
      rw [← RootPairing.root_coroot_eq_pairing, root_eq_sum_rootCoeff b β, map_sum,
        LinearMap.sum_apply]
      refine Finset.sum_neg' (fun l _ => ?_) ⟨u.1, Finset.mem_univ _, ?_⟩
      · rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul, RootPairing.root_coroot_eq_pairing]
        by_cases hlv : l = v.1
        · simp [hlv, hv0]
        · have hle : P.pairing l.1 v.1.1 ≤ 0 := by
            have := b.cartanMatrix_le_zero_of_ne l v.1 hlv
            have hp : P.pairing l.1 v.1.1 = b.cartanMatrix l v.1 := (P.algebraMap_pairingIn ℤ _ _).symm
            omega
          exact mul_nonpos_of_nonneg_of_nonpos (rootCoeff_nonneg_of_isPos b hβ_pos l) hle
      · rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul, RootPairing.root_coroot_eq_pairing]
        exact mul_neg_of_pos_of_neg ih hcart_neg
    linarith [hdom v.1]

/-- The highest root `highestRootOfComp b C` is dominant. -/
lemma pairing_highestRootOfComp_nonneg [P.IsReduced] (C : Component b) (j : b.support) :
    0 ≤ P.pairing (highestRootOfComp b C) j.1 := by
  classical
  by_contra hneg
  push Not at hneg
  have hneg' : P.pairingIn ℤ (highestRootOfComp b C) j.1 < 0 := by
    have hp : P.pairingIn ℤ (highestRootOfComp b C) j.1 = P.pairing (highestRootOfComp b C) j.1 :=
      P.algebraMap_pairingIn ℤ _ _
    omega
  have hne : P.root (highestRootOfComp b C) ≠ -P.root j.1 := by
    intro heq
    have h1 : b.height (highestRootOfComp b C) = -b.height j.1 := by
      letI := P.indexNeg
      have hidx : highestRootOfComp b C = -j.1 := P.root.injective (by simpa using heq)
      rw [hidx, b.height_reflectionPerm_self]
    rw [b.height_one_of_mem_support j.2] at h1
    have hpos : 0 < b.height (highestRootOfComp b C) := isPos_highestRootOfComp b C
    omega
  obtain ⟨k, hk⟩ := P.root_add_root_mem_of_pairingIn_neg hneg' hne
  have hkC : k ∈ compRoots b C := by
    -- `k` has nonzero coeff on `C` (same as `highestRootOfComp b C`, both positive!).
    have hjC : Quotient.mk (cartanSetoid b) j = C := by
      by_contra hneC
      have hp0 := pairing_eq_zero_of_compOfRoot_ne b (i := highestRootOfComp b C) (j := j.1) (by
        rw [highestRootOfComp_mem b C, compOfRoot_of_mem_support]; exact Ne.symm hneC)
      omega
    have hk_j : rootCoeff b k j ≠ 0 := by
      rw [rootCoeff_add b hk j, rootCoeff_of_mem_support]
      have hnn := rootCoeff_nonneg_of_isPos b (isPos_highestRootOfComp b C) j
      simp; omega
    exact (compOfRoot_eq_of_rootCoeff_ne_zero b hk_j).symm.trans hjC
  have hht : b.height k = b.height (highestRootOfComp b C) + 1 := by
    rw [b.height_add hk, b.height_one_of_mem_support j.2]
  linarith [height_le_highestRootOfComp b hkC]

private lemma exists_dualSymmetrizer_eq_one (t : SimpleDynkinType) (ht : t.IsCanonical) :
    ∃ i₀ : Fin t.rank, t.dualSymmetrizer i₀ = 1 := by
  cases t with
  | A n => dsimp [SimpleDynkinType.IsCanonical, SimpleDynkinType.rank] at ht ⊢; exact ⟨⟨0, by omega⟩, rfl⟩
  | B n => dsimp [SimpleDynkinType.IsCanonical, SimpleDynkinType.rank] at ht ⊢; exact ⟨⟨0, by omega⟩, by simp [SimpleDynkinType.dualSymmetrizer]; omega⟩
  | C n => dsimp [SimpleDynkinType.IsCanonical, SimpleDynkinType.rank] at ht ⊢; exact ⟨⟨n - 1, by omega⟩, by simp [SimpleDynkinType.dualSymmetrizer]⟩
  | D n => dsimp [SimpleDynkinType.IsCanonical, SimpleDynkinType.rank] at ht ⊢; exact ⟨⟨0, by omega⟩, rfl⟩
  | G2 => exact ⟨⟨0, by decide⟩, rfl⟩
  | F4 => exact ⟨⟨0, by decide⟩, rfl⟩
  | E6 => exact ⟨⟨0, by decide⟩, rfl⟩
  | E7 => exact ⟨⟨0, by decide⟩, rfl⟩
  | E8 => exact ⟨⟨0, by decide⟩, rfl⟩

/-- **Exact identification of highest root and highest coroot coefficients with the classified
Dynkin type `t = compDynkinType b C`!**
For `θ = highestRootOfComp b C` and `e = compEquiv b C`:
1. `corootCoeff b θ (e i).1 = (t.highestCorootCoeff i : ℤ)`
2. `rootCoeff b θ (e i).1 = (t.highestRootCoeff i : ℤ)`
3. `θ` has maximal root length among all roots in `C`. -/
theorem highestRootOfComp_coeffs_eq [P.IsReduced] (C : Component b) :
    let t := compDynkinType b C
    let e := compEquiv b C
    let θ := highestRootOfComp b C
    (∀ i : Fin t.rank, corootCoeff b θ (e i).1 = (t.highestCorootCoeff i : ℤ)) ∧
    (∀ i : Fin t.rank, rootCoeff b θ (e i).1 = (t.highestRootCoeff i : ℤ)) := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  let t := compDynkinType b C
  let e := compEquiv b C
  let ht : t.IsCanonical := compDynkinType_isCanonical b C
  let θ := highestRootOfComp b C
  -- Step 1: Identify `L (e i)` with `L_max / t.dualSymmetrizer i`.
  let L : ι → ℤ := fun u => P.RootForm (P.root u) (P.root u)
  have hL_pos : ∀ u : ι, 0 < L u := fun u => by
    obtain ⟨s, hs, hseq⟩ := (P.posRootForm ℤ).exists_pos_eq u
    have : L u = s := by simpa [L, RootPairing.posRootForm] using hseq.symm
    omega
  have hC_eq : ∀ i j : Fin t.rank, P.pairing (e i).1.1 (e j).1.1 = t.cartanMatrix i j := fun i j => by
    have h1 := congrFun (congrFun (compCartan_submatrix_compEquiv b C) i) j
    have hp : P.pairingIn ℤ (e i).1.1 (e j).1.1 = P.pairing (e i).1.1 (e j).1.1 :=
      P.algebraMap_pairingIn ℤ _ _
    rw [← hp]
    exact h1
  have heL_const : ∀ i j : Fin t.rank,
      (t.dualSymmetrizer i : ℤ) * L (e i).1.1 = (t.dualSymmetrizer j : ℤ) * L (e j).1.1 := by
    intro i j
    have hreach := (isIndecomposable_iff_reflTransGen t.cartanMatrix).mp
      (SimpleDynkinType.isIndecomposable_cartanMatrix ht) i j
    induction hreach with
    | refl => rfl
    | @tail a c _ hac ih =>
      rw [ih]
      have hsym1 := SimpleDynkinType.dualSymmetrizer_mul_cartanMatrix_symm ht a c
      have hsym2 := (P.posRootForm ℤ).toInvariantForm.pairing_mul_eq_pairing_mul_swap (e c).1.1 (e a).1.1
      change P.pairing (e a).1.1 (e c).1.1 * L (e c).1.1 = P.pairing (e c).1.1 (e a).1.1 * L (e a).1.1 at hsym2
      rw [hC_eq a c, hC_eq c a] at hsym2
      have hmul : ((t.dualSymmetrizer a : ℤ) * L (e a).1.1) * t.cartanMatrix c a =
          ((t.dualSymmetrizer c : ℤ) * L (e c).1.1) * t.cartanMatrix c a := by
        calc ((t.dualSymmetrizer a : ℤ) * L (e a).1.1) * t.cartanMatrix c a
            = (t.dualSymmetrizer a : ℤ) * (t.cartanMatrix c a * L (e a).1.1) := by ring
          _ = (t.dualSymmetrizer a : ℤ) * (t.cartanMatrix a c * L (e c).1.1) := by rw [← hsym2]
          _ = ((t.dualSymmetrizer a : ℤ) * t.cartanMatrix a c) * L (e c).1.1 := by ring
          _ = ((t.dualSymmetrizer c : ℤ) * t.cartanMatrix c a) * L (e c).1.1 := by rw [hsym1]
          _ = ((t.dualSymmetrizer c : ℤ) * L (e c).1.1) * t.cartanMatrix c a := by ring
      have hca : t.cartanMatrix c a ≠ 0 :=
        (not_iff_not.mpr ((SimpleDynkinType.isFiniteCartan_cartanMatrix t).zero_comm a c)).mp hac
      exact mul_right_cancel₀ hca hmul
  -- Pick a long simple root index `i₀ : Fin t.rank` (where `t.dualSymmetrizer i₀ = 1`)!
  obtain ⟨i₀, hi₀⟩ := exists_dualSymmetrizer_eq_one t ht
  let Lmax : ℤ := L (e i₀).1.1
  have hLmax_eq : ∀ i : Fin t.rank, (t.dualSymmetrizer i : ℤ) * L (e i).1.1 = Lmax := fun i => by
    rw [heL_const i i₀, hi₀, Nat.cast_one, one_mul]
  have hL_le_Lmax : ∀ u ∈ compRoots b C, L u ≤ Lmax := by
    intro u hu
    obtain ⟨j, hj⟩ := exists_mem_compSupport_rootForm_eq b hu
    have hmul := hLmax_eq (e.symm j)
    rw [e.apply_symm_apply] at hmul
    have hpos_d : 1 ≤ (t.dualSymmetrizer (e.symm j) : ℤ) := by
      have := SimpleDynkinType.dualSymmetrizer_pos t (e.symm j); omega
    have hpos_L : 0 < L j.1.1 := hL_pos j.1.1
    change L u = L j.1.1 at hj
    rw [hj]; nlinarith
  -- Step 2: Pick a root `β ∈ compRoots b C` of maximal length `Lmax` maximizing `b.height`.
  let Slong : Finset ι := Finset.univ.filter fun u => compOfRoot b u = C ∧ L u = Lmax
  have hSlong_ne : Slong.Nonempty :=
    ⟨(e i₀).1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (compOfRoot_of_mem_support b (e i₀).1).trans (e i₀).2, rfl⟩⟩
  obtain ⟨β, hβ_mem, hβ_max⟩ := Finset.exists_max_image Slong b.height hSlong_ne
  have hβC : β ∈ compRoots b C := (Finset.mem_filter.mp hβ_mem).2.1
  have hβL : L β = Lmax := (Finset.mem_filter.mp hβ_mem).2.2
  have hβ_pos : b.IsPos β := by
    have hle := hβ_max (e i₀).1.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (compOfRoot_of_mem_support b (e i₀).1).trans (e i₀).2, rfl⟩)
    rw [b.height_one_of_mem_support (e i₀).1.2] at hle
    rw [RootPairing.Base.isPos_iff]; omega
  -- `β` is dominant: if `P.pairing β j < 0`, then `s_j(β)` has the SAME length `Lmax` and larger height!
  have hβ_dom : ∀ j : b.support, 0 ≤ P.pairing β j.1 := by
    intro j
    by_contra hneg; push Not at hneg
    let β' := P.reflectionPerm j.1 β
    have hβ'C : compOfRoot b β' = C := by
      rw [compOfRoot_reflectionPerm_of_mem_support]; exact hβC
    have hβ'L : L β' = Lmax := by
      change P.RootForm (P.root (P.reflectionPerm j.1 β)) (P.root (P.reflectionPerm j.1 β)) = Lmax
      rw [RootPairing.root_reflectionPerm, P.rootForm_reflection_reflection_apply]
      exact hβL
    have hβ'ht : b.height β < b.height β' := by
      have heq : P.root β' = P.root β + (-P.pairing β j.1) • P.root j.1 := by
        rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply,
          RootPairing.root_coroot'_eq_pairing, neg_smul, sub_eq_add_neg]
      rw [b.height_add_zsmul heq, b.height_one_of_mem_support j.2, smul_eq_mul, mul_one]
      omega
    linarith [hβ_max β' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ'C, hβ'L⟩)]
  -- Step 3: Show `β = θ`!
  have hβ_eq_θ : β = θ := by
    by_contra hne
    -- Since `β` is nonzero and dominant, some `j ∈ C` has `0 < P.pairing β j.1`.
    have hθ_pos_all : ∀ j : compSupport b C, 0 < rootCoeff b θ j.1 :=
      rootCoeff_pos_of_dominant b (highestRootOfComp_mem b C) (isPos_highestRootOfComp b C)
        (pairing_highestRootOfComp_nonneg b C)
    have hform_pos : 0 < P.RootForm (P.root β) (P.root θ) := by
      have hex_pos : ∃ j : compSupport b C, 0 < P.RootForm (P.root β) (P.root j.1.1) := by
        by_contra hall; push Not at hall
        have hself : P.RootForm (P.root β) (P.root β) ≤ 0 := by
          conv_lhs => arg 2; rw [root_eq_sum_rootCoeff b β]
          rw [map_sum]
          refine Finset.sum_nonpos fun l _ => ?_
          rw [map_zsmul, smul_eq_mul]
          by_cases hl : Quotient.mk (cartanSetoid b) l = C
          · exact mul_nonpos_of_nonneg_of_nonpos (rootCoeff_nonneg_of_isPos b hβ_pos l) (hall ⟨l, hl⟩)
          · simp [rootCoeff_eq_zero_of_comp_ne b (by rw [hβC]; exact hl)]
        have hLb : 0 < P.RootForm (P.root β) (P.root β) := hL_pos β
        linarith
      obtain ⟨j₁, hj₁⟩ := hex_pos
      rw [root_eq_sum_rootCoeff b θ, map_sum]
      refine Finset.sum_pos' (fun l _ => ?_) ⟨j₁.1, Finset.mem_univ _, ?_⟩
      · rw [map_zsmul, zsmul_eq_mul]
        have h2 : 2 * P.RootForm (P.root β) (P.root l.1) = P.pairing β l.1 * L l.1 :=
          (P.posRootForm ℤ).toInvariantForm.two_mul_apply_root_root β l.1
        have hnn : 0 ≤ P.RootForm (P.root β) (P.root l.1) := by
          have := mul_nonneg (hβ_dom l) (le_of_lt (hL_pos l.1)); linarith
        exact mul_nonneg (rootCoeff_nonneg_of_isPos b (isPos_highestRootOfComp b C) l) hnn
      · rw [map_zsmul, zsmul_eq_mul]
        exact mul_pos (hθ_pos_all j₁) hj₁
    have hpair_pos : 0 < P.pairingIn ℤ θ β := by
      have h2 := (P.posRootForm ℤ).toInvariantForm.two_mul_apply_root_root θ β
      change 2 * P.RootForm (P.root θ) (P.root β) = P.pairing θ β * L β at h2
      have hsym : P.RootForm (P.root θ) (P.root β) = P.RootForm (P.root β) (P.root θ) :=
        P.rootForm_symmetric.eq _ _
      have hp : P.pairingIn ℤ θ β = P.pairing θ β := P.algebraMap_pairingIn ℤ θ β
      have hLb := hL_pos β
      nlinarith
    obtain ⟨γ, hγ⟩ := P.root_sub_root_mem_of_pairingIn_pos hpair_pos (Ne.symm hne)
    have hht_γ : 0 < b.height γ := by
      have hge : b.height β ≤ b.height θ := height_le_highestRootOfComp b hβC
      have hne0 := b.height_ne_zero γ
      rw [b.height_sub hγ] at hne0 ⊢
      omega
    have hγ_pos : b.IsPos γ := hht_γ
    have hform_βγ : 0 ≤ P.RootForm (P.root β) (P.root γ) := by
      rw [root_eq_sum_rootCoeff b γ, map_sum]
      refine Finset.sum_nonneg fun l _ => ?_
      rw [map_zsmul, zsmul_eq_mul]
      have h2 := (P.posRootForm ℤ).toInvariantForm.two_mul_apply_root_root β l.1
      change 2 * P.RootForm (P.root β) (P.root l.1) = P.pairing β l.1 * L l.1 at h2
      have hnn : 0 ≤ P.RootForm (P.root β) (P.root l.1) := by
        have := mul_nonneg (hβ_dom l) (le_of_lt (hL_pos l.1)); linarith
      exact mul_nonneg (rootCoeff_nonneg_of_isPos b hγ_pos l) hnn
    have hθ_eq : P.root θ = P.root β + P.root γ := eq_add_of_sub_eq' hγ.symm
    have hLθ_gt : Lmax < L θ := by
      have hsym : P.RootForm (P.root γ) (P.root β) = P.RootForm (P.root β) (P.root γ) :=
        P.rootForm_symmetric.eq _ _
      have hexp : L θ = L β + 2 * P.RootForm (P.root β) (P.root γ) + L γ := by
        change P.RootForm (P.root θ) (P.root θ) = _
        rw [hθ_eq]
        simp only [map_add, LinearMap.add_apply, hsym]
        change L β + P.RootForm (P.root β) (P.root γ) + (P.RootForm (P.root β) (P.root γ) + L γ) = _
        ring
      linarith [hL_pos γ, hβL]
    linarith [hL_le_Lmax θ (highestRootOfComp_mem b C)]
  -- Step 4: Apply `SimpleDynkinType.eq_highestCorootCoeff_of_dominant` to `corootCoeff` of `θ`!
  have hθL : L θ = Lmax := hβ_eq_θ ▸ hβL
  have hθ_dom : ∀ j : b.support, 0 ≤ P.pairing θ j.1 := pairing_highestRootOfComp_nonneg b C
  have hθ_pos_r : ∀ i : Fin t.rank, 0 < rootCoeff b θ (e i).1 := fun i =>
    rootCoeff_pos_of_dominant b (highestRootOfComp_mem b C) (isPos_highestRootOfComp b C) hθ_dom (e i)
  have hrel_i : ∀ i : Fin t.rank,
      rootCoeff b θ (e i).1 = (t.dualSymmetrizer i : ℤ) * corootCoeff b θ (e i).1 := by
    intro i
    have h1 := rootForm_mul_corootCoeff b θ (e i).1
    change L θ * corootCoeff b θ (e i).1 = rootCoeff b θ (e i).1 * L (e i).1.1 at h1
    rw [hθL, ← hLmax_eq i] at h1
    have hLi : L (e i).1.1 ≠ 0 := ne_of_gt (hL_pos (e i).1.1)
    exact (mul_right_cancel₀ hLi (by linarith)).symm
  let m' : Fin t.rank → ℕ := fun i => (corootCoeff b θ (e i).1).toNat
  have hm'_eq : ∀ i : Fin t.rank, (m' i : ℤ) = corootCoeff b θ (e i).1 := fun i =>
    Int.toNat_of_nonneg (corootCoeff_nonneg_of_isPos b (isPos_highestRootOfComp b C) (e i).1)
  have hm'_pos : ∀ i : Fin t.rank, 0 < m' i := fun i => by
    have h1 := hrel_i i
    have h2 := hθ_pos_r i
    have h3 : (0 : ℤ) < (t.dualSymmetrizer i : ℤ) := Nat.cast_pos.mpr (SimpleDynkinType.dualSymmetrizer_pos t i)
    have h4 := hm'_eq i
    have h5 : (0 : ℤ) < (m' i : ℤ) := by nlinarith
    exact Nat.cast_pos.mp h5
  have hsum_comp_eq : ∀ f : b.support → ℤ,
      (∀ l : b.support, Quotient.mk (cartanSetoid b) l ≠ C → f l = 0) →
      ∑ l : b.support, f l = ∑ i : Fin t.rank, f (e i).1 := by
    intro f hf
    let S : Finset b.support := Finset.univ.filter fun l => Quotient.mk (cartanSetoid b) l = C
    rw [← Finset.sum_subset (Finset.subset_univ S) fun l _ hl => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      exact hf l hl]
    symm
    exact Finset.sum_bij (fun i _ => (e i).1)
      (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e i).2⟩)
      (fun i₁ _ i₂ _ h => e.injective (Subtype.ext h))
      (fun l hl => ⟨e.symm ⟨l, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _, by simp⟩)
      (fun _ _ => rfl)
  have hpair_mulVec : ∀ j : Fin t.rank,
      P.pairing θ (e j).1.1 = (t.dualSymmetrizer j : ℤ) *
        (t.cartanMatrix *ᵥ fun i => (m' i : ℤ)) j := by
    intro j
    rw [← RootPairing.root_coroot_eq_pairing, root_eq_sum_rootCoeff b θ, map_sum,
      LinearMap.sum_apply]
    simp only [map_zsmul, LinearMap.smul_apply, smul_eq_mul, RootPairing.root_coroot_eq_pairing]
    rw [hsum_comp_eq (fun l => rootCoeff b θ l * P.pairing l.1 (e j).1.1) (fun l hl => by
      have h0 : rootCoeff b θ l = 0 :=
        rootCoeff_eq_zero_of_comp_ne b (by dsimp only [θ]; rw [highestRootOfComp_mem b C]; exact hl)
      rw [h0, zero_mul])]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hrel_i i, hC_eq i j, hm'_eq i]
    have hsym := SimpleDynkinType.dualSymmetrizer_mul_cartanMatrix_symm ht i j
    calc ((t.dualSymmetrizer i : ℤ) * corootCoeff b θ (e i).1) * t.cartanMatrix i j
        = ((t.dualSymmetrizer i : ℤ) * t.cartanMatrix i j) * corootCoeff b θ (e i).1 := by ring
      _ = ((t.dualSymmetrizer j : ℤ) * t.cartanMatrix j i) * corootCoeff b θ (e i).1 := by rw [hsym]
      _ = (t.dualSymmetrizer j : ℤ) * (t.cartanMatrix j i * corootCoeff b θ (e i).1) := by ring
  have hm'_dom : ∀ j : Fin t.rank, 0 ≤ (t.cartanMatrix *ᵥ fun i => (m' i : ℤ)) j := by
    intro j
    have h1 := hθ_dom (e j).1
    rw [hpair_mulVec j] at h1
    have hd : (0 : ℤ) < (t.dualSymmetrizer j : ℤ) := Nat.cast_pos.mpr (SimpleDynkinType.dualSymmetrizer_pos t j)
    exact nonneg_of_mul_nonneg_right h1 hd
  have hm'_norm : (fun i => (m' i : ℤ)) ⬝ᵥ
      (diagonal (fun i => (t.dualSymmetrizer i : ℤ)) * t.cartanMatrix) *ᵥ
        (fun i => (m' i : ℤ)) = 2 := by
    have hstep : ∀ j : Fin t.rank,
        ((diagonal (fun i => (t.dualSymmetrizer i : ℤ)) * t.cartanMatrix) *ᵥ
          (fun i => (m' i : ℤ))) j = P.pairing θ (e j).1.1 := by
      intro j
      rw [hpair_mulVec j]
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum, mul_assoc]
    simp only [dotProduct, hstep]
    simp only [hm'_eq]
    have hcor_zero : ∀ l : b.support, Quotient.mk (cartanSetoid b) l ≠ C →
        corootCoeff b θ l * P.pairing θ l.1 = 0 := fun l hl => by
      have hrel := rootForm_mul_corootCoeff b θ l
      have h0 : rootCoeff b θ l = 0 :=
        rootCoeff_eq_zero_of_comp_ne b (by dsimp only [θ]; rw [highestRootOfComp_mem b C]; exact hl)
      rw [h0, zero_mul] at hrel
      have hLne : P.RootForm (P.root θ) (P.root θ) ≠ 0 := ne_of_gt (hL_pos θ)
      rw [(mul_eq_zero.mp hrel).resolve_left hLne, zero_mul]
    rw [← hsum_comp_eq (fun l => corootCoeff b θ l * P.pairing θ l.1) hcor_zero]
    have h2 : P.pairing θ θ = 2 := P.pairing_same θ
    rw [← h2, ← RootPairing.root_coroot_eq_pairing, coroot_eq_sum_corootCoeff b θ, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_zsmul, smul_eq_mul, RootPairing.root_coroot_eq_pairing]
  have hm'_eq_highest : m' = t.highestCorootCoeff :=
    SimpleDynkinType.eq_highestCorootCoeff_of_dominant ht m' hm'_pos hm'_dom hm'_norm
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [← hm'_eq i, hm'_eq_highest]
  · rw [hrel_i i, ← hm'_eq i, hm'_eq_highest, ← Nat.cast_mul,
      SimpleDynkinType.dualSymmetrizer_mul_highestCorootCoeff ht i]

/-- Every root `γ ∈ compRoots b C` is bounded coordinatewise by `highestRootOfComp b C`. -/
theorem rootCoeff_le_highestRootOfComp [P.IsReduced] {C : Component b} {γ : ι}
    (hγC : γ ∈ compRoots b C) (j : b.support) :
    rootCoeff b γ j ≤ rootCoeff b (highestRootOfComp b C) j := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  let θ := highestRootOfComp b C
  have hθC : θ ∈ compRoots b C := highestRootOfComp_mem b C
  have hθ_pos : b.IsPos θ := isPos_highestRootOfComp b C
  have hθ_dom : ∀ l : b.support, 0 ≤ P.pairing θ l.1 := pairing_highestRootOfComp_nonneg b C
  -- If `γ` is negative, `rootCoeff b γ j ≤ 0 ≤ rootCoeff b θ j`.
  by_cases hγ_pos : b.IsPos γ
  · -- Strong induction on `(b.height θ - b.height γ).toNat`.
    suffices hrec : ∀ d : ℕ, ∀ u : ι, u ∈ compRoots b C → b.IsPos u →
        (b.height θ - b.height u).toNat = d →
        ∀ l : b.support, rootCoeff b u l ≤ rootCoeff b θ l from
      hrec (b.height θ - b.height γ).toNat γ hγC hγ_pos rfl j
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro u huC hu_pos hd l
      by_cases huθ : u = θ
      · subst huθ; exact le_rfl
      · by_cases hdom : ∀ m : b.support, 0 ≤ P.pairing u m.1
        · -- `u` is dominant and positive in `C`, hence `0 < RootForm(θ, u)`, hence `0 < P.pairing θ u`,
          -- hence `δ := θ - u` is a positive root!
          have hu_pos_all : ∀ m : compSupport b C, 0 < rootCoeff b u m.1 :=
            rootCoeff_pos_of_dominant b huC hu_pos hdom
          have hL_pos : ∀ a : ι, 0 < P.RootForm (P.root a) (P.root a) := fun a => by
            obtain ⟨s, hs, hseq⟩ := (P.posRootForm ℤ).exists_pos_eq a
            have : P.RootForm (P.root a) (P.root a) = s := by
              simpa [RootPairing.posRootForm] using hseq.symm
            omega
          have hform_pos : 0 < P.RootForm (P.root θ) (P.root u) := by
            have hex_pos : ∃ m : compSupport b C, 0 < P.RootForm (P.root θ) (P.root m.1.1) := by
              by_contra hall; push Not at hall
              have hself : P.RootForm (P.root θ) (P.root θ) ≤ 0 := by
                conv_lhs => arg 2; rw [root_eq_sum_rootCoeff b θ]
                rw [map_sum]
                refine Finset.sum_nonpos fun m _ => ?_
                rw [map_zsmul, smul_eq_mul]
                by_cases hm : Quotient.mk (cartanSetoid b) m = C
                · exact mul_nonpos_of_nonneg_of_nonpos (rootCoeff_nonneg_of_isPos b hθ_pos m) (hall ⟨m, hm⟩)
                · simp [rootCoeff_eq_zero_of_comp_ne b (by rw [hθC]; exact hm)]
              linarith [hL_pos θ]
            obtain ⟨m₁, hm₁⟩ := hex_pos
            rw [root_eq_sum_rootCoeff b u, map_sum]
            refine Finset.sum_pos' (fun m _ => ?_) ⟨m₁.1, Finset.mem_univ _, ?_⟩
            · rw [map_zsmul, zsmul_eq_mul]
              have h2 := (P.posRootForm ℤ).toInvariantForm.two_mul_apply_root_root θ m.1
              change 2 * P.RootForm (P.root θ) (P.root m.1) =
                P.pairing θ m.1 * P.RootForm (P.root m.1) (P.root m.1) at h2
              have hnn : 0 ≤ P.RootForm (P.root θ) (P.root m.1) := by
                have := mul_nonneg (hθ_dom m) (le_of_lt (hL_pos m.1)); linarith
              exact mul_nonneg (rootCoeff_nonneg_of_isPos b hu_pos m) hnn
            · rw [map_zsmul, zsmul_eq_mul]
              exact mul_pos (hu_pos_all m₁) hm₁
          have hpair_pos : 0 < P.pairingIn ℤ θ u := by
            have h2 := (P.posRootForm ℤ).toInvariantForm.two_mul_apply_root_root θ u
            change 2 * P.RootForm (P.root θ) (P.root u) =
              P.pairing θ u * P.RootForm (P.root u) (P.root u) at h2
            have hp : P.pairingIn ℤ θ u = P.pairing θ u := P.algebraMap_pairingIn ℤ θ u
            have hLu := hL_pos u
            nlinarith
          obtain ⟨δ, hδ⟩ := P.root_sub_root_mem_of_pairingIn_pos hpair_pos (Ne.symm huθ)
          have hht_δ : 0 < b.height δ := by
            have hle : b.height u ≤ b.height θ := height_le_highestRootOfComp b huC
            have hne0 := b.height_ne_zero δ
            rw [b.height_sub hδ] at hne0 ⊢
            omega
          have hδ_pos : b.IsPos δ := hht_δ
          have hθ_eq : P.root θ = P.root u + P.root δ := eq_add_of_sub_eq' hδ.symm
          have hadd := rootCoeff_add b hθ_eq l
          have hnn := rootCoeff_nonneg_of_isPos b hδ_pos l
          omega
        · -- `u` is not dominant: find `m ∈ b.support` with `P.pairing u m < 0`, so `u + m` is a root!
          push Not at hdom
          obtain ⟨m, hm_neg⟩ := hdom
          have hm_neg' : P.pairingIn ℤ u m.1 < 0 := by
            have hp : P.pairingIn ℤ u m.1 = P.pairing u m.1 := P.algebraMap_pairingIn ℤ _ _
            omega
          have hne_neg : P.root u ≠ -P.root m.1 := by
            intro heq
            letI := P.indexNeg
            have hidx : u = -m.1 := P.root.injective (by simpa using heq)
            have h1 : b.height u = -b.height m.1 := by rw [hidx, b.height_reflectionPerm_self]
            rw [b.height_one_of_mem_support m.2] at h1
            have : 0 < b.height u := hu_pos
            omega
          obtain ⟨w, hw⟩ := P.root_add_root_mem_of_pairingIn_neg hm_neg' hne_neg
          have hmC : Quotient.mk (cartanSetoid b) m = C := by
            by_contra hneC
            have hp0 := pairing_eq_zero_of_compOfRoot_ne b (i := u) (j := m.1) (by
              rw [huC, compOfRoot_of_mem_support]; exact Ne.symm hneC)
            omega
          have hwC : w ∈ compRoots b C := by
            have hw_m : rootCoeff b w m ≠ 0 := by
              rw [rootCoeff_add b hw m, rootCoeff_of_mem_support]
              have hnn := rootCoeff_nonneg_of_isPos b hu_pos m
              simp; omega
            exact (compOfRoot_eq_of_rootCoeff_ne_zero b hw_m).symm.trans hmC
          have hw_pos : b.IsPos w := hu_pos.add (b.isPos_of_mem_support m.2) hw
          have hht_w : b.height w = b.height u + 1 := by
            rw [b.height_add hw, b.height_one_of_mem_support m.2]
          have hle_u : b.height u ≤ b.height θ := height_le_highestRootOfComp b huC
          have hle_w : b.height w ≤ b.height θ := height_le_highestRootOfComp b hwC
          have hd_lt : (b.height θ - b.height w).toNat < d := by omega
          have hle_wl := ih _ hd_lt w hwC hw_pos rfl l
          have hadd := rootCoeff_add b hw l
          have hmn : 0 ≤ rootCoeff b m.1 l := by
            rw [rootCoeff_of_mem_support]; split_ifs <;> omega
          omega
  · letI := P.indexNeg
    have hneg_pos : b.IsPos (-γ) := (RootPairing.Base.IsPos.neg_iff_not b γ).mpr hγ_pos
    have h1 := rootCoeff_nonneg_of_isPos b hneg_pos j
    change 0 ≤ rootCoeff b (P.reflectionPerm γ γ) j at h1
    rw [rootCoeff_neg] at h1
    have h2 := rootCoeff_nonneg_of_isPos b hθ_pos j
    dsimp only [θ] at h2 ⊢
    omega

/-! ### Connection index `|P(Φ) ⧸ ℤΦ| = |det C_Φ|` and torsion divisibility -/

section ConnectionIndex

/-- The Cartan determinant factors as the product of the determinants of its irreducible
components. -/
theorem det_cartanMatrix_eq_prod_comp [DecidableEq ι] :
    letI : Fintype (Component b) := Fintype.ofFinite _
    b.cartanMatrix.det = ∏ C : Component b, (compDynkinType b C).cartanMatrix.det := by
  letI : Fintype (Component b) := Fintype.ofFinite _
  letI : DecidableEq (Component b) := Classical.decEq _
  have hsub : ∀ S : Finset (Component b),
      (b.cartanMatrix.submatrix (fun i : {x : b.support // Quotient.mk (cartanSetoid b) x ∈ S} => i.1)
        (fun i : {x : b.support // Quotient.mk (cartanSetoid b) x ∈ S} => i.1)).det =
        ∏ C ∈ S, (compCartan b C).det := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      haveI : IsEmpty {x : b.support // Quotient.mk (cartanSetoid b) x ∈ (∅ : Finset (Component b))} :=
        ⟨fun x => Finset.notMem_empty _ x.2⟩
      rw [Matrix.det_isEmpty, Finset.prod_empty]
    | @insert C S hC ih =>
      let e : compSupport b C ⊕ {x : b.support // Quotient.mk (cartanSetoid b) x ∈ S} ≃
          {x : b.support // Quotient.mk (cartanSetoid b) x ∈ insert C S} :=
        { toFun := fun
            | Sum.inl i => ⟨i.1, Finset.mem_insert.mpr (Or.inl i.2)⟩
            | Sum.inr i => ⟨i.1, Finset.mem_insert.mpr (Or.inr i.2)⟩
          invFun := fun i =>
            if h : Quotient.mk (cartanSetoid b) i.1 = C then Sum.inl ⟨i.1, h⟩
            else Sum.inr ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
          left_inv := fun
            | Sum.inl ⟨x, hx⟩ => by simp [hx]
            | Sum.inr ⟨x, hx⟩ => by
              have hne : Quotient.mk (cartanSetoid b) x ≠ C := fun h => hC (h ▸ hx)
              simp [hne]
          right_inv := fun ⟨x, hx⟩ => by
            by_cases h : Quotient.mk (cartanSetoid b) x = C <;> simp [h] }
      have hre : (b.cartanMatrix.submatrix
            (fun i : {x : b.support // Quotient.mk (cartanSetoid b) x ∈ insert C S} => i.1)
            (fun i : {x : b.support // Quotient.mk (cartanSetoid b) x ∈ insert C S} => i.1)).det =
          ((b.cartanMatrix.submatrix
            (fun i : {x : b.support // Quotient.mk (cartanSetoid b) x ∈ insert C S} => i.1)
            (fun i : {x : b.support // Quotient.mk (cartanSetoid b) x ∈ insert C S} => i.1)).submatrix e e).det := by
        rw [Matrix.det_submatrix_equiv_self]
      rw [hre]
      have hblk : (b.cartanMatrix.submatrix
            (fun i : {x : b.support // Quotient.mk (cartanSetoid b) x ∈ insert C S} => i.1)
            (fun i : {x : b.support // Quotient.mk (cartanSetoid b) x ∈ insert C S} => i.1)).submatrix e e =
          Matrix.fromBlocks (compCartan b C) 0 0
            (b.cartanMatrix.submatrix
              (fun i : {x : b.support // Quotient.mk (cartanSetoid b) x ∈ S} => i.1)
              (fun i : {x : b.support // Quotient.mk (cartanSetoid b) x ∈ S} => i.1)) := by
        ext i j
        cases i with
        | inl i =>
          cases j with
          | inl j => rfl
          | inr j =>
            simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, e]
            by_contra hne
            have hrel : cartanRel b i.1 j.1 := Relation.ReflTransGen.single hne
            exact hC (i.2.symm.trans (Quotient.sound hrel) ▸ j.2)
        | inr i =>
          cases j with
          | inl j =>
            simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, e]
            by_contra hne
            have hrel : cartanRel b i.1 j.1 := Relation.ReflTransGen.single hne
            exact hC (j.2.symm.trans (Quotient.sound hrel).symm ▸ i.2)
          | inr j => rfl
      rw [hblk, Matrix.det_fromBlocks_zero₂₁, ih, Finset.prod_insert hC]
  let eAll : {x : b.support // Quotient.mk (cartanSetoid b) x ∈ (Finset.univ : Finset (Component b))} ≃
      b.support :=
    { toFun := Subtype.val
      invFun := fun i => ⟨i, Finset.mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hall : b.cartanMatrix.det =
      (b.cartanMatrix.submatrix (fun i : {x : b.support // Quotient.mk (cartanSetoid b) x ∈ (Finset.univ : Finset (Component b))} => i.1)
        (fun i : {x : b.support // Quotient.mk (cartanSetoid b) x ∈ (Finset.univ : Finset (Component b))} => i.1)).det := by
    rw [← Matrix.det_submatrix_equiv_self eAll]
    rfl
  rw [hall, hsub Finset.univ]
  refine Finset.prod_congr rfl fun C _ => ?_
  rw [← compCartan_submatrix_compEquiv b C, Matrix.det_submatrix_equiv_self]

/-- The weight lattice `P(Φ) = Hom_ℤ(ℤΦ^∨, ℤ)` attached to a `RootDatum P`. -/
abbrev WeightLattice (P : RootDatum ι X Y) := Module.Dual ℤ (P.corootSpan ℤ)

/-- The canonical pairing map `X →ₗ[ℤ] P(Φ)` sending `x` to `(y ↦ ⟨x, y⟩)` on `ℤΦ^∨`. -/
def toWeightLattice (P : RootDatum ι X Y) : X →ₗ[ℤ] WeightLattice P where
  toFun x := (P.toLinearMap x).comp (P.corootSpan ℤ).subtype
  map_add' x₁ x₂ := by ext ⟨y, _⟩; simp
  map_smul' r x := by ext ⟨y, _⟩; simp

/-- The image of the root lattice `ℤΦ` inside the weight lattice `P(Φ)`. -/
def rootSubmoduleInWeight (P : RootDatum ι X Y) : Submodule ℤ (WeightLattice P) :=
  (P.rootSpan ℤ).map (toWeightLattice P)

include b in
lemma toWeightLattice_injOn_rootSpan :
    Function.Injective ((toWeightLattice P).domRestrict (P.rootSpan ℤ)) := by
  letI : DecidableEq ι := Classical.decEq _
  have hdet : b.cartanMatrix.det ≠ 0 :=
    (isFiniteCartan_cartanMatrix_of_rootDatum P b).det_ne_zero
  intro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ h
  suffices h0 : x₁ - x₂ = 0 by exact Subtype.ext (sub_eq_zero.mp h0)
  have hmem : x₁ - x₂ ∈ P.rootSpan ℤ := Submodule.sub_mem _ hx₁ hx₂
  let v : b.support → ℤ := fun i => b.toWeightBasisInt.repr ⟨x₁ - x₂, hmem⟩ i
  have hv_eq : x₁ - x₂ = ∑ i : b.support, v i • P.root i := by
    have hsum := b.toWeightBasisInt.sum_repr ⟨x₁ - x₂, hmem⟩
    have hcoe := congrArg Subtype.val hsum
    simpa only [v, Submodule.coe_sum, SetLike.val_smul, RootPairing.Base.coe_toWeightBasisInt_apply]
      using hcoe.symm
  have hMv : b.cartanMatrixᵀ *ᵥ v = 0 := by
    funext j
    have hj : toWeightLattice P (x₁ - x₂) (P.flip.rootSpanMem ℤ j.1) = 0 := by
      rw [map_sub]
      change toWeightLattice P x₁ (P.flip.rootSpanMem ℤ j.1) -
        toWeightLattice P x₂ (P.flip.rootSpanMem ℤ j.1) = 0
      rw [sub_eq_zero]
      exact congrArg (fun f => f (P.flip.rootSpanMem ℤ j.1)) h
    change P.toLinearMap (x₁ - x₂) (P.coroot j.1) = 0 at hj
    rw [hv_eq, map_sum, LinearMap.sum_apply] at hj
    simp only [map_zsmul, LinearMap.smul_apply, smul_eq_mul, RootPairing.root_coroot_eq_pairing] at hj
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, RootPairing.Base.cartanMatrix,
      RootPairing.Base.cartanMatrixIn_def, Pi.zero_apply]
    have hcongr : ∑ x : b.support, P.pairingIn ℤ x.1 j.1 * v x =
        ∑ x : b.support, v x * P.pairing x.1 j.1 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have hp : P.pairingIn ℤ x.1 j.1 = P.pairing x.1 j.1 := P.algebraMap_pairingIn ℤ _ _
      rw [hp, mul_comm]
    rw [hcongr]
    exact hj
  have hdetT : b.cartanMatrixᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hv0 : v = 0 := by
    have hadj := congrArg (b.cartanMatrixᵀ.adjugate *ᵥ ·) hMv
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hadj
    funext i
    have hi := congrFun hadj i
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi
    exact (mul_eq_zero.mp hi).resolve_left hdetT
  rw [hv_eq]
  exact Finset.sum_eq_zero fun i _ => by
    have hi : v i = 0 := congrFun hv0 i
    rw [hi, zero_smul]

/-- **Connection index theorem**: the quotient `P(Φ) ⧸ ℤΦ` is finite of cardinality
`|det C_Φ| = ∏ C, |det C_C|`. -/
theorem natCard_weightQuot_eq_natAbs_det [DecidableEq ι] :
    Nat.card (WeightLattice P ⧸ rootSubmoduleInWeight P) = b.cartanMatrix.det.natAbs := by
  let bW : Module.Basis b.support ℤ (WeightLattice P) := b.flip.toWeightBasisInt.dualBasis
  let eQ : P.rootSpan ℤ ≃ₗ[ℤ] rootSubmoduleInWeight P :=
    LinearEquiv.ofInjective ((toWeightLattice P).domRestrict (P.rootSpan ℤ))
      (toWeightLattice_injOn_rootSpan b) |>.trans
      (LinearEquiv.ofEq _ _ (by
        ext y; simp [rootSubmoduleInWeight, LinearMap.mem_range, Submodule.mem_map]))
  let bQ : Module.Basis b.support ℤ (rootSubmoduleInWeight P) := b.toWeightBasisInt.map eQ
  have hcard := (Submodule.natAbs_det_basis_change bW (rootSubmoduleInWeight P) bQ).symm
  rw [hcard]
  have hdet_eq : bW.det ((↑) ∘ bQ) = b.cartanMatrix.det := by
    rw [Module.Basis.det_apply]
    have hmat : bW.toMatrix ((↑) ∘ bQ) = b.cartanMatrixᵀ := by
      ext i j
      rw [Module.Basis.toMatrix_apply, Function.comp_apply]
      have heQ_val : ∀ x : P.rootSpan ℤ, (eQ x).1 = toWeightLattice P x.1 := fun _ => rfl
      change (bW.repr (eQ (b.toWeightBasisInt j)).1) i = b.cartanMatrixᵀ i j
      rw [heQ_val]
      dsimp only [bW]
      erw [Module.Basis.dualBasis_repr]
      change P.toLinearMap (b.toWeightBasisInt j).1 (b.flip.toWeightBasisInt i).1 = b.cartanMatrixᵀ i j
      rw [RootPairing.Base.coe_toWeightBasisInt_apply]
      erw [RootPairing.Base.coe_toWeightBasisInt_apply]
      change P.toLinearMap (P.root j.1) (P.coroot i.1) = b.cartanMatrixᵀ i j
      rw [RootPairing.root_coroot_eq_pairing, Matrix.transpose_apply]
      exact (P.algebraMap_pairingIn ℤ j.1 i.1).symm
    rw [hmat, Matrix.det_transpose]
  rw [hdet_eq]

include b in
lemma finite_weightQuot : Finite (WeightLattice P ⧸ rootSubmoduleInWeight P) := by
  haveI : DecidableEq ι := Classical.decEq _
  have hcard := natCard_weightQuot_eq_natAbs_det b
  have hne : Nat.card (WeightLattice P ⧸ rootSubmoduleInWeight P) ≠ 0 := by
    rw [hcard]
    exact Int.natAbs_ne_zero.mpr (isFiniteCartan_cartanMatrix_of_rootDatum P b).det_ne_zero
  exact Nat.finite_of_card_ne_zero hne

/-- The canonical homomorphism `X ⧸ ℤΦ →+ P(Φ) ⧸ ℤΦ` induced by `toWeightLattice P`. -/
def weightQuotMap (P : RootDatum ι X Y) :
    (X ⧸ P.rootSpan ℤ) →+ (WeightLattice P ⧸ rootSubmoduleInWeight P) :=
  (Submodule.mapQ (P.rootSpan ℤ) (rootSubmoduleInWeight P) (toWeightLattice P)
    (fun _ hx => Submodule.mem_map_of_mem hx)).toAddMonoidHom

include b in
/-- `weightQuotMap P` is injective on the torsion subgroup `AddCommGroup.torsion (X ⧸ ℤΦ)` for
ANY finite `RootDatum P` (not necessarily semisimple!). -/
theorem weightQuotMap_injective_on_torsion :
    Function.Injective ((weightQuotMap P).comp (AddCommGroup.torsion (X ⧸ P.rootSpan ℤ)).subtype) := by
  haveI : Module.IsReflexive ℤ X := .of_isPerfPair P.toLinearMap
  have htf : Module.IsTorsionFree ℤ X := inferInstance
  intro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ heq
  suffices hsub : q₁ - q₂ = 0 by exact Subtype.ext (sub_eq_zero.mp hsub)
  have htor : IsOfFinAddOrder (q₁ - q₂) :=
    (AddCommGroup.torsion (X ⧸ P.rootSpan ℤ)).sub_mem hq₁ hq₂
  obtain ⟨n, hn_pos, hn0⟩ : ∃ n : ℕ, 0 < n ∧ n • (q₁ - q₂) = 0 :=
    ⟨addOrderOf (q₁ - q₂), addOrderOf_pos_iff.mpr htor, addOrderOf_nsmul_eq_zero _⟩
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective (P.rootSpan ℤ) (q₁ - q₂)
  rw [← hx] at hn0 ⊢
  have hnx : n • x ∈ P.rootSpan ℤ := by
    rw [← Submodule.Quotient.mk_eq_zero]
    simpa [Submodule.Quotient.mk_smul] using hn0
  have hmap0 : weightQuotMap P (Submodule.Quotient.mk x) = 0 := by
    rw [hx, map_sub, sub_eq_zero]; exact heq
  have hmemQ : toWeightLattice P x ∈ rootSubmoduleInWeight P :=
    (Submodule.Quotient.mk_eq_zero _).mp hmap0
  obtain ⟨r, hr, hrx⟩ := Submodule.mem_map.mp hmemQ
  have hdiff_mem : n • x - n • r ∈ P.rootSpan ℤ :=
    Submodule.sub_mem _ hnx ((P.rootSpan ℤ).nsmul_mem hr n)
  have hdiff_map : toWeightLattice P (n • x - n • r) = 0 := by
    rw [map_sub, map_nsmul, map_nsmul, hrx, sub_self]
  have hdiff0 : (⟨n • x - n • r, hdiff_mem⟩ : P.rootSpan ℤ) = 0 :=
    toWeightLattice_injOn_rootSpan b (by simpa using hdiff_map)
  have hnxr : (n : ℤ) • (x - r) = 0 := by
    have : n • x - n • r = 0 := congrArg Subtype.val hdiff0
    rw [natCast_zsmul, smul_sub]; exact this
  have hxr : x - r = 0 :=
    (smul_eq_zero.mp hnxr).resolve_left (Int.natCast_ne_zero.mpr (ne_of_gt hn_pos))
  rw [Submodule.Quotient.mk_eq_zero, sub_eq_zero.mp hxr]
  exact hr

/-- **Torsion divisibility for any `RootDatum`**: the torsion subgroup of `X ⧸ ℤΦ` is finite and
its order divides `|det C_Φ|`. -/
theorem card_torsion_rootQuot_dvd_det [DecidableEq ι] :
    Finite (AddCommGroup.torsion (X ⧸ P.rootSpan ℤ)) ∧
    Nat.card (AddCommGroup.torsion (X ⧸ P.rootSpan ℤ)) ∣ b.cartanMatrix.det.natAbs := by
  haveI : Finite (WeightLattice P ⧸ rootSubmoduleInWeight P) := finite_weightQuot b
  let f := (weightQuotMap P).comp (AddCommGroup.torsion (X ⧸ P.rootSpan ℤ)).subtype
  have hf : Function.Injective f := weightQuotMap_injective_on_torsion b
  have hfin : Finite (AddCommGroup.torsion (X ⧸ P.rootSpan ℤ)) := Finite.of_injective f hf
  refine ⟨hfin, ?_⟩
  rw [← natCard_weightQuot_eq_natAbs_det b]
  have hcard_range : Nat.card (AddCommGroup.torsion (X ⧸ P.rootSpan ℤ)) = Nat.card f.range :=
    Nat.card_congr (Equiv.ofBijective f.rangeRestrict ⟨fun a b h => hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩)
  rw [hcard_range]
  exact AddSubgroup.card_addSubgroup_dvd_card f.range

/-- **Semisimple divisibility**: if `X ⧸ ℤΦ` is finite, then `|X ⧸ ℤΦ| ∣ |det C_Φ|`. -/
theorem card_rootQuot_dvd_det_of_finite [DecidableEq ι] [Finite (X ⧸ P.rootSpan ℤ)] :
    Nat.card (X ⧸ P.rootSpan ℤ) ∣ b.cartanMatrix.det.natAbs := by
  have heq : Nat.card (X ⧸ P.rootSpan ℤ) = Nat.card (AddCommGroup.torsion (X ⧸ P.rootSpan ℤ)) := by
    refine Nat.card_congr
      { toFun := fun q => ⟨q, isOfFinAddOrder_of_finite q⟩
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [heq]
  exact (card_torsion_rootQuot_dvd_det b).2

/-- If a prime `p` does not divide `|det C_Φ|`, then `X ⧸ ℤΦ` has no `p`-torsion. -/
theorem no_p_torsion_rootQuot_of_not_dvd_det [DecidableEq ι] {p : ℕ} (hp : p.Prime)
    (hndvd : ¬ (p ∣ b.cartanMatrix.det.natAbs)) (q : X ⧸ P.rootSpan ℤ) (hq : p • q = 0) :
    q = 0 := by
  by_contra hq0
  have htor : IsOfFinAddOrder q := isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨p, hp.pos, hq⟩
  have hord_dvd_p : addOrderOf q ∣ p := addOrderOf_dvd_of_nsmul_eq_zero hq
  have hord_ne1 : addOrderOf q ≠ 1 := fun h => hq0 (AddMonoid.addOrderOf_eq_one_iff.mp h)
  have hord_eq : addOrderOf q = p := (hp.eq_one_or_self_of_dvd _ hord_dvd_p).resolve_left hord_ne1
  obtain ⟨hfin, hdvd_det⟩ := card_torsion_rootQuot_dvd_det b
  let qsub : AddCommGroup.torsion (X ⧸ P.rootSpan ℤ) := ⟨q, htor⟩
  have hord_sub : addOrderOf qsub = p := by
    rw [← hord_eq]
    exact (AddSubgroup.addOrderOf_coe qsub).symm
  have hdvd_card : p ∣ Nat.card (AddCommGroup.torsion (X ⧸ P.rootSpan ℤ)) := by
    rw [← hord_sub]
    exact addOrderOf_dvd_natCard qsub
  exact hndvd (dvd_trans hdvd_card hdvd_det)

/-- Dual version: if a prime `p` does not divide `|det C_Φ|`, then `Y ⧸ ℤΦ^∨` has no `p`-torsion. -/
theorem no_p_torsion_corootQuot_of_not_dvd_det [DecidableEq ι] {p : ℕ} (hp : p.Prime)
    (hndvd : ¬ (p ∣ b.cartanMatrix.det.natAbs)) (q : Y ⧸ P.corootSpan ℤ) (hq : p • q = 0) :
    q = 0 := by
  have hflip_det : b.flip.cartanMatrix.det = b.cartanMatrix.det := by
    rw [← Matrix.det_transpose b.cartanMatrix]
    congr 1
  exact no_p_torsion_rootQuot_of_not_dvd_det b.flip hp (by rwa [hflip_det]) q hq

end ConnectionIndex

end ComponentsAndHighestRoot

/-! ### Part 4: Closed Subsystems, Intrinsic Prime Predicates, and Agreement with Dynkin Tables -/

section ClosedSubsystemsAndPrimes

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- A subset `Ψ ⊆ ι` of roots of a `RootDatum P` is a **closed subsystem** if it is symmetric
(`α ∈ Ψ → -α ∈ Ψ`) and closed under root addition (`α, β ∈ Ψ`, `α + β = γ ∈ Φ` → `γ ∈ Ψ`). -/
structure IsClosedSubsystem (P : RootDatum ι X Y) (Ψ : Set ι) : Prop where
  neg_mem : ∀ {i j : ι}, i ∈ Ψ → P.root j = -P.root i → j ∈ Ψ
  add_mem : ∀ {i j k : ι}, i ∈ Ψ → j ∈ Ψ → P.root k = P.root i + P.root j → k ∈ Ψ

/-- The `ℤ`-span of the roots in a subset `Ψ ⊆ ι`. -/
def subsystemRootSpan (P : RootDatum ι X Y) (Ψ : Set ι) : Submodule ℤ X :=
  Submodule.span ℤ (P.root '' Ψ)

/-- The `ℤ`-span of the coroots in a subset `Ψ ⊆ ι`. -/
def subsystemCorootSpan (P : RootDatum ι X Y) (Ψ : Set ι) : Submodule ℤ Y :=
  Submodule.span ℤ (P.coroot '' Ψ)

variable [Finite ι]

/-- **Intrinsic definition of bad prime** of a finite reduced `RootDatum P`: a prime `p` dividing
some simple-root coefficient of the highest root of some irreducible component of a base `b`. -/
def IsBadPrimeRootDatum (P : RootDatum ι X Y) [P.IsReduced] (p : ℕ) : Prop :=
  p.Prime ∧ ∃ (b : P.Base) (C : Component b) (j : compSupport b C),
    (p : ℤ) ∣ rootCoeff b (highestRootOfComp b C) j.1

/-- **Good characteristic** for a finite reduced `RootDatum P`: `p` is not a bad prime. It is meant for `p = 0` or `p` prime;
as defined it also holds for `1` and for every composite number, so theorems must assume that `p` is prime where this matters. -/
def IsGoodCharRootDatum (P : RootDatum ι X Y) [P.IsReduced] (p : ℕ) : Prop :=
  ¬ IsBadPrimeRootDatum P p

/-- **Very good characteristic** for a finite reduced `RootDatum P`, for `p = 0` or `p` prime (see `IsGoodCharRootDatum`): `p` is
good and, if `p ≠ 0`, does not divide `|det C_Φ|` for a base `b` (equivalently for every base `b`,
`p` is very good for every irreducible component `compDynkinType b C`). -/
def IsVeryGoodCharRootDatum (P : RootDatum ι X Y) [P.IsReduced] (p : ℕ) : Prop :=
  IsGoodCharRootDatum P p ∧
    (p = 0 ∨ ∀ (b : P.Base) (C : Component b), ¬ (p ∣ (compDynkinType b C).cartanMatrix.det.natAbs))

/-- **Intrinsic definition of torsion prime of the root system `Φ`** (i.e., of the simply
connected group): a prime `p` dividing some simple-coroot coefficient of `θ^∨` (the coroot of
the highest root `θ`) of some irreducible component. -/
def IsTorsionPrimeRootSystem (P : RootDatum ι X Y) [P.IsReduced] (p : ℕ) : Prop :=
  p.Prime ∧ ∃ (b : P.Base) (C : Component b) (j : compSupport b C),
    (p : ℤ) ∣ corootCoeff b (highestRootOfComp b C) j.1

/-- **Intrinsic definition of torsion prime of the `RootDatum P`** (Steinberg 1975): a prime `p`
that is either a torsion prime of the root system `Φ` OR divides the order of a torsion element
of `Y ⧸ ℤΦ^∨` (i.e., `Y ⧸ ℤΦ^∨` has `p`-torsion). -/
def IsTorsionPrimeRootDatum (P : RootDatum ι X Y) [P.IsReduced] (p : ℕ) : Prop :=
  p.Prime ∧ (IsTorsionPrimeRootSystem P p ∨ ∃ q : Y ⧸ P.corootSpan ℤ, q ≠ 0 ∧ p • q = 0)

/-! #### Agreement with `SimpleDynkinType` tables on every irreducible component -/

variable {P : RootDatum ι X Y}

/-- For a fixed base `b` and component `C`, `p` divides a simple-root coefficient of
`highestRootOfComp b C` iff `(compDynkinType b C).IsBadPrime p`. -/
theorem comp_isBadPrime_iff [P.IsReduced] (b : P.Base) (C : Component b) {p : ℕ} (hp : p.Prime) :
    (∃ j : compSupport b C, (p : ℤ) ∣ rootCoeff b (highestRootOfComp b C) j.1) ↔
      (compDynkinType b C).IsBadPrime p := by
  have hht := (highestRootOfComp_coeffs_eq b C).2
  rw [SimpleDynkinType.isBadPrime_iff_exists_dvd_highestRootCoeff (compDynkinType_isCanonical b C) hp]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨(compEquiv b C).symm j, ?_⟩
    have h1 := hht ((compEquiv b C).symm j)
    rw [(compEquiv b C).apply_symm_apply] at h1
    rw [h1] at hj
    exact Int.ofNat_dvd.mp hj
  · rintro ⟨i, hi⟩
    refine ⟨compEquiv b C i, ?_⟩
    rw [hht i]
    exact Int.ofNat_dvd.mpr hi

/-- For a fixed base `b` and component `C`, `p` divides a simple-coroot coefficient of
`(highestRootOfComp b C)^∨` iff `(compDynkinType b C).IsTorsionPrime p`. -/
theorem comp_isTorsionPrime_iff [P.IsReduced] (b : P.Base) (C : Component b) {p : ℕ} (hp : p.Prime) :
    (∃ j : compSupport b C, (p : ℤ) ∣ corootCoeff b (highestRootOfComp b C) j.1) ↔
      (compDynkinType b C).IsTorsionPrime p := by
  have hht := (highestRootOfComp_coeffs_eq b C).1
  rw [SimpleDynkinType.isTorsionPrime_iff_exists_dvd_highestCorootCoeff (compDynkinType_isCanonical b C) hp]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨(compEquiv b C).symm j, ?_⟩
    have h1 := hht ((compEquiv b C).symm j)
    rw [(compEquiv b C).apply_symm_apply] at h1
    rw [h1] at hj
    exact Int.ofNat_dvd.mp hj
  · rintro ⟨i, hi⟩
    refine ⟨compEquiv b C i, ?_⟩
    rw [hht i]
    exact Int.ofNat_dvd.mpr hi

/-- If `p` is very good for `P`, then for every base `b` and every component `C`,
`(compDynkinType b C).IsVeryGoodChar p`, and if `p` is prime then `¬ (p ∣ b.cartanMatrix.det.natAbs)`. -/
theorem isVeryGoodChar_comp_of_isVeryGoodCharRootDatum [P.IsReduced] {p : ℕ} (hp : p.Prime)
    (hvg : IsVeryGoodCharRootDatum P p) (b : P.Base) (C : Component b) :
    (compDynkinType b C).IsVeryGoodChar p := by
  rw [SimpleDynkinType.isVeryGoodChar_iff_isGoodChar_and_not_dvd_det (compDynkinType_isCanonical b C) (Or.inr hp)]
  refine ⟨?_, ?_⟩
  · intro hbad
    apply hvg.1
    exact ⟨hp, b, C, (comp_isBadPrime_iff b C hp).mpr hbad⟩
  · rcases hvg.2 with rfl | hndvd
    · exact absurd rfl hp.ne_zero
    · exact Or.inr (hndvd b C)

theorem not_dvd_det_of_isVeryGoodCharRootDatum [DecidableEq ι] [P.IsReduced] {p : ℕ} (hp : p.Prime)
    (hvg : IsVeryGoodCharRootDatum P p) (b : P.Base) :
    ¬ (p ∣ b.cartanMatrix.det.natAbs) := by
  letI : Fintype (Component b) := Fintype.ofFinite _
  rw [det_cartanMatrix_eq_prod_comp b, Int.natAbs_prod]
  intro hdvd
  have hprod : ∀ S : Finset (Component b),
      p ∣ ∏ C ∈ S, (compDynkinType b C).cartanMatrix.det.natAbs →
        ∃ C ∈ S, p ∣ (compDynkinType b C).cartanMatrix.det.natAbs := by
    classical
    intro S
    induction S using Finset.induction_on with
    | empty => simp [hp.not_dvd_one]
    | @insert C S hC ih =>
      rw [Finset.prod_insert hC]
      intro h
      rcases hp.dvd_mul.mp h with h1 | h2
      · exact ⟨C, Finset.mem_insert_self _ _, h1⟩
      · obtain ⟨C', hC', hdiv⟩ := ih h2
        exact ⟨C', Finset.mem_insert_of_mem hC', hdiv⟩
  obtain ⟨C, _, hC⟩ := hprod Finset.univ hdvd
  rcases hvg.2 with rfl | hndvd
  · exact hp.ne_zero rfl
  · exact hndvd b C hC

/-- For any very good prime `p` of `P`, `X ⧸ ℤΦ` has no `p`-torsion. -/
theorem no_p_torsion_rootQuot_of_isVeryGood [P.IsReduced] [Module.Finite ℤ X]
    {p : ℕ} (hp : p.Prime) (hvg : IsVeryGoodCharRootDatum P p)
    (q : X ⧸ P.rootSpan ℤ) (hq : p • q = 0) : q = 0 := by
  letI : DecidableEq ι := Classical.decEq _
  obtain ⟨b⟩ := nonempty_base_of_rootDatum P
  exact no_p_torsion_rootQuot_of_not_dvd_det b hp (not_dvd_det_of_isVeryGoodCharRootDatum hp hvg b) q hq

/-- For any very good prime `p` of `P`, `Y ⧸ ℤΦ^∨` has no `p`-torsion. -/
theorem no_p_torsion_corootQuot_of_isVeryGood [P.IsReduced] [Module.Finite ℤ X]
    {p : ℕ} (hp : p.Prime) (hvg : IsVeryGoodCharRootDatum P p)
    (q : Y ⧸ P.corootSpan ℤ) (hq : p • q = 0) : q = 0 := by
  letI : DecidableEq ι := Classical.decEq _
  obtain ⟨b⟩ := nonempty_base_of_rootDatum P
  exact no_p_torsion_corootQuot_of_not_dvd_det b hp (not_dvd_det_of_isVeryGoodCharRootDatum hp hvg b) q hq

/-- Every very good prime of `P` is NOT a torsion prime of `P`! -/
theorem not_isTorsionPrimeRootDatum_of_isVeryGood [P.IsReduced] [Module.Finite ℤ X]
    {p : ℕ} (hp : p.Prime) (hvg : IsVeryGoodCharRootDatum P p) :
    ¬ IsTorsionPrimeRootDatum P p := by
  rintro ⟨_, hsys | ⟨q, hq0, hqp⟩⟩
  · obtain ⟨_, b, C, hC⟩ := hsys
    have htor : (compDynkinType b C).IsTorsionPrime p := (comp_isTorsionPrime_iff b C hp).mp hC
    have hbad : (compDynkinType b C).IsBadPrime p :=
      SimpleDynkinType.isTorsionPrime_imp_isBadPrime _ _ htor
    exact hvg.1 ⟨hp, b, C, (comp_isBadPrime_iff b C hp).mpr hbad⟩
  · exact hq0 (no_p_torsion_corootQuot_of_isVeryGood hp hvg q hqp)

end ClosedSubsystemsAndPrimes

/-! ### Group-level prime predicates for a connected reductive group `(G, T)` -/

section ReductiveGroupPrimes

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)

/-- `p` is a bad prime for the connected reductive group `(G, T)`. -/
def IsBadPrimeGroup (p : ℕ) : Prop :=
  letI := finite_rootSet_subtype I hT
  letI := isReduced_reductiveRootDatum I hred hT
  IsBadPrimeRootDatum (reductiveRootDatum I hred hT) p

/-- `p` is a good characteristic for the connected reductive group `(G, T)`. -/
def IsGoodCharGroup (p : ℕ) : Prop :=
  letI := finite_rootSet_subtype I hT
  letI := isReduced_reductiveRootDatum I hred hT
  IsGoodCharRootDatum (reductiveRootDatum I hred hT) p

/-- `p` is a very good characteristic for the connected reductive group `(G, T)`. -/
def IsVeryGoodCharGroup (p : ℕ) : Prop :=
  letI := finite_rootSet_subtype I hT
  letI := isReduced_reductiveRootDatum I hred hT
  IsVeryGoodCharRootDatum (reductiveRootDatum I hred hT) p

/-- `p` is a torsion prime of the root system `Φ(G, T)`. -/
def IsTorsionPrimeGroupRootSystem (p : ℕ) : Prop :=
  letI := finite_rootSet_subtype I hT
  letI := isReduced_reductiveRootDatum I hred hT
  IsTorsionPrimeRootSystem (reductiveRootDatum I hred hT) p

/-- `p` is a torsion prime of the connected reductive group `(G, T)` (Steinberg 1975):
either a torsion prime of `Φ(G, T)`, or `Y(T) ⧸ ℤΦ(G, T)^∨` has `p`-torsion. -/
def IsTorsionPrimeGroup (p : ℕ) : Prop :=
  letI := finite_rootSet_subtype I hT
  letI := isReduced_reductiveRootDatum I hred hT
  IsTorsionPrimeRootDatum (reductiveRootDatum I hred hT) p

end ReductiveGroupPrimes

end GroupScheme
end AlgebraicGeometry
