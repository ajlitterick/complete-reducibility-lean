/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.RootData.HighestRoots

/-!
# The connection index of a root datum

`|P(Φ) ⧸ ℤΦ| = |det C_Φ|`, and divisibility of the torsion of `X ⧸ ℤΦ`.
-/

open Matrix

open scoped TensorProduct Matrix

open ReflectionParabolic

universe u

namespace AlgebraicGeometry

namespace GroupScheme

section ComponentsAndHighestRoot

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]

variable {P : RootDatum ι X Y} (b : P.Base)

/-! ### Connection index `|P(Φ) ⧸ ℤΦ| = |det C_Φ|` and torsion divisibility -/

section ConnectionIndex

/-- The Cartan determinant factors as the product of the determinants of its irreducible
components. -/
theorem det_cartanMatrix_eq_prod_comp [DecidableEq ι] :
    letI : Fintype (Component b) := Fintype.ofFinite _
    b.cartanMatrix.det = ∏ C : Component b, (compDynkinType b C).cartanMatrix.det := by
  let : Fintype (Component b) := Fintype.ofFinite _
  let : DecidableEq (Component b) := Classical.decEq _
  have hsub : ∀ S : Finset (Component b),
      (b.cartanMatrix.submatrix (fun i : {x : b.support // Quotient.mk (cartanSetoid b) x ∈ S} => i.1)
        (fun i : {x : b.support // Quotient.mk (cartanSetoid b) x ∈ S} => i.1)).det =
        ∏ C ∈ S, (compCartan b C).det := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have : IsEmpty {x : b.support // Quotient.mk (cartanSetoid b) x ∈ (∅ : Finset (Component b))} :=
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
  let : DecidableEq ι := Classical.decEq _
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
        ext y; simp [rootSubmoduleInWeight, Submodule.mem_map]))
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
  have : DecidableEq ι := Classical.decEq _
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
any finite `RootDatum P` (not necessarily semisimple). -/
theorem weightQuotMap_injective_on_torsion :
    Function.Injective ((weightQuotMap P).comp (AddCommGroup.torsion (X ⧸ P.rootSpan ℤ)).subtype) := by
  have : Module.IsReflexive ℤ X := .of_isPerfPair P.toLinearMap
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
  have : Finite (WeightLattice P ⧸ rootSubmoduleInWeight P) := finite_weightQuot b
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

end GroupScheme

end AlgebraicGeometry
