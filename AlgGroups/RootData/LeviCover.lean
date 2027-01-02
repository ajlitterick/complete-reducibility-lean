/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.RootData.DominantBase
import AlgGroups.RootData.CartanSubmatrix
import AlgGroups.RootData.Components

/-!
# Levi root components covered by a root datum

Let `P` be a root datum with character lattice `X`, `c : X →+ ℤ` and `i₀` a root with `c α_{i₀} = 0`.
A `LeviCover P P' c i₀ res'` records that a root datum `P'` (with simply connected coroot lattice)
is a cover of the component `Φ₁ = leviRootComponent P c i₀` of the root system of the Levi
subgroup `L_c`: the restriction `res' : X →+ X'` maps the roots of `Φ₁` onto the roots of `P'`
and is compatible with coroots. Under this hypothesis, for a base `b` of `P` on which `c` is
dominant:

* `LeviCover.res_root_eq_zero_of_not_mem`: `res'` kills the roots vanishing on `c` outside `Φ₁`;
  `LeviCover.mem_leviRootComponent_of_rootCoeff_ne_zero`: a root vanishing on `c` with nonzero
  coefficient at a simple root of `Φ₁` lies in `Φ₁`.
* `LeviCover.baseOfCover`: the simple roots `res'(b ∩ Φ₁)` form a base of `P'`, whose Dynkin
  diagram has the connected canonical type `LeviCover.dynkinType`
  (`LeviCover.cartanMatrix_dynkinTypeEquiv_eq`), and `LeviCover.rootCoeff_baseOfCover` identifies
  the coefficients at the simple root `β̃ = res' β` in `P'` with those at `β` in `P`.
* `LeviCover.rootCoeff_le_highestRootCoeffBound`: the coefficient of any root of `Φ₁` at `β` is at
  most the coefficient of the highest root of `P'` at `β̃`.
-/

open RootPairing

namespace AlgebraicGeometry
namespace GroupScheme

section Abstract

variable {ι ι' X X' : Type*} [AddCommGroup X] [AddCommGroup X']

/-- The simple roots of `b` lying in `Φ₁ = leviRootComponent P c i₀`. -/
abbrev _root_.RootPairing.Base.supportInLeviComp (P : RootDatum ι X (X →+ ℤ)) (c : X →+ ℤ) (i₀ : ι) (b : P.Base) : Type _ :=
  {j : b.support // (j : ι) ∈ leviRootComponent P c i₀}

open Classical in
private lemma sum_supportInLeviComp {P : RootDatum ι X (X →+ ℤ)} {c : X →+ ℤ} {i₀ : ι} (b : P.Base)
    {M : Type*} [AddCommMonoid M] (F : b.support → M)
    (hF : ∀ j : b.support, (j : ι) ∉ leviRootComponent P c i₀ → F j = 0) :
    ∑ j, F j = ∑ k : RootPairing.Base.supportInLeviComp P c i₀ b, F k.1 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun j : b.support => (j : ι) ∈ leviRootComponent P c i₀) F]
  have : ∑ j : {j : b.support // ¬ (j : ι) ∈ leviRootComponent P c i₀}, F j = 0 :=
    Finset.sum_eq_zero fun j _ => hF j.1 j.2
  rw [this, add_zero]

/-- The hypotheses for `(c, i₀)` that a simply connected cover `P'` of the component `leviRootComponent P c i₀` satisfies, in root-datum form. -/
structure LeviCover (P : RootDatum ι X (X →+ ℤ)) (P' : RootDatum ι' X' (X' →+ ℤ))
    (c : X →+ ℤ) (i₀ : ι) (res' : X →+ X') : Prop where
  pair_eq : ∀ (x : X) (y : X →+ ℤ), P.toLinearMap x y = y x
  pair_eq' : ∀ (x : X') (y : X' →+ ℤ), P'.toLinearMap x y = y x
  apply_root_eq_zero : c (P.root i₀) = 0
  maps_root : ∀ i ∈ leviRootComponent P c i₀, ∃ i', P'.root i' = res' (P.root i)
  surjective : ∀ i', ∃ i ∈ leviRootComponent P c i₀, res' (P.root i) = P'.root i'
  coroot_comp_res : ∀ i ∈ leviRootComponent P c i₀, ∀ i', res' (P.root i) = P'.root i' →
    (P'.coroot i').comp res' = P.coroot i
  coroots_span : Submodule.span ℤ (Set.range P'.coroot) = ⊤

namespace LeviCover

variable {P : RootDatum ι X (X →+ ℤ)} {P' : RootDatum ι' X' (X' →+ ℤ)} {c : X →+ ℤ} {i₀ : ι}
  {res' : X →+ X'} (H : LeviCover P P' c i₀ res')
include H

lemma pairing_eq (i j : ι) : P.pairing i j = P.coroot j (P.root i) := H.pair_eq _ _

lemma pairing_eq' (i j : ι') : P'.pairing i j = P'.coroot j (P'.root i) := H.pair_eq' _ _

omit H in
lemma mem_leviRootComponent_self : i₀ ∈ leviRootComponent P c i₀ := Relation.EqvGen.refl _

lemma apply_root_eq_zero_of_mem_leviRootComponent {j : ι} (hj : j ∈ leviRootComponent P c i₀) : c (P.root j) = 0 := by
  have key : ∀ a b, Relation.EqvGen (leviRootRel P c) a b →
      (c (P.root a) = 0 ↔ c (P.root b) = 0) := by
    intro a b h
    induction h with
    | rel x y hxy => exact ⟨fun _ => hxy.2.1, fun _ => hxy.1⟩
    | refl => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  exact (key _ _ hj).1 H.apply_root_eq_zero

lemma mem_leviRootComponent_of_pairing_ne_zero {j δ : ι} (hj : j ∈ leviRootComponent P c i₀) (hδ : c (P.root δ) = 0)
    (h : P.pairing δ j ≠ 0) : δ ∈ leviRootComponent P c i₀ :=
  Relation.EqvGen.trans _ _ _ hj
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨hδ, H.apply_root_eq_zero_of_mem_leviRootComponent hj, h⟩))

lemma mem_leviRootComponent_of_pairing_ne_zero_left {j δ : ι} (hj : j ∈ leviRootComponent P c i₀) (hδ : c (P.root δ) = 0)
    (h : P.pairing j δ ≠ 0) : δ ∈ leviRootComponent P c i₀ :=
  Relation.EqvGen.trans _ _ _ hj (Relation.EqvGen.rel _ _ ⟨H.apply_root_eq_zero_of_mem_leviRootComponent hj, hδ, h⟩)

omit H in
private lemma mem_of_eqvGen {a d : ι} (ha : a ∈ leviRootComponent P c i₀) (h : Relation.EqvGen (leviRootRel P c) a d) :
    d ∈ leviRootComponent P c i₀ :=
  Relation.EqvGen.trans _ _ _ ha h

lemma coroot_apply_res {i : ι} (hi : i ∈ leviRootComponent P c i₀) {i' : ι'} (h : res' (P.root i) = P'.root i')
    (x : X) : P'.coroot i' (res' x) = P.coroot i x := by
  rw [← H.coroot_comp_res i hi i' h]; rfl

/-- A vector of `X'` killed by all coroots of `P'` is zero (the coroots of `P'` span). -/
lemma eq_zero_of_forall_coroot_apply_eq_zero [Module.Free ℤ X'] (x : X') (hx : ∀ i', P'.coroot i' x = 0) : x = 0 := by
  have hy : ∀ y : X' →+ ℤ, y x = 0 := by
    intro y
    have hy : y ∈ Submodule.span ℤ (Set.range P'.coroot) := by rw [H.coroots_span]; trivial
    induction hy using Submodule.span_induction with
    | mem z hz => obtain ⟨i, rfl⟩ := hz; exact hx i
    | zero => rfl
    | add a b _ _ ha hb => simp [ha, hb]
    | smul n a _ ha => simp [ha]
  let bs := Module.Free.chooseBasis ℤ X'
  have : bs.repr x = 0 := by
    ext i
    exact hy (bs.coord i).toAddMonoidHom
  simpa using this

/-- `res'` kills the roots of `Φ(L_c)` outside `Φ₁`. -/
theorem res_root_eq_zero_of_not_mem [Module.Free ℤ X'] {δ : ι} (hδ : c (P.root δ) = 0)
    (hn : δ ∉ leviRootComponent P c i₀) : res' (P.root δ) = 0 := by
  apply H.eq_zero_of_forall_coroot_apply_eq_zero
  intro i'
  obtain ⟨α, hα, he⟩ := H.surjective i'
  rw [H.coroot_apply_res hα he, ← H.pairing_eq]
  by_contra hne
  exact hn (H.mem_leviRootComponent_of_pairing_ne_zero hα hδ hne)

/-- `y ↦ y ∘ res'` is injective on `Y(T')` (`P'` simply connected). -/
private lemma ext_of_comp_res [Finite ι'] {y z : X' →+ ℤ} (h : ∀ x, y (res' x) = z (res' x)) : y = z := by
  let : Fintype ι' := Fintype.ofFinite ι'
  have hw : ∀ i', (y - z) (P'.root i') = 0 := by
    intro i'
    obtain ⟨α, -, he⟩ := H.surjective i'
    rw [← he, AddMonoidHom.sub_apply, h, sub_self]
  have hmem : (y - z) ∈ P'.flip.rootSpan ℤ := by
    change (y - z) ∈ Submodule.span ℤ (Set.range P'.coroot)
    rw [H.coroots_span]; trivial
  have hform : P'.flip.RootForm (y - z) (y - z) = 0 := by
    rw [RootPairing.rootForm_apply_apply]
    refine Finset.sum_eq_zero fun i' _ => ?_
    have : P'.flip.coroot' i' (y - z) = 0 := by
      change P'.toLinearMap (P'.root i') (y - z) = 0
      rw [H.pair_eq', hw]
    rw [this, zero_mul]
  exact sub_eq_zero.mp (P'.flip.eq_zero_of_mem_rootSpan_of_rootForm_self_eq_zero hmem hform)

section Dom

variable [Finite ι] (b : P.Base) (hdom : ∀ j ∈ b.support, 0 ≤ c (P.root j))
include hdom

/-- Roots of `Φ₁` are combinations of the simple roots in `Φ₁`. -/
theorem rootCoeff_eq_zero_of_not_mem {α : ι} (hα : α ∈ leviRootComponent P c i₀) (j : b.support)
    (hj : (j : ι) ∉ leviRootComponent P c i₀) : rootCoeff b α j = 0 := by
  classical
  by_cases hcj : c (P.root j) = 0
  swap
  · exact RootPairing.Base.rootCoeff_eq_zero_of_dominant b c hdom (H.apply_root_eq_zero_of_mem_leviRootComponent hα) j hcj
  let S : Set b.support := {j | c (P.root j) = 0 ∧ (j : ι) ∉ leviRootComponent P c i₀}
  let g : b.support → ℤ := fun j => if j ∈ S then rootCoeff b α j else 0
  have hg0 : g = 0 := by
    refine RootPairing.Base.eq_zero_of_forall_pairing_eq_zero b S g (fun j hj => ite_eq_right hj) (fun j' hj' => ?_)
    have hαj' : P.pairing α j' = 0 := by
      by_contra hne; exact hj'.2 (H.mem_leviRootComponent_of_pairing_ne_zero_left hα hj'.1 hne)
    rw [H.pairing_eq, root_eq_sum_rootCoeff b α, map_sum] at hαj'
    rw [← hαj']
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_zsmul, smul_eq_mul, ← H.pairing_eq]
    by_cases hl : l ∈ S
    · simp only [g, ite_eq_left hl]
    · simp only [g, ite_eq_right hl, zero_mul]
      by_cases hcl : c (P.root l) = 0
      · have hl1 : (l : ι) ∈ leviRootComponent P c i₀ := by
          by_contra h; exact hl ⟨hcl, h⟩
        have : P.pairing l j' = 0 := by
          by_contra hne; exact hj'.2 (H.mem_leviRootComponent_of_pairing_ne_zero_left hl1 hj'.1 hne)
        rw [this, mul_zero]
      · rw [RootPairing.Base.rootCoeff_eq_zero_of_dominant b c hdom (H.apply_root_eq_zero_of_mem_leviRootComponent hα) l hcl, zero_mul]
  have := congrFun hg0 j
  simpa [g, S, hcj, hj] using this

/-- The same for coroots. -/
theorem corootCoeff_eq_zero_of_not_mem {α : ι} (hα : α ∈ leviRootComponent P c i₀) (j : b.support)
    (hj : (j : ι) ∉ leviRootComponent P c i₀) : corootCoeff b α j = 0 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have h := rootForm_mul_corootCoeff b α j
  rw [H.rootCoeff_eq_zero_of_not_mem b hdom hα j hj, zero_mul] at h
  have hpos : 0 < P.RootForm (P.root α) (P.root α) :=
    P.rootForm_pos_of_ne_zero (Submodule.subset_span ⟨α, rfl⟩) (P.ne_zero α)
  exact (mul_eq_zero.mp h).resolve_left hpos.ne'

omit hdom in
/-- Linear independence of `res'(b ∩ Φ₁)` (Cartan nondegeneracy). -/
private theorem eq_zero_of_sum_res (g : b.support → ℤ) (hg : ∀ j : b.support, (j : ι) ∉ leviRootComponent P c i₀ → g j = 0)
    (h : ∑ j : b.support, g j • res' (P.root j) = 0) : g = 0 := by
  refine RootPairing.Base.eq_zero_of_forall_pairing_eq_zero b {j | (j : ι) ∈ leviRootComponent P c i₀} g hg (fun j' hj' => ?_)
  obtain ⟨i', hi'⟩ := H.maps_root j' hj'
  have := congrArg (P'.coroot i') h
  rw [map_sum, map_zero] at this
  rw [← this]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, H.coroot_apply_res hj' hi'.symm, ← H.pairing_eq, smul_eq_mul]

/-- A root of `Φ(L_c)` with nonzero coefficient at a simple root of `Φ₁` lies in `Φ₁`. -/
theorem mem_leviRootComponent_of_rootCoeff_ne_zero [Module.Free ℤ X'] (hi₀ : i₀ ∈ b.support) {α : ι}
    (hα : c (P.root α) = 0) (hn : rootCoeff b α ⟨i₀, hi₀⟩ ≠ 0) : α ∈ leviRootComponent P c i₀ := by
  classical
  by_contra hα1
  have h0 := H.res_root_eq_zero_of_not_mem hα hα1
  let g : b.support → ℤ := fun j => if (j : ι) ∈ leviRootComponent P c i₀ then rootCoeff b α j else 0
  have hg : g = 0 := by
    refine H.eq_zero_of_sum_res b g (fun j hj => ite_eq_right hj) ?_
    rw [← h0, root_eq_sum_rootCoeff b α, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul]
    by_cases hj : (j : ι) ∈ leviRootComponent P c i₀
    · simp only [g, ite_eq_left hj]
    · simp only [g, ite_eq_right hj, zero_smul]
      by_cases hcj : c (P.root j) = 0
      · rw [H.res_root_eq_zero_of_not_mem hcj hj, smul_zero]
      · rw [RootPairing.Base.rootCoeff_eq_zero_of_dominant b c hdom hα j hcj, zero_smul]
  have := congrFun hg ⟨i₀, hi₀⟩
  simp only [g, ite_eq_left (mem_leviRootComponent_self (P := P) (c := c) (i₀ := i₀)), Pi.zero_apply] at this
  exact hn this

end Dom

/-! ### The base `res'(b ∩ Φ₁)` of `P'` -/

section BaseTilde

variable [Finite ι] [Finite ι'] (b : P.Base)

omit [Finite ι] [Finite ι'] in
/-- The index in `P'` of `res' α_j`, for a simple root `α_j ∈ Φ₁`. -/
noncomputable def leviIdx (k : RootPairing.Base.supportInLeviComp P c i₀ b) : ι' := (H.maps_root k.1 k.2).choose

omit [Finite ι] [Finite ι'] in
lemma root_leviIdx (k : RootPairing.Base.supportInLeviComp P c i₀ b) : P'.root (H.leviIdx b k) = res' (P.root k.1) :=
  (H.maps_root k.1 k.2).choose_spec

omit [Finite ι'] in
lemma leviIdx_injective : Function.Injective (H.leviIdx b) := by
  classical
  intro k1 k2 h
  have hr : res' (P.root k1.1) = res' (P.root k2.1) := by rw [← H.root_leviIdx, ← H.root_leviIdx, h]
  by_contra hne
  have hne' : k1.1 ≠ k2.1 := fun e => hne (Subtype.ext e)
  let g : b.support → ℤ := fun j => (if j = k1.1 then 1 else 0) - (if j = k2.1 then 1 else 0)
  have hg := H.eq_zero_of_sum_res b g (fun j hj => by
      have h1 : j ≠ k1.1 := fun e => hj (by rw [e]; exact k1.2)
      have h2 : j ≠ k2.1 := fun e => hj (by rw [e]; exact k2.2)
      simp [g, h1, h2]) (by
      simp only [g, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hr, sub_self])
  have := congrFun hg k1.1
  simp [g, hne'] at this

/-- The support of `baseTilde`: indices of `res'(b ∩ Φ₁)`. -/
noncomputable def leviSupport : Finset ι' := (Set.finite_range (H.leviIdx b)).toFinset

omit [Finite ι'] in
lemma coe_leviSupport : (H.leviSupport b : Set ι') = Set.range (H.leviIdx b) := Set.Finite.coe_toFinset _

omit [Finite ι'] in
lemma leviIdx_mem_leviSupport (k : RootPairing.Base.supportInLeviComp P c i₀ b) : H.leviIdx b k ∈ H.leviSupport b :=
  (Set.Finite.mem_toFinset _).mpr ⟨k, rfl⟩

omit [Finite ι'] in
private lemma linearIndepOn_leviSupport : LinearIndepOn ℤ P'.root (H.leviSupport b : Set ι') := by
  classical
  rw [H.coe_leviSupport, linearIndepOn_range_iff (H.leviIdx_injective b), Fintype.linearIndependent_iff]
  intro g hg k
  let G : b.support → ℤ := fun j => if h : (j : ι) ∈ leviRootComponent P c i₀ then g ⟨j, h⟩ else 0
  have hG := H.eq_zero_of_sum_res b G (fun j hj => dite_eq_right hj) (by
    rw [sum_supportInLeviComp (c := c) (i₀ := i₀) b (fun j => G j • res' (P.root j)) (fun j hj => by simp [G, hj])]
    rw [← hg]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [G, k.2, H.root_leviIdx])
  have := congrFun hG k.1
  simpa [G, k.2] using this

omit [Finite ι'] in
private lemma pairwise_leviSupport :
    (H.leviSupport b : Set ι').Pairwise fun i j => P'.pairingIn ℤ i j ≤ 0 := by
  rw [H.coe_leviSupport]
  rintro _ ⟨k1, rfl⟩ _ ⟨k2, rfl⟩ hne
  have hk : (k1.1 : ι) ≠ k2.1 := fun e => hne (by rw [Subtype.ext (Subtype.ext e)])
  have e1 := P'.algebraMap_pairingIn ℤ (H.leviIdx b k1) (H.leviIdx b k2)
  have e2 := P.algebraMap_pairingIn ℤ (k1.1 : ι) k2.1
  simp only [algebraMap_int_eq, eq_intCast, Int.cast_id] at e1 e2
  rw [e1, H.pairing_eq', H.root_leviIdx, H.coroot_apply_res k2.2 (H.root_leviIdx b k2).symm, ← H.pairing_eq,
    ← e2]
  exact b.pairingIn_le_zero_of_ne hk k1.1.2 k2.1.2

variable (hdom : ∀ j ∈ b.support, 0 ≤ c (P.root j))

omit [Finite ι'] in
include hdom in
private lemma root_mem_span_leviSupport (i' : ι') :
    P'.root i' ∈ Submodule.span ℤ (P'.root '' (H.leviSupport b : Set ι')) := by
  classical
  obtain ⟨α, hα, he⟩ := H.surjective i'
  rw [← he, root_eq_sum_rootCoeff b α, map_sum, sum_supportInLeviComp b _ (fun j hj => by
    rw [H.rootCoeff_eq_zero_of_not_mem b hdom hα j hj, zero_smul, map_zero])]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [map_zsmul, ← H.root_leviIdx]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨H.leviIdx b k, H.leviIdx_mem_leviSupport b k, rfl⟩)

include hdom in
private lemma coroot_mem_span_leviSupport (i' : ι') :
    P'.coroot i' ∈ Submodule.span ℤ (P'.coroot '' (H.leviSupport b : Set ι')) := by
  classical
  obtain ⟨α, hα, he⟩ := H.surjective i'
  have key : P'.coroot i' = ∑ k : RootPairing.Base.supportInLeviComp P c i₀ b, corootCoeff b α k.1 • P'.coroot (H.leviIdx b k) := by
    apply H.ext_of_comp_res
    intro x
    rw [H.coroot_apply_res hα he, coroot_eq_sum_corootCoeff b α, AddMonoidHom.finsetSum_apply,
      AddMonoidHom.finsetSum_apply, sum_supportInLeviComp b _ (fun j hj => by
        rw [H.corootCoeff_eq_zero_of_not_mem b hdom hα j hj, zero_smul, AddMonoidHom.zero_apply])]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [AddMonoidHom.smul_apply, AddMonoidHom.smul_apply, H.coroot_apply_res k.2 (H.root_leviIdx b k).symm]
  rw [key]
  refine Submodule.sum_mem _ fun k _ => ?_
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨H.leviIdx b k, H.leviIdx_mem_leviSupport b k, rfl⟩)

/-- The base `res'(b ∩ Φ₁)` of the root datum of `P'`. -/
noncomputable def baseOfCover : P'.Base :=
  Base.mkOfPairwiseLEZero P' (H.linearIndepOn_leviSupport b) (H.pairwise_leviSupport b)
    (H.coroot_mem_span_leviSupport b hdom) (H.root_mem_span_leviSupport b hdom)

lemma baseOfCover_support : (H.baseOfCover b hdom).support = H.leviSupport b := rfl

end BaseTilde

/-! ### one component, the type `t`, and `β̃`-coefficients -/

section Typ

variable [Finite ι] [Finite ι'] (b : P.Base) (hdom : ∀ j ∈ b.support, 0 ≤ c (P.root j))
  (hi₀ : i₀ ∈ b.support)

/-- `β = α_{i₀}` as an element of `RootPairing.Base.supportInLeviComp`. -/
def simpleRoot0 : RootPairing.Base.supportInLeviComp P c i₀ b := ⟨⟨i₀, hi₀⟩, mem_leviRootComponent_self⟩

omit [Finite ι] in
/-- The root datum of `P'` is irreducible: all roots `res' α` (`α ∈ Φ₁`) lie in one component. -/
private lemma compOfRoot_eq_aux (bt : P'.Base) :
    ∀ a d, Relation.EqvGen (leviRootRel P c) a d → a ∈ leviRootComponent P c i₀ →
      ∀ a' d' : ι', P'.root a' = res' (P.root a) → P'.root d' = res' (P.root d) →
        compOfRoot bt a' = compOfRoot bt d' := by
  intro a d h
  induction h with
  | rel x y hxy =>
    intro hx x' y' hx' hy'
    have hy : y ∈ leviRootComponent P c i₀ := H.mem_leviRootComponent_of_pairing_ne_zero_left hx hxy.2.1 hxy.2.2
    by_contra hne
    have h0 := pairing_eq_zero_of_compOfRoot_ne bt hne
    rw [H.pairing_eq', hx', H.coroot_apply_res hy hy'.symm, ← H.pairing_eq] at h0
    exact hxy.2.2 h0
  | refl x =>
    intro _ x' y' hx' hy'
    rw [P'.root.injective (hx'.trans hy'.symm)]
  | symm x y hxy ih =>
    intro hy y' x' hy' hx'
    exact (ih (mem_of_eqvGen hy (Relation.EqvGen.symm _ _ hxy)) x' y' hx' hy').symm
  | trans x y z hxy _ ih1 ih2 =>
    intro hx x' z' hx' hz'
    have hy := mem_of_eqvGen hx hxy
    obtain ⟨y', hy'⟩ := H.maps_root y hy
    exact (ih1 hx x' y' hx' hy').trans (ih2 hy y' z' hy' hz')

private lemma compOfRoot_eq (i' : ι') :
    compOfRoot (H.baseOfCover b hdom) i' =
      compOfRoot (H.baseOfCover b hdom) (H.leviIdx b (simpleRoot0 b hi₀)) := by
  obtain ⟨α, hα, he⟩ := H.surjective i'
  exact (H.compOfRoot_eq_aux (H.baseOfCover b hdom) i₀ α hα mem_leviRootComponent_self _ i'
    (H.root_leviIdx b (simpleRoot0 b hi₀)) he.symm).symm

/-- The component of the Dynkin diagram of `baseTilde` (there is only one). -/
noncomputable def baseComponent : Component (H.baseOfCover b hdom) :=
  compOfRoot (H.baseOfCover b hdom) (H.leviIdx b (simpleRoot0 b hi₀))

private lemma mk_eq_compT (j : (H.baseOfCover b hdom).support) :
    Quotient.mk (cartanSetoid (H.baseOfCover b hdom)) j = H.baseComponent b hdom hi₀ := by
  rw [← compOfRoot_of_mem_support]; exact H.compOfRoot_eq b hdom hi₀ j

/-- The canonical Dynkin type `t` of `P'`. -/
noncomputable def dynkinType : SimpleDynkinType := compDynkinType _ (H.baseComponent b hdom hi₀)

lemma dynkinType_isCanonical : (H.dynkinType b hdom hi₀).IsCanonical := compDynkinType_isCanonical _ _

/-- The indexing `e : Fin t.rank ≃ b̃.support`. -/
noncomputable def dynkinTypeEquiv : Fin (H.dynkinType b hdom hi₀).rank ≃ (H.baseOfCover b hdom).support :=
  (compEquiv _ (H.baseComponent b hdom hi₀)).trans (Equiv.subtypeUnivEquiv (H.mk_eq_compT b hdom hi₀))

/-- The Cartan matrix of `b̃` in the indexing `e` is `t.cartanMatrix`. -/
theorem cartanMatrix_dynkinTypeEquiv_eq :
    (H.baseOfCover b hdom).cartanMatrix.submatrix (H.dynkinTypeEquiv b hdom hi₀) (H.dynkinTypeEquiv b hdom hi₀) =
      (H.dynkinType b hdom hi₀).cartanMatrix :=
  compCartan_submatrix_compEquiv _ (H.baseComponent b hdom hi₀)

/-- The simple root `β̃ = res' β` of `b̃`. -/
noncomputable def simpleRoot0Cover : (H.baseOfCover b hdom).support :=
  ⟨H.leviIdx b (simpleRoot0 b hi₀), H.leviIdx_mem_leviSupport b (simpleRoot0 b hi₀)⟩

/-- The bound `b`: the coefficient of the highest root of `P'` at `β̃`. -/
noncomputable def highestRootCoeffBound : ℕ :=
  (H.dynkinType b hdom hi₀).highestRootCoeff ((H.dynkinTypeEquiv b hdom hi₀).symm (H.simpleRoot0Cover b hdom hi₀))

omit hi₀ in
include hdom in
/-- `β̃`-coefficients: the coefficient of `res' α` at `res' α_j` in `b̃` is that of `α` at `α_j`. -/
theorem rootCoeff_baseOfCover {α : ι} (hα : α ∈ leviRootComponent P c i₀) {i' : ι'}
    (he : res' (P.root α) = P'.root i') (k : RootPairing.Base.supportInLeviComp P c i₀ b) :
    rootCoeff (H.baseOfCover b hdom) i' ⟨H.leviIdx b k, H.leviIdx_mem_leviSupport b k⟩ = rootCoeff b α k.1 := by
  classical
  let bt := H.baseOfCover b hdom
  have hk : ∀ j' : bt.support, ∃ k, H.leviIdx b k = j' := fun j' => by
    have : (j' : ι') ∈ H.leviSupport b := j'.2
    rw [leviSupport, Set.Finite.mem_toFinset] at this
    exact this
  let ks : bt.support → RootPairing.Base.supportInLeviComp P c i₀ b := fun j' => (hk j').choose
  have hks : ∀ k, ks ⟨H.leviIdx b k, H.leviIdx_mem_leviSupport b k⟩ = k := fun k =>
    H.leviIdx_injective b (hk ⟨H.leviIdx b k, H.leviIdx_mem_leviSupport b k⟩).choose_spec
  let φ : RootPairing.Base.supportInLeviComp P c i₀ b → bt.support := fun k => ⟨H.leviIdx b k, H.leviIdx_mem_leviSupport b k⟩
  have hφ : Function.Bijective φ := by
    refine ⟨fun k1 k2 h => H.leviIdx_injective b (congrArg Subtype.val h), fun j' => ?_⟩
    obtain ⟨k, hk'⟩ := hk j'
    exact ⟨k, Subtype.ext hk'⟩
  have hsum : P'.root i' = ∑ j' : bt.support, rootCoeff b α (ks j').1 • P'.root j' := by
    rw [← hφ.sum_comp (fun j' => rootCoeff b α (ks j').1 • P'.root j')]
    simp only [φ, hks, H.root_leviIdx]
    rw [← he, root_eq_sum_rootCoeff b α, map_sum, sum_supportInLeviComp (c := c) (i₀ := i₀) b _ (fun j hj => by
      rw [H.rootCoeff_eq_zero_of_not_mem b hdom hα j hj, zero_smul, map_zero])]
    exact Finset.sum_congr rfl fun k _ => map_zsmul _ _ _
  rw [rootCoeff_unique bt hsum, hks]

variable [P'.IsReduced]

/-- Every `α ∈ Φ₁` has `β`-coefficient at most `b`. -/
theorem rootCoeff_le_highestRootCoeffBound {α : ι} (hα : α ∈ leviRootComponent P c i₀) :
    rootCoeff b α ⟨i₀, hi₀⟩ ≤ (H.highestRootCoeffBound b hdom hi₀ : ℤ) := by
  obtain ⟨i', hi'⟩ := H.maps_root α hα
  have h1 := H.rootCoeff_baseOfCover b hdom hα hi'.symm (simpleRoot0 b hi₀)
  change rootCoeff (H.baseOfCover b hdom) i' (H.simpleRoot0Cover b hdom hi₀) = _ at h1
  rw [show (⟨i₀, hi₀⟩ : b.support) = (simpleRoot0 b hi₀).1 from rfl, ← h1]
  have hle := rootCoeff_le_highestRootOfComp (H.baseOfCover b hdom) (C := H.baseComponent b hdom hi₀)
    (γ := i') (H.compOfRoot_eq b hdom hi₀ i') (H.simpleRoot0Cover b hdom hi₀)
  have hθ := (highestRootOfComp_coeffs_eq (H.baseOfCover b hdom) (H.baseComponent b hdom hi₀)).2
    ((H.dynkinTypeEquiv b hdom hi₀).symm (H.simpleRoot0Cover b hdom hi₀))
  have he : ((compEquiv (H.baseOfCover b hdom) (H.baseComponent b hdom hi₀))
      ((H.dynkinTypeEquiv b hdom hi₀).symm (H.simpleRoot0Cover b hdom hi₀))).1 = H.simpleRoot0Cover b hdom hi₀ :=
    (H.dynkinTypeEquiv b hdom hi₀).apply_symm_apply _
  rw [he] at hθ
  rw [highestRootCoeffBound]
  exact hle.trans_eq hθ

end Typ

end LeviCover

end Abstract

end GroupScheme
end AlgebraicGeometry
