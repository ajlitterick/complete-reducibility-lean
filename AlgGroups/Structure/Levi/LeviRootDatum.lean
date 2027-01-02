/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Levi.LeviCentre
import AlgGroups.Structure.RootDatum.SimplyConnected
import AlgGroups.RootData.LeviSubdiagrams

/-!
# Sub-bases of root data cut out by a sub-diagram

The passage from a base `b` of a root datum `P` and a set of simple
roots `ε : κ → b.support` to the root datum `P'` of the derived group of a Levi subgroup.

`SubBaseData`, `subBase`, `cartanMatrix_subBase` (root data only): let `res : X →+ X'` be surjective and `Φ` a set of roots of `P` containing the
simple roots `ε s` and with coefficients vanishing outside `range ε`.  Suppose `res` maps `Φ`
onto the roots of `P'` compatibly with coroots.  Then `P'` has a base `b'` indexed by `κ`
whose Cartan matrix is the submatrix of that of `b` on `ε`.

`exists_levi_derived_subBase` and `exists_levi_derived_isOfDynkinType` apply this to the derived group of a Levi subgroup of a
connected reductive group, and `exists_levi_derived_E6_of_E7`, `exists_levi_derived_E6_of_E8` to `E₆` in `E₇` and `E₈`.
-/

open RootPairing

namespace AlgebraicGeometry
namespace GroupScheme

section Abstract

variable {ι ι' X X' : Type*} [AddCommGroup X] [AddCommGroup X'] [Finite ι] [Finite ι']
  {P : RootDatum ι X (X →+ ℤ)} {P' : RootDatum ι' X' (X' →+ ℤ)}

/-- Data relating the roots of `P'` to those `i` of `P` with `Φ i`, through `res`. -/
structure SubBaseData (b : P.Base) {κ : Type*} (ε : κ → b.support) (Φ : ι → Prop)
    (res : X →+ X') : Prop where
  pair_eq : ∀ (x : X) (y : X →+ ℤ), P.toLinearMap x y = y x
  pair_eq' : ∀ (x : X') (y : X' →+ ℤ), P'.toLinearMap x y = y x
  injε : Function.Injective ε
  simple : ∀ s, Φ (ε s)
  coeff : ∀ i, Φ i → ∀ j : b.support, j ∉ Set.range ε → rootCoeff b i j = 0
  maps_root : ∀ i, Φ i → ∃ i', P'.root i' = res (P.root i)
  surjective : ∀ i', ∃ i, Φ i ∧ res (P.root i) = P'.root i'
  coroot_comp_res : ∀ i, Φ i → ∀ i', res (P.root i) = P'.root i' →
    (P'.coroot i').comp res = P.coroot i
  res_surjective : Function.Surjective res

namespace SubBaseData

variable {b : P.Base} {κ : Type*} [Fintype κ] {ε : κ → b.support} {Φ : ι → Prop} {res : X →+ X'}
  (H : SubBaseData (P' := P') b ε Φ res)
include H

omit [Finite ι] [Finite ι'] [Fintype κ] in
lemma coroot_apply_res {i : ι} (hi : Φ i) {i' : ι'} (h : res (P.root i) = P'.root i') (x : X) :
    P'.coroot i' (res x) = P.coroot i x := by
  rw [← H.coroot_comp_res i hi i' h]; rfl

omit [Finite ι'] [Fintype κ] in
private lemma eq_zero_of_sum_res (g : b.support → ℤ) (hg : ∀ j, j ∉ Set.range ε → g j = 0)
    (h : ∑ j : b.support, g j • res (P.root j) = 0) : g = 0 := by
  refine RootPairing.Base.eq_zero_of_forall_pairing_eq_zero b (Set.range ε) g hg (fun j' hj' => ?_)
  obtain ⟨s, rfl⟩ := hj'
  obtain ⟨i', hi'⟩ := H.maps_root (ε s) (H.simple s)
  have := congrArg (P'.coroot i') h
  rw [map_sum, map_zero] at this
  rw [← this]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, H.coroot_apply_res (H.simple s) hi'.symm, ← H.pair_eq, smul_eq_mul]
  rfl

/-- The index in `P'` of `res α_{ε s}`. -/
noncomputable def idx (s : κ) : ι' := (H.maps_root (ε s : ι) (H.simple s)).choose

omit [Finite ι] [Finite ι'] [Fintype κ] in
lemma root_idx (s : κ) : P'.root (H.idx s) = res (P.root (ε s)) :=
  (H.maps_root (ε s : ι) (H.simple s)).choose_spec

omit H in
lemma idx_injective {ι ι' X X' : Type*} [AddCommGroup X] [AddCommGroup X'] [Finite ι] [Finite ι']
    {P : RootDatum ι X (X →+ ℤ)} {P' : RootDatum ι' X' (X' →+ ℤ)}
    {b : P.Base} {κ : Type*} [Fintype κ] {ε : κ → b.support} {Φ : ι → Prop} {res : X →+ X'}
    (H : SubBaseData (P' := P') b ε Φ res) : Function.Injective H.idx := by
  classical
  intro s t h
  have hr : res (P.root (ε s)) = res (P.root (ε t)) := by rw [← H.root_idx, ← H.root_idx, h]
  by_contra hne
  let g : b.support → ℤ := fun j => (if j = ε s then 1 else 0) - (if j = ε t then 1 else 0)
  have hg := H.eq_zero_of_sum_res g (fun j hj => by
      have h1 : j ≠ ε s := fun e => hj ⟨s, e.symm⟩
      have h2 : j ≠ ε t := fun e => hj ⟨t, e.symm⟩
      simp [g, h1, h2]) (by
      simp only [g, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hr, sub_self])
  have := congrFun hg (ε s)
  have hne' : ε s ≠ ε t := fun e => hne (H.injε e)
  simp [g, hne'] at this

/-- The support of the sub-base. -/
noncomputable def supp : Finset ι' := (Set.finite_range H.idx).toFinset

omit [Finite ι] [Finite ι'] in
lemma coe_supp : (H.supp : Set ι') = Set.range H.idx := Set.Finite.coe_toFinset _

omit [Finite ι] [Finite ι'] in
lemma idx_mem_supp (s : κ) : H.idx s ∈ H.supp := (Set.Finite.mem_toFinset _).mpr ⟨s, rfl⟩


section Base

open Classical in
omit [Finite ι] [Finite ι'] in
private lemma sum_over_range {M : Type*} [AddCommMonoid M] (F : b.support → M)
    (hF : ∀ j, j ∉ Set.range ε → F j = 0) :
    ∑ j, F j = ∑ s : κ, F (ε s) := by
  exact (Fintype.sum_of_injective ε H.injε (fun s => F (ε s)) F hF (fun _ => rfl)).symm

private lemma linearIndepOn_supp : LinearIndepOn ℤ P'.root (H.supp : Set ι') := by
  classical
  rw [H.coe_supp, linearIndepOn_range_iff H.idx_injective, Fintype.linearIndependent_iff]
  intro g hg s
  let G : b.support → ℤ := fun j => if h : j ∈ Set.range ε then g h.choose else 0
  have hGe : ∀ t, G (ε t) = g t := fun t => by
    have h : ε t ∈ Set.range ε := ⟨t, rfl⟩
    simp only [G, dite_eq_left h]; exact congrArg g (H.injε h.choose_spec)
  have hG := H.eq_zero_of_sum_res G (fun j hj => dite_eq_right hj) (by
    rw [H.sum_over_range (fun j => G j • res (P.root j)) (fun j hj => by simp only [G, dite_eq_right hj, zero_smul])]
    rw [← hg]
    refine Finset.sum_congr rfl fun t _ => ?_
    show G (ε t) • res (P.root (ε t)) = g t • P'.root (H.idx t)
    rw [hGe, H.root_idx])
  have := congrFun hG (ε s)
  rwa [hGe] at this

omit [Finite ι'] in
private lemma pairwise_supp : (H.supp : Set ι').Pairwise fun i j => P'.pairingIn ℤ i j ≤ 0 := by
  rw [H.coe_supp]
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ hne
  have hk : (ε s : ι) ≠ ε t := fun e => hne (by rw [H.injε (Subtype.ext e)])
  have e1 := P'.algebraMap_pairingIn ℤ (H.idx s) (H.idx t)
  have e2 := P.algebraMap_pairingIn ℤ (ε s : ι) (ε t)
  simp only [algebraMap_int_eq, eq_intCast, Int.cast_id] at e1 e2
  have h3 : P.pairing (ε s : ι) (ε t) ≤ 0 := e2 ▸ b.pairingIn_le_zero_of_ne hk (ε s).2 (ε t).2
  rw [e1, show P'.pairing (H.idx s) (H.idx t) = P'.coroot (H.idx t) (P'.root (H.idx s)) from
    (H.pair_eq' _ _), H.root_idx, H.coroot_apply_res (H.simple t) (H.root_idx t).symm]
  calc _ = P.pairing (ε s : ι) (ε t) := (H.pair_eq (P.root _) (P.coroot _)).symm
    _ ≤ 0 := h3

omit [Finite ι] [Finite ι'] in
private lemma root_mem_span_supp (i' : ι') :
    P'.root i' ∈ Submodule.span ℤ (P'.root '' (H.supp : Set ι')) := by
  classical
  obtain ⟨α, hα, he⟩ := H.surjective i'
  rw [← he, root_eq_sum_rootCoeff b α, map_sum,
    H.sum_over_range _ (fun j hj => by rw [H.coeff α hα j hj, zero_smul, map_zero])]
  refine Submodule.sum_mem _ fun s _ => ?_
  rw [map_zsmul, ← H.root_idx]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨H.idx s, H.idx_mem_supp s, rfl⟩)

omit [Finite ι] [Finite ι'] [Fintype κ] in
private lemma ext_of_comp_res {y z : X' →+ ℤ} (h : ∀ x, y (res x) = z (res x)) : y = z := by
  ext x'
  obtain ⟨x, rfl⟩ := H.res_surjective x'
  exact h x

omit [Finite ι'] in
private lemma coroot_mem_span_supp (i' : ι') :
    P'.coroot i' ∈ Submodule.span ℤ (P'.coroot '' (H.supp : Set ι')) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  obtain ⟨α, hα, he⟩ := H.surjective i'
  have hc0 : ∀ j : b.support, j ∉ Set.range ε → corootCoeff b α j = 0 := by
    intro j hj
    have h := rootForm_mul_corootCoeff b α j
    rw [H.coeff α hα j hj, zero_mul] at h
    have hpos : 0 < P.RootForm (P.root α) (P.root α) :=
      P.rootForm_pos_of_ne_zero (Submodule.subset_span ⟨α, rfl⟩) (P.ne_zero α)
    exact (mul_eq_zero.mp h).resolve_left hpos.ne'
  have key : P'.coroot i' = ∑ s : κ, corootCoeff b α (ε s) • P'.coroot (H.idx s) := by
    apply H.ext_of_comp_res
    intro x
    rw [H.coroot_apply_res hα he, coroot_eq_sum_corootCoeff b α, AddMonoidHom.finsetSum_apply,
      AddMonoidHom.finsetSum_apply, H.sum_over_range _ (fun j hj => by
        rw [hc0 j hj, zero_smul, AddMonoidHom.zero_apply])]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [AddMonoidHom.smul_apply, AddMonoidHom.smul_apply,
      H.coroot_apply_res (H.simple s) (H.root_idx s).symm]
  rw [key]
  refine Submodule.sum_mem _ fun s _ => ?_
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨H.idx s, H.idx_mem_supp s, rfl⟩)

/-- The base `res(ε s)` of `P'`. -/
noncomputable def subBase : P'.Base :=
  Base.mkOfPairwiseLEZero P' H.linearIndepOn_supp H.pairwise_supp H.coroot_mem_span_supp
    H.root_mem_span_supp

lemma subBase_support : H.subBase.support = H.supp := rfl

/-- The indexing `κ ≃ b'.support`. -/
noncomputable def subBaseEquiv : κ ≃ H.subBase.support :=
  Equiv.ofBijective (fun s => ⟨H.idx s, H.idx_mem_supp s⟩)
    ⟨fun s t h => H.idx_injective (congrArg Subtype.val h), fun ⟨i, hi⟩ => by
      have : i ∈ Set.range H.idx := by rw [← H.coe_supp]; exact hi
      obtain ⟨s, rfl⟩ := this
      exact ⟨s, rfl⟩⟩

/-- **The Cartan matrix of the sub-base is the principal submatrix of that of `b`.** -/
theorem cartanMatrix_subBase (s t : κ) :
    H.subBase.cartanMatrix (H.subBaseEquiv s) (H.subBaseEquiv t) = b.cartanMatrix (ε s) (ε t) := by
  rw [RootPairing.Base.cartanMatrix_eq_pairing, RootPairing.Base.cartanMatrix_eq_pairing]
  change P'.pairing (H.idx s) (H.idx t) = _
  rw [show P'.pairing (H.idx s) (H.idx t) = P'.coroot (H.idx t) (P'.root (H.idx s)) from
    (H.pair_eq' _ _), H.root_idx, H.coroot_apply_res (H.simple t) (H.root_idx t).symm,
    ← H.pair_eq]
  rfl

end Base

end SubBaseData


end Abstract

/-! ### The group-level statements -/

open CategoryTheory

universe u

section Group

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)

/-- **A cocharacter vanishing exactly on a chosen set of simple roots.** For a base `b` of the
root datum of `(G, T)` and a set `S` of simple roots there is a cocharacter `c` of `T` with
`⟨α_j, c⟩ = 0` for `α_j ∈ S` and `⟨α_j, c⟩ > 0` for the other simple roots. -/
theorem exists_cochar_vanishing_on (b : (reductiveRootDatum I hred hT).Base) (S : Set b.support) :
    ∃ (c : Cocharacter k (Spec[k] A)) (hc : CocharFactorsThrough I c),
      ∀ j : b.support, 0 ≤ cocharLatticeOf I c hc ((reductiveRootDatum I hred hT).root j) ∧
        (cocharLatticeOf I c hc ((reductiveRootDatum I hred hT).root j) = 0 ↔ j ∈ S) := by
  classical
  have : Finite (rootSet I hT.isTorus) := finite_rootSet_subtype I hT
  choose ω hω hy using fun β : b.support => exists_cochar_apply_root_eq_det_smul_rootCoeff
    (I' := I) (hred' := hred) (hT' := hT) b β
  have hdet : b.cartanMatrix.det ≠ 0 := by
    have := cartanMatrix_submatrix_det_ne_zero (reductiveRootDatum I hred hT) b
      (κ := b.support) (e := id) Function.injective_id
    simpa using this
  obtain ⟨s, hs⟩ : ∃ s : ℤ, s * b.cartanMatrix.det = |b.cartanMatrix.det| := by
    rcases abs_choice b.cartanMatrix.det with h | h
    · exact ⟨1, by rw [one_mul, h]⟩
    · exact ⟨-1, by rw [neg_one_mul, h]⟩
  obtain ⟨c, hc, hcy⟩ := exists_cocharLatticeOf_eq I hT.isTorus
    (∑ β ∈ Finset.univ.filter (fun β : b.support => β ∉ S), s • cocharLatticeOf I (ω β) (hω β))
  refine ⟨c, hc, fun j => ?_⟩
  have hval : cocharLatticeOf I c hc ((reductiveRootDatum I hred hT).root j) =
      if j ∈ S then 0 else |b.cartanMatrix.det| := by
    rw [hcy]
    simp only [AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply, hy, smul_eq_mul]
    simp_rw [← mul_assoc, ← Finset.mul_sum]
    rw [hs]
    simp_rw [rootCoeff_of_mem_support]
    rw [Finset.sum_ite_eq']
    by_cases hj : j ∈ S <;> simp [hj]
  have hpos : 0 < |b.cartanMatrix.det| := abs_pos.mpr hdet
  rw [hval]
  by_cases hj : j ∈ S <;> simp [hj, hpos.le, hpos.ne']

/-- **Roots of a Levi subgroup.** For `L = L_G(c) = Spec (A ⧸ C)` containing the maximal torus `T`,
the roots of `(L, T)`, transported to `X(T)` by `subquotCharEquiv`, are the roots `α` of `(G, T)`
with `⟨α, c⟩ = 0`. -/
theorem mem_rootSet_levi_iff (hT : IsMaxTorusIdeal k A I)
    (c : Cocharacter k (Spec[k] A)) (hc : CocharFactorsThrough I c)
    (C : Ideal A) [C.IsHopfIdeal k] [IsDomain (A ⧸ C)] (hC : C = dynamicLeviIdeal k A c)
    (hCI : C ≤ I) [(Ideal.map (Ideal.Quotient.mk C) I).IsHopfIdeal k]
    [IsDomain ((A ⧸ C) ⧸ Ideal.map (Ideal.Quotient.mk C) I)]
    (hTH : IsTorus k (Spec[k] ((A ⧸ C) ⧸ Ideal.map (Ideal.Quotient.mk C) I)))
    (ν : CharLattice k (Ideal.map (Ideal.Quotient.mk C) I)) :
    ν ∈ rootSet (Ideal.map (Ideal.Quotient.mk C) I) hTH ↔
      subquotCharEquiv (k := k) C I hCI ν ∈ rootSet I hT.isTorus ∧
        cocharLatticeOf I c hc (subquotCharEquiv (k := k) C I hCI ν) = 0 := by
  subst hC
  let eChar := subquotCharEquiv (k := k) (dynamicLeviIdeal k A c) I hCI
  have hpd_iff := pdRestrict_mem_pdWeightSpace_iff (dynamicLeviIdeal k A c) I hCI hT.isTorus hTH
  have hpd_inj : Function.Injective (pdRestrict (k := k) (dynamicLeviIdeal k A c)) :=
    fun D₁ D₂ h => by
      ext z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact congrArg (fun F : PointDerivation k A => F a) h
  have hpd_zero : pdRestrict (k := k) (dynamicLeviIdeal k A c) 0 = 0 := by ext a; rfl
  constructor
  · intro hν
    obtain ⟨D', hD', hD'0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hν.2
    have hD_wt := (hpd_iff ν D').mp hD'
    have hD_ne0 : pdRestrict (dynamicLeviIdeal k A c) D' ≠ 0 :=
      fun h0 => hD'0 (hpd_inj (h0.trans hpd_zero.symm))
    have hα_ne0 : eChar ν ≠ 0 := fun h0 => hν.1 (eChar.injective (h0.trans (map_zero eChar).symm))
    have hproj := (mem_pdWeightSpace_iff I hT.isTorus (eChar ν) _).mp hD_wt
    refine mem_rootSet_and_cochar_eq_zero_of_torusWeightProj_ne_zero I hT c hc _
      (pdRestrict_mem _ D') (eChar ν) (by rw [hproj]; exact hD_ne0) hα_ne0
  · rintro ⟨hα_root, hcα⟩
    have hmem : eChar ν ∈ leviIdealRoots I hT.isTorus (dynamicLeviIdeal k A c) := by
      rw [leviIdealRoots_dynamicLeviIdeal I hT c hc]; exact ⟨hα_root, hcα⟩
    have hν_ne0 : ν ≠ 0 := fun h0 => hα_root.1 (by rw [h0, map_zero])
    refine ⟨hν_ne0, ?_⟩
    obtain ⟨D, hD_wt, hD_ne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα_root.2
    have hD_kill : D ∈ pointDerivationKill (k := k) (dynamicLeviIdeal k A c) := hmem.2 hD_wt
    let D' : PointDerivation k (A ⧸ dynamicLeviIdeal k A c) :=
      (pointDerivationQuotEquiv (k := k) (dynamicLeviIdeal k A c)).symm ⟨D, hD_kill⟩
    have hD'_eq : pdRestrict (dynamicLeviIdeal k A c) D' = D :=
      congrArg Subtype.val ((pointDerivationQuotEquiv (k := k) (dynamicLeviIdeal k A c)).apply_symm_apply
        ⟨D, hD_kill⟩)
    have hD'_wt := (hpd_iff ν D').mpr (hD'_eq.symm ▸ hD_wt)
    have hD'_ne0 : D' ≠ 0 := fun h0 => hD_ne0 (by rw [← hD'_eq, h0, hpd_zero])
    intro hbot
    exact hD'_ne0 ((Submodule.mem_bot k).mp (hbot ▸ hD'_wt))

open scoped Matrix in
/-- **The derived group of a Levi subgroup `L_G(c)`**, for a cocharacter `c` vanishing exactly on the simple
roots `range ε` and nonnegative on all simple roots. -/
theorem levi_derived_subBase_of_cochar
    (b : (reductiveRootDatum I hred hT).Base) {κ : Type*} [Fintype κ] (ε : κ → b.support)
    (hε : Function.Injective ε)
    (c : Cocharacter k (Spec[k] A)) (hc : CocharFactorsThrough I c)
    (hcS : ∀ j : b.support, 0 ≤ cocharLatticeOf I c hc ((reductiveRootDatum I hred hT).root j) ∧
        (cocharLatticeOf I c hc ((reductiveRootDatum I hred hT).root j) = 0 ↔ j ∈ Set.range ε)) :
      ∃ (_ : Algebra.FiniteType k ((A ⧸ dynamicLeviIdeal k A c) ⧸
          derivedIdeal k (A ⧸ dynamicLeviIdeal k A c))),
      ∃ (_ : IsDomain ((A ⧸ dynamicLeviIdeal k A c) ⧸ derivedIdeal k (A ⧸ dynamicLeviIdeal k A c)))
        (hred' : IsReductive k (Spec[k] ((A ⧸ dynamicLeviIdeal k A c) ⧸
          derivedIdeal k (A ⧸ dynamicLeviIdeal k A c))))
        (I' : Ideal ((A ⧸ dynamicLeviIdeal k A c) ⧸ derivedIdeal k (A ⧸ dynamicLeviIdeal k A c)))
        (_ : I'.IsHopfIdeal k) (_ : IsDomain (((A ⧸ dynamicLeviIdeal k A c) ⧸
          derivedIdeal k (A ⧸ dynamicLeviIdeal k A c)) ⧸ I'))
        (hT' : IsMaxTorusIdeal k ((A ⧸ dynamicLeviIdeal k A c) ⧸
          derivedIdeal k (A ⧸ dynamicLeviIdeal k A c)) I'),
        ∃ (b' : (reductiveRootDatum I' hred' hT').Base) (e : κ ≃ b'.support),
          (∀ s t, b'.cartanMatrix (e s) (e t) = b.cartanMatrix (ε s) (ε t)) ∧
          Ideal.map (Ideal.Quotient.mk (dynamicLeviIdeal k A c)) I ≤
            Ideal.comap (Ideal.Quotient.mk (derivedIdeal k (A ⧸ dynamicLeviIdeal k A c))) I' := by
  classical
  have : Finite (rootSet I hT.isTorus) := finite_rootSet_subtype I hT
  obtain ⟨hdomC, hredC⟩ := isReductive_dynamicLevi hred c
  have hCI : dynamicLeviIdeal k A c ≤ I := (dynamicLeviIdeal_le_iff_cocharFactorsThrough c hT).2 hc
  have : Algebra.FiniteType k (A ⧸ dynamicLeviIdeal k A c) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  have hIH : IsMaxTorusIdeal k (A ⧸ dynamicLeviIdeal k A c)
      (Ideal.map (Ideal.Quotient.mk (dynamicLeviIdeal k A c)) I) := hT.map_mk _ hCI
  have := hIH.isHopfIdeal
  have := hIH.isDomain
  have : Algebra.FiniteType k ((A ⧸ dynamicLeviIdeal k A c) ⧸
      derivedIdeal k (A ⧸ dynamicLeviIdeal k A c)) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  have hredB := isReductive_derivedSubgroup hredC
  obtain ⟨I', hT', hle⟩ := exists_maxTorus_derived_le _ hIH
  have := hT'.isHopfIdeal
  have := hT'.isDomain
  have : Finite (rootSet I' hT'.isTorus) := finite_rootSet_subtype I' hT'
  refine ⟨inferInstance, inferInstance, hredB, I', inferInstance, inferInstance, hT', ?_⟩
  let eChar := subquotCharEquiv (k := k) (dynamicLeviIdeal k A c) I hCI
  let res : CharLattice k I →+ CharLattice k I' :=
    (derivedCharRes _ I' hle).comp eChar.symm.toAddMonoidHom
  have hroot_iff := mem_rootSet_levi_iff I hT c hc _ rfl hCI hIH.isTorus
  have hbij := derivedCharRes_bijOn_rootSet _ hredC hIH I' hT' hle
  have hprops := (subquotWeylIncl_properties (k := k) (dynamicLeviIdeal k A c) I hCI hred hredC hT hIH).2.2.2.1
  let H : SubBaseData (P' := reductiveRootDatum I' hredB hT') b ε
      (fun i => cocharLatticeOf I c hc ((reductiveRootDatum I hred hT).root i) = 0) res :=
    { pair_eq := fun _ _ => rfl
      pair_eq' := fun _ _ => rfl
      injε := hε
      simple := fun s => ((hcS (ε s)).2).mpr ⟨s, rfl⟩
      coeff := fun i hi j hj => by
        refine RootPairing.Base.rootCoeff_eq_zero_of_dominant b (cocharLatticeOf I c hc)
          (fun j' hj' => (hcS ⟨j', hj'⟩).1) hi j ?_
        exact fun h0 => hj ((hcS j).2.mp h0)
      maps_root := fun i hi => by
        have hν : eChar.symm ((reductiveRootDatum I hred hT).root i) ∈
            rootSet (Ideal.map (Ideal.Quotient.mk (dynamicLeviIdeal k A c)) I) hIH.isTorus :=
          (hroot_iff _).mpr (by rw [eChar.apply_symm_apply]; exact ⟨i.2, hi⟩)
        exact ⟨⟨_, hbij.mapsTo hν⟩, rfl⟩
      surjective := fun i' => by
        obtain ⟨ν, hν, hνe⟩ := hbij.surjOn i'.2
        have h := (hroot_iff ν).mp hν
        refine ⟨⟨eChar ν, h.1⟩, h.2, ?_⟩
        show derivedCharRes _ I' hle (eChar.symm (eChar ν)) = i'.1
        rw [eChar.symm_apply_apply]; exact hνe
      coroot_comp_res := fun i hi i' h => by
        have hν : eChar.symm ((reductiveRootDatum I hred hT).root i) ∈
            rootSet (Ideal.map (Ideal.Quotient.mk (dynamicLeviIdeal k A c)) I) hIH.isTorus :=
          (hroot_iff _).mpr (by rw [eChar.apply_symm_apply]; exact ⟨i.2, hi⟩)
        ext x
        have h1 := derivedCharRes_coroot_eq _ hredC hIH I' hT' hle hν (eChar.symm x)
        obtain ⟨-, -, hcoroot⟩ := hprops _ hν
        have h2 : (weylRootDatum _ hredC hIH).coroot (eChar.symm ((reductiveRootDatum I hred hT).root i))
            (eChar.symm x) = (weylRootDatum I hred hT).coroot
              ((reductiveRootDatum I hred hT).root i) x := by
          have := DFunLike.congr_fun hcoroot x
          rw [eChar.apply_symm_apply] at this
          exact this
        have hβ' : derivedCharRes _ I' hle (eChar.symm ((reductiveRootDatum I hred hT).root i)) =
            i'.1 := h
        show (weylRootDatum I' hredB hT').coroot i'.1
          (derivedCharRes _ I' hle (eChar.symm x)) = (weylRootDatum I hred hT).coroot
            ((reductiveRootDatum I hred hT).root i) x
        rw [← hβ', h1, h2]
      res_surjective := fun x => by
        obtain ⟨y, hy⟩ := derivedCharRes_surjective _ hIH.isTorus I' hT'.isTorus hle x
        refine ⟨eChar y, ?_⟩
        show derivedCharRes _ I' hle (eChar.symm (eChar y)) = x
        rw [eChar.symm_apply_apply]; exact hy }
  exact ⟨H.subBase, H.subBaseEquiv, H.cartanMatrix_subBase, hle⟩

open scoped Matrix in
/-- **Derived Levi subgroups cut out by a set of simple roots.** Let `G` be connected reductive
with maximal torus `T` and base `b` of its root datum, and let `ε : κ → b.support` be injective.
There is a cocharacter `c` of `T` such that the derived group `[L, L]` of the Levi subgroup
`L = L_G(c) ⊇ T` is connected reductive and has a maximal torus whose root datum has a base `b'`
indexed by `κ` with the Cartan matrix the principal submatrix of that of `b` on `ε`. -/
theorem exists_levi_derived_subBase
    (b : (reductiveRootDatum I hred hT).Base) {κ : Type*} [Fintype κ] (ε : κ → b.support)
    (hε : Function.Injective ε) :
    ∃ c : Cocharacter k (Spec[k] A),
      ∃ (_ : Algebra.FiniteType k ((A ⧸ dynamicLeviIdeal k A c) ⧸
          derivedIdeal k (A ⧸ dynamicLeviIdeal k A c))),
      ∃ (_ : IsDomain ((A ⧸ dynamicLeviIdeal k A c) ⧸ derivedIdeal k (A ⧸ dynamicLeviIdeal k A c)))
        (hred' : IsReductive k (Spec[k] ((A ⧸ dynamicLeviIdeal k A c) ⧸
          derivedIdeal k (A ⧸ dynamicLeviIdeal k A c))))
        (I' : Ideal ((A ⧸ dynamicLeviIdeal k A c) ⧸ derivedIdeal k (A ⧸ dynamicLeviIdeal k A c)))
        (_ : I'.IsHopfIdeal k) (_ : IsDomain (((A ⧸ dynamicLeviIdeal k A c) ⧸
          derivedIdeal k (A ⧸ dynamicLeviIdeal k A c)) ⧸ I'))
        (hT' : IsMaxTorusIdeal k ((A ⧸ dynamicLeviIdeal k A c) ⧸
          derivedIdeal k (A ⧸ dynamicLeviIdeal k A c)) I'),
        ∃ (b' : (reductiveRootDatum I' hred' hT').Base) (e : κ ≃ b'.support),
          ∀ s t, b'.cartanMatrix (e s) (e t) = b.cartanMatrix (ε s) (ε t) := by
  obtain ⟨c, hc, hcS⟩ := exists_cochar_vanishing_on I hred hT b (Set.range ε)
  obtain ⟨h₁, h₂, h₃, I', h₄, h₅, h₆, b', e, h₇, -⟩ :=
    levi_derived_subBase_of_cochar I hred hT b ε hε c hc hcS
  exact ⟨c, h₁, h₂, h₃, I', h₄, h₅, h₆, b', e, h₇⟩

/-- **Derived Levi subgroups of a given type.** If `G` has Dynkin type `t` and the Cartan matrix of
`t'` is the principal submatrix of that of `t` on an injective `f : Fin t'.rank → Fin t.rank`, then
some Levi subgroup `L ⊇ T` of `G` has derived group connected reductive of type `t'`. -/
theorem exists_levi_derived_isOfDynkinType (t t' : SimpleDynkinType)
    {f : Fin t'.rank → Fin t.rank} (hf : Function.Injective f)
    (hcart : t'.cartanMatrix = t.cartanMatrix.submatrix f f)
    (hG : IsOfDynkinType I hred hT t) :
    ∃ c : Cocharacter k (Spec[k] A),
      ∃ (_ : Algebra.FiniteType k ((A ⧸ dynamicLeviIdeal k A c) ⧸
          derivedIdeal k (A ⧸ dynamicLeviIdeal k A c))),
      ∃ (_ : IsDomain ((A ⧸ dynamicLeviIdeal k A c) ⧸ derivedIdeal k (A ⧸ dynamicLeviIdeal k A c)))
        (hred' : IsReductive k (Spec[k] ((A ⧸ dynamicLeviIdeal k A c) ⧸
          derivedIdeal k (A ⧸ dynamicLeviIdeal k A c))))
        (I' : Ideal ((A ⧸ dynamicLeviIdeal k A c) ⧸ derivedIdeal k (A ⧸ dynamicLeviIdeal k A c)))
        (_ : I'.IsHopfIdeal k) (_ : IsDomain (((A ⧸ dynamicLeviIdeal k A c) ⧸
          derivedIdeal k (A ⧸ dynamicLeviIdeal k A c)) ⧸ I'))
        (hT' : IsMaxTorusIdeal k ((A ⧸ dynamicLeviIdeal k A c) ⧸
          derivedIdeal k (A ⧸ dynamicLeviIdeal k A c)) I'),
        IsOfDynkinType I' hred' hT' t' := by
  obtain ⟨b, e, he⟩ := hG
  obtain ⟨c, h1, h2, h3, I', h4, h5, h6, b', e', hb'⟩ :=
    exists_levi_derived_subBase I hred hT b (fun s => e (f s))
      (fun s u h => hf (e.injective h))
  refine ⟨c, h1, h2, h3, I', h4, h5, h6, b', e', ?_⟩
  ext s u
  rw [Matrix.submatrix_apply, hb', hcart, Matrix.submatrix_apply, ← he]
  rfl

open SimpleDynkinType in
/-- The first six nodes of `E₈` span a diagram of type `E₆`. -/
theorem cartanMatrixE6_eq_submatrix_E8 :
    cartanMatrixE8.submatrix (Fin.castLE (by norm_num : 6 ≤ 8))
      (Fin.castLE (by norm_num : 6 ≤ 8)) = cartanMatrixE6 := by
  rw [cartanMatrixE8_eq, cartanMatrixE6_eq]; decide +kernel

open SimpleDynkinType in
/-- **`E₆` as a derived Levi subgroup of `E₇`**: for `G` of type `E₇` there is a Levi subgroup
`L ⊇ T` (the one for the first six Bourbaki nodes) whose derived group has type `E₆`. -/
theorem exists_levi_derived_E6_of_E7 (hG : IsOfDynkinType I hred hT .E7) :
    ∃ c : Cocharacter k (Spec[k] A),
      ∃ (_ : Algebra.FiniteType k ((A ⧸ dynamicLeviIdeal k A c) ⧸
          derivedIdeal k (A ⧸ dynamicLeviIdeal k A c))),
      ∃ (_ : IsDomain ((A ⧸ dynamicLeviIdeal k A c) ⧸ derivedIdeal k (A ⧸ dynamicLeviIdeal k A c)))
        (hred' : IsReductive k (Spec[k] ((A ⧸ dynamicLeviIdeal k A c) ⧸
          derivedIdeal k (A ⧸ dynamicLeviIdeal k A c))))
        (I' : Ideal ((A ⧸ dynamicLeviIdeal k A c) ⧸ derivedIdeal k (A ⧸ dynamicLeviIdeal k A c)))
        (_ : I'.IsHopfIdeal k) (_ : IsDomain (((A ⧸ dynamicLeviIdeal k A c) ⧸
          derivedIdeal k (A ⧸ dynamicLeviIdeal k A c)) ⧸ I'))
        (hT' : IsMaxTorusIdeal k ((A ⧸ dynamicLeviIdeal k A c) ⧸
          derivedIdeal k (A ⧸ dynamicLeviIdeal k A c)) I'),
        IsOfDynkinType I' hred' hT' .E6 :=
  exists_levi_derived_isOfDynkinType I hred hT .E7 .E6
    (f := Fin.castLE (by norm_num : 6 ≤ 7)) (Fin.castLE_injective _)
    cartanMatrixE6_eq_submatrix_E7.symm hG

open SimpleDynkinType in
/-- **`E₆` as a derived Levi subgroup of `E₈`** (first six nodes). -/
theorem exists_levi_derived_E6_of_E8 (hG : IsOfDynkinType I hred hT .E8) :
    ∃ c : Cocharacter k (Spec[k] A),
      ∃ (_ : Algebra.FiniteType k ((A ⧸ dynamicLeviIdeal k A c) ⧸
          derivedIdeal k (A ⧸ dynamicLeviIdeal k A c))),
      ∃ (_ : IsDomain ((A ⧸ dynamicLeviIdeal k A c) ⧸ derivedIdeal k (A ⧸ dynamicLeviIdeal k A c)))
        (hred' : IsReductive k (Spec[k] ((A ⧸ dynamicLeviIdeal k A c) ⧸
          derivedIdeal k (A ⧸ dynamicLeviIdeal k A c))))
        (I' : Ideal ((A ⧸ dynamicLeviIdeal k A c) ⧸ derivedIdeal k (A ⧸ dynamicLeviIdeal k A c)))
        (_ : I'.IsHopfIdeal k) (_ : IsDomain (((A ⧸ dynamicLeviIdeal k A c) ⧸
          derivedIdeal k (A ⧸ dynamicLeviIdeal k A c)) ⧸ I'))
        (hT' : IsMaxTorusIdeal k ((A ⧸ dynamicLeviIdeal k A c) ⧸
          derivedIdeal k (A ⧸ dynamicLeviIdeal k A c)) I'),
        IsOfDynkinType I' hred' hT' .E6 :=
  exists_levi_derived_isOfDynkinType I hred hT .E8 .E6
    (f := Fin.castLE (by norm_num : 6 ≤ 8)) (Fin.castLE_injective _)
    cartanMatrixE6_eq_submatrix_E8.symm hG

end Group

end GroupScheme
end AlgebraicGeometry
