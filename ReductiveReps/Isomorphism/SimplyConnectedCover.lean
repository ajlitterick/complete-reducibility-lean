/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.Isomorphism.CentralStep
import AlgGroups.Structure.Cited.CitedIsogeny

/-!
# The simply connected cover of a semisimple group

* `corootLattice`: the subgroup of `Y(T)` spanned by the coroots. It has finite index if `G` is semisimple, and `G` is simply connected if it is `Y(T)`.
* `IsCentralStep.index_corootLattice_lt`: the index drops along an isogeny which divides a character that is not divisible in `X(T)`.
* `centralIsogenyFromSimplyConnected`: **every semisimple group has a central isogeny from a simply connected group.**
-/

universe u

open CategoryTheory AlgebraicGeometry ReflectionParabolic

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]
  {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

/-- The subgroup of `Y(T)` spanned by the coroots. -/
noncomputable def corootLattice (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I) :
    AddSubgroup (CharLattice k I →+ ℤ) := AddSubgroup.closure (Set.range (reductiveRootDatum I hred hT).coroot)

section Basic

variable {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}

theorem mem_corootLattice {y : CharLattice k I →+ ℤ} :
    y ∈ corootLattice I hred hT ↔ y ∈ Submodule.span ℤ (Set.range (reductiveRootDatum I hred hT).coroot) := by
  rw [corootLattice, ← Submodule.span_int_eq_addSubgroupClosure]; rfl

theorem isSimplyConnected_iff_corootLattice : IsSimplyConnected I hred hT ↔ corootLattice I hred hT = ⊤ := by
  rw [IsSimplyConnected, Submodule.eq_top_iff', AddSubgroup.eq_top_iff']
  exact forall_congr' fun y => mem_corootLattice.symm

theorem index_corootLattice_ne_zero (hss : IsSemisimpleGroup I hred hT) : (corootLattice I hred hT).index ≠ 0 := by
  have := free_charLattice I hT.isTorus
  have := moduleFinite_charLattice I hT.isTorus
  have : Module.Finite ℤ (CharLattice k I →+ ℤ) := Module.Finite.equiv (addMonoidHomLequivInt (A := CharLattice k I) (B := ℤ) ℤ).symm
  let C := Submodule.span ℤ (Set.range (reductiveRootDatum I hred hT).coroot)
  have h1 : Finite ((CharLattice k I →+ ℤ) ⧸ C) := Module.finite_of_fg_torsion _ fun {x} => by
    obtain ⟨y, rfl⟩ := C.mkQ_surjective x
    obtain ⟨n, hn, h⟩ := hss.exists_smul_mem_corootSpan (hred := hred) (hT := hT) y
    refine ⟨⟨n, mem_nonZeroDivisors_of_ne_zero hn⟩, ?_⟩
    change n • C.mkQ y = 0
    rw [← map_zsmul]
    exact (Submodule.Quotient.mk_eq_zero C).2 h
  have h2 : corootLattice I hred hT = C.toAddSubgroup := AddSubgroup.ext fun y => mem_corootLattice
  rw [h2]
  have : Finite ((CharLattice k I →+ ℤ) ⧸ C.toAddSubgroup) := h1
  exact AddSubgroup.index_ne_zero_of_finite

/-- If `G` is not simply connected, then some dominant character is divisible by `ℓ` on the coroots, but not in `X(T)`. -/
theorem exists_not_divisible (hss : IsSemisimpleGroup I hred hT) (b : (reductiveRootDatum I hred hT).Base) (hsc : ¬ IsSimplyConnected I hred hT) :
    ∃ (ℓ : ℕ) (χ : CharLattice k I), 0 < ℓ ∧ Dominant b χ ∧ (∀ i ∈ b.support, (ℓ : ℤ) ∣ (weylRootDatum I hred hT).coroot i.1 χ) ∧ ∀ x : CharLattice k I, ℓ • x ≠ χ := by
  classical
  obtain ⟨N, ω, hN, hω⟩ := exists_multiple_fundamental b
  by_contra hcon
  push Not at hcon
  have h1 : ∀ i, ∃ x, N • x = ω i := fun i => hcon N (ω i) hN (fun j hj => by rw [hω i ⟨j, hj⟩]; split_ifs <;> simp)
    fun j hj => by rw [hω i ⟨j, hj⟩]; split_ifs <;> simp
  choose x hx using h1
  have h2 : ∀ i j : b.support, (weylRootDatum I hred hT).coroot j.1.1 (x i) = if i = j then 1 else 0 := fun i j => by
    have h3 := hω i j
    rw [← hx i, map_nsmul, nsmul_eq_mul] at h3
    have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
    refine mul_left_cancel₀ hN' (h3.trans ?_)
    split_ifs <;> simp
  refine hsc (isSimplyConnected_iff_corootLattice.2 ((AddSubgroup.eq_top_iff' _).2 fun y => ?_))
  have h3 : y = ∑ i : b.support, y (x i) • (reductiveRootDatum I hred hT).coroot i.1 := AddMonoidHom.ext fun z => by
    have h4 : z = ∑ i : b.support, (weylRootDatum I hred hT).coroot i.1.1 z • x i := by
      refine sub_eq_zero.1 (eq_zero_of_labels_of_isSemisimple (b := b) hss fun j hj => ?_)
      have h6 : ∀ i : b.support, (weylRootDatum I hred hT).coroot j.1 ((weylRootDatum I hred hT).coroot i.1.1 z • x i) =
          if i = ⟨j, hj⟩ then (weylRootDatum I hred hT).coroot j.1 z else 0 := fun i => by
        rw [map_zsmul, h2 i ⟨j, hj⟩, smul_eq_mul]
        split_ifs with h
        · rw [h, mul_one]
        · rw [mul_zero]
      rw [map_sub, map_sum, Finset.sum_congr rfl fun i _ => h6 i, Finset.sum_ite_eq' Finset.univ]
      simp
    conv_lhs => rw [h4]
    rw [map_sum, AddMonoidHom.finsetSum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, smul_eq_mul, mul_comm]; rfl
  rw [h3, corootLattice]
  exact sum_mem fun i _ => zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self i.1)) _

end Basic

section Step

variable {A' : Type u} [CommRing A'] [HopfAlgebra k A'] [Algebra.FiniteType k A'] [IsDomain A'] {f : A →ₐc[k] A'}
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] {I' : Ideal A'} [I'.IsHopfIdeal k] [IsDomain (A' ⧸ I')]
  {hred : IsReductive k (Spec[k] A)} {hred' : IsReductive k (Spec[k] A')}
  {hT : IsMaxTorusIdeal k A I} {hT' : IsMaxTorusIdeal k A' I'} {hle : I ≤ I'.comap f}

/-- The restriction of characters has finite index. -/
theorem exists_nsmul_eq_charLatticeRes (hle : I ≤ I'.comap f) (hT : IsMaxTorusIdeal k A I) (hT' : IsMaxTorusIdeal k A' I')
    (hfin : ((kPointsPullHom (k := k) f).ker : Set (WithConv (A' →ₐ[k] k))).Finite) (hI : I'.comap f = I) (x : CharLattice k I') :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ z, charLatticeRes f I I' hle z = n • x := by
  have := free_charLattice I' hT'.isTorus
  have := moduleFinite_charLattice I' hT'.isTorus
  let R := LinearMap.range (charLatticeRes f I I' hle).toIntLinearMap
  have h1 : Module.finrank ℤ R = Module.finrank ℤ (CharLattice k I') := by
    rw [LinearMap.finrank_range_of_inj (charLatticeRes_injective f I I' hle hI), finrank_charLattice_eq_algDim I hT.isTorus,
      finrank_charLattice_eq_algDim I' hT'.isTorus, algDim_torus_eq_of_finite_ker hfin hI]
  have h2 : Finite (CharLattice k I' ⧸ R) := Submodule.finiteQuotientOfFreeOfRankEq R h1
  refine ⟨Nat.card (CharLattice k I' ⧸ R), Int.natCast_ne_zero.2 Nat.card_pos.ne', ?_⟩
  have h3 : (Nat.card (CharLattice k I' ⧸ R) : ℤ) • R.mkQ x = 0 := by rw [natCast_zsmul]; exact card_nsmul_eq_zero'
  rw [← map_zsmul] at h3
  exact (Submodule.Quotient.mk_eq_zero R).1 h3

/-- The source of a central isogeny onto a semisimple group is semisimple. -/
theorem IsCentralStep.isSemisimpleGroup (h : IsCentralStep f I I' hred hred' hT hT' hle) (hss : IsSemisimpleGroup I hred hT)
    (hfin : ((kPointsPullHom (k := k) f).ker : Set (WithConv (A' →ₐ[k] k))).Finite) : IsSemisimpleGroup I' hred' hT' := fun x hx => by
  have := free_charLattice I' hT'.isTorus
  obtain ⟨n, hn, z, hz⟩ := exists_nsmul_eq_charLatticeRes hle hT hT' hfin h.1 x
  have hz0 : z = 0 := hss z fun i => by
    rw [← (h.2.2.2 i ⟨_, h.2.2.1.mapsTo i.2⟩ rfl).1]
    change (reductiveRootDatum I' hred' hT').coroot _ (charLatticeRes f I I' hle z) = 0
    rw [hz, map_zsmul, hx, smul_zero]
  rw [hz0, map_zero] at hz
  exact (smul_eq_zero.1 hz.symm).resolve_left hn

/-- **The index of the coroot lattice drops.** -/
theorem IsCentralStep.index_corootLattice_lt (h : IsCentralStep f I I' hred hred' hT hT' hle) (hss : IsSemisimpleGroup I hred hT)
    (hfin : ((kPointsPullHom (k := k) f).ker : Set (WithConv (A' →ₐ[k] k))).Finite) {ℓ : ℕ} {χ : CharLattice k I} {χ' : CharLattice k I'}
    (hχ : ℓ • χ' = charLatticeRes f I I' hle χ) (hdiv : ∀ x : CharLattice k I, ℓ • x ≠ χ) :
    (corootLattice I' hred' hT').index < (corootLattice I hred hT).index := by
  have := free_charLattice I hT.isTorus
  have := moduleFinite_charLattice I hT.isTorus
  have := free_charLattice I' hT'.isTorus
  let D : (CharLattice k I' →+ ℤ) →+ (CharLattice k I →+ ℤ) := AddMonoidHom.mk' (fun y => y.comp (charLatticeRes f I I' hle)) fun _ _ => rfl
  have hD : D.ker = ⊥ := (AddSubgroup.eq_bot_iff_forall _).2 fun y hy => AddMonoidHom.ext fun x => by
    obtain ⟨n, hn, z, hz⟩ := exists_nsmul_eq_charLatticeRes hle hT hT' hfin h.1 x
    have h1 : y (charLatticeRes f I I' hle z) = 0 := DFunLike.congr_fun (AddMonoidHom.mem_ker.1 hy) z
    rw [hz, map_zsmul] at h1
    exact (smul_eq_zero.1 h1).resolve_left hn
  have hmap : (corootLattice I' hred' hT').map D = corootLattice I hred hT := by
    rw [corootLattice, corootLattice, AddMonoidHom.map_closure]
    congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨i', rfl⟩, rfl⟩
      obtain ⟨α, hα, hα'⟩ := h.2.2.1.surjOn i'.2
      exact ⟨⟨α, hα⟩, (h.2.2.2 ⟨α, hα⟩ i' hα').1.symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨⟨_, h.2.2.1.mapsTo i.2⟩, rfl⟩, (h.2.2.2 i ⟨_, h.2.2.1.mapsTo i.2⟩ rfl).1⟩
  have hrange : D.range.index ≠ 1 := fun h1 => by
    rw [AddSubgroup.index_eq_one] at h1
    let B := Module.Free.chooseBasis ℤ (CharLattice k I)
    have h2 : ∀ j, ∃ r : ℤ, B.repr χ j = ℓ * r := fun j => by
      obtain ⟨y, hy⟩ : (B.coord j).toAddMonoidHom ∈ D.range := h1 ▸ AddSubgroup.mem_top _
      refine ⟨y χ', ?_⟩
      have h3 : y (charLatticeRes f I I' hle χ) = B.repr χ j := DFunLike.congr_fun hy χ
      rw [← h3, ← hχ, map_nsmul, nsmul_eq_mul]
    choose r hr using h2
    refine hdiv (∑ j, r j • B j) ?_
    rw [Finset.smul_sum]
    conv_rhs => rw [← B.sum_repr χ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hr, mul_smul, natCast_zsmul]
  have hidx := AddSubgroup.index_map (corootLattice I' hred' hT') D
  rw [hmap, hD, sup_bot_eq] at hidx
  have h0 := index_corootLattice_ne_zero hss
  rw [hidx] at h0 ⊢
  have h2 := right_ne_zero_of_mul h0
  exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero (left_ne_zero_of_mul h0)) (by omega)

/-- The composite of two central isogenies. -/
theorem IsCentralStep.trans {A₂ : Type u} [CommRing A₂] [HopfAlgebra k A₂] [Algebra.FiniteType k A₂] [IsDomain A₂] {g : A' →ₐc[k] A₂}
    {I₂ : Ideal A₂} [I₂.IsHopfIdeal k] [IsDomain (A₂ ⧸ I₂)] {hred₂ : IsReductive k (Spec[k] A₂)} {hT₂ : IsMaxTorusIdeal k A₂ I₂}
    {hle₂ : I' ≤ I₂.comap g} (h : IsCentralStep f I I' hred hred' hT hT' hle) (h' : IsCentralStep g I' I₂ hred' hred₂ hT' hT₂ hle₂) :
    ∃ hle₃ : I ≤ I₂.comap (g.comp f), IsCentralStep (g.comp f) I I₂ hred hred₂ hT hT₂ hle₃ := by
  have hle₃ : I ≤ I₂.comap (g.comp f) := fun a ha => hle₂ (hle ha)
  have hres : ∀ χ, charLatticeRes (g.comp f) I I₂ hle₃ χ = charLatticeRes g I' I₂ hle₂ (charLatticeRes f I I' hle χ) := fun χ => by
    apply Additive.toMul.injective
    apply GroupLike.val_injective
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (Additive.toMul χ).val
    change quotLiftBialgHom I _ _ (Additive.toMul χ).val = quotLiftBialgHom I' _ _ (quotLiftBialgHom I _ _ (Additive.toMul χ).val)
    rw [← ha]; rfl
  refine ⟨hle₃, ?_, h'.2.1.comp h.2.1, ?_, fun i i₂ hi => ?_⟩
  · ext a
    have h1 : f a ∈ I'  ↔ a ∈ I := by rw [← h.1]; rfl
    have h2 : g (f a) ∈ I₂ ↔ f a ∈ I' := by rw [← h'.1]; rfl
    exact h2.trans h1
  · exact (h'.2.2.1.comp h.2.2.1).congr fun χ _ => (hres χ).symm
  · have hi' := h.2.2.1.mapsTo i.2
    obtain ⟨h1, h2⟩ := h.2.2.2 i ⟨_, hi'⟩ rfl
    obtain ⟨h3, h4⟩ := h'.2.2.2 ⟨_, hi'⟩ i₂ ((hres _).symm.trans hi)
    refine ⟨AddMonoidHom.ext fun χ => ?_, (h2.comp h4).congr fun D _ => rfl⟩
    have h5 := DFunLike.congr_fun h3 (charLatticeRes f I I' hle χ)
    have h6 := DFunLike.congr_fun h1 χ
    change (reductiveRootDatum I₂ hred₂ hT₂).coroot i₂ (charLatticeRes (g.comp f) I I₂ hle₃ χ) = _
    rw [hres]
    exact h5.trans h6

/-- The identity is a central isogeny. -/
theorem isCentralStep_id : ∃ hle : I ≤ I.comap (BialgHom.id k A), IsCentralStep (BialgHom.id k A) I I hred hred hT hT hle := by
  have hle : I ≤ I.comap (BialgHom.id k A) := fun a ha => ha
  have hres : ∀ χ, charLatticeRes (BialgHom.id k A) I I hle χ = χ := fun χ => by
    apply Additive.toMul.injective
    apply GroupLike.val_injective
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (Additive.toMul χ).val
    change quotLiftBialgHom I _ _ (Additive.toMul χ).val = (Additive.toMul χ).val
    rw [← ha]; rfl
  refine ⟨hle, rfl, Function.injective_id, (Set.bijOn_id _).congr fun χ _ => (hres χ).symm, fun i i' hi => ?_⟩
  obtain rfl : i = i' := Subtype.ext ((hres _).symm.trans hi)
  refine ⟨AddMonoidHom.ext fun χ => congrArg _ (hres χ), (Set.bijOn_id _).congr fun D _ => rfl⟩

end Step

variable (k) in
/-- **Every semisimple group has a central isogeny from a simply connected group**, which maps the root subgroups isomorphically. -/
theorem centralIsogenyFromSimplyConnected : CentralIsogenyFromSimplyConnected k := by
  suffices key : ∀ (N : ℕ) (A : Type u) [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
      (hred : IsReductive k (Spec[k] A)) (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hT : IsMaxTorusIdeal k A I),
      IsSemisimpleGroup I hred hT → (corootLattice I hred hT).index = N →
      ∃ (A' : Type u) (_ : CommRing A') (_ : HopfAlgebra k A') (_ : Algebra.FiniteType k A')
        (_ : IsDomain A') (hred' : IsReductive k (Spec[k] A'))
        (I' : Ideal A') (_ : I'.IsHopfIdeal k) (_ : IsDomain (A' ⧸ I'))
        (hT' : IsMaxTorusIdeal k A' I') (f : A →ₐc[k] A') (hle : I ≤ I'.comap f),
        IsCentralStep f I I' hred hred' hT hT' hle ∧ IsSimplyConnected I' hred' hT' by
    intro A _ _ _ _ hred I _ _ hT hss
    obtain ⟨A', i1, i2, i3, i4, hred', I', i5, i6, hT', f, hle, h, hsc⟩ := key _ A hred I hT hss rfl
    exact ⟨A', i1, i2, i3, i4, hred', I', i5, i6, hT', f, hle, h.1, h.2.1, hsc, h.2.2⟩
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro A _ _ _ _ hred I _ _ hT hss hN
    by_cases hsc : IsSimplyConnected I hred hT
    · obtain ⟨hle, h⟩ := isCentralStep_id (hred := hred) (hT := hT)
      exact ⟨A, _, _, inferInstance, inferInstance, hred, I, inferInstance, inferInstance, hT, _, hle, h, hsc⟩
    · have := finite_rootSet_subtype I hT
      have := isReduced_reductiveRootDatum I hred hT
      have := moduleFinite_charLattice I hT.isTorus
      obtain ⟨b⟩ : Nonempty (reductiveRootDatum I hred hT).Base := nonempty_base_of_rootDatum _
      obtain ⟨ℓ, χ, hℓ, hχ, hdiv, hnd⟩ := exists_not_divisible hss b hsc
      obtain ⟨A', i1, i2, i3, i4, hred', I', i5, i6, hT', f, hle, h, hfin, χ', hχ'⟩ := exists_centralStep hss hχ hℓ hdiv
      obtain ⟨A₂, j1, j2, j3, j4, hred₂, I₂, j5, j6, hT₂, g, hle₂, h', hsc'⟩ :=
        ih _ (hN ▸ h.index_corootLattice_lt hss hfin hχ' hnd) A' hred' I' hT' (h.isSemisimpleGroup hss hfin) rfl
      obtain ⟨hle₃, h₃⟩ := h.trans h'
      exact ⟨A₂, j1, j2, j3, j4, hred₂, I₂, j5, j6, hT₂, _, hle₃, h₃, hsc'⟩

end GroupScheme
end AlgebraicGeometry
