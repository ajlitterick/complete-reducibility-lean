import AlgGroups.Structure.Subgroups.SubgroupRankBound

/-!
# Nonzero pairings detect the rank of a component

The coroots with positive pairing against a weight span, up to
nonzero multiples, every component on which the weight is nontrivial.
Reflection in a coroot with zero pairing preserves the positive set.
-/

open RootPairing

namespace AlgebraicGeometry.GroupScheme.LowHeight

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (P : RootDatum ι X Y)
    (f : Y →ₗ[ℤ] ℤ)

private def positiveSpan : Submodule ℤ Y :=
  Submodule.span ℤ (Set.range fun i : {i // 0 < f (P.coroot i)} => P.coroot i.val)

private theorem mem_positiveSpan {i : ι} (hi : f (P.coroot i) ≠ 0) :
    P.coroot i ∈ positiveSpan P f := by
  have hm : ∀ j, 0 < f (P.coroot j) → P.coroot j ∈ positiveSpan P f :=
    fun j hj => Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩
  rcases hi.lt_or_gt with hi | hi
  · have he : P.coroot (P.reflectionPerm i i) = -P.coroot i := by
      rw [P.coroot_reflectionPerm,P.coreflection_apply_self]
    have h := hm (P.reflectionPerm i i) (by rw [he,map_neg]; omega)
    rwa [he,Submodule.neg_mem_iff] at h
  exact hm i hi

private theorem scale_mem_of_pairing {i j : ι} (h : P.pairing i j ≠ 0)
    (hj : ∃ m : ℤ, m ≠ 0 ∧ m • P.coroot j ∈ positiveSpan P f) :
    ∃ n : ℤ, n ≠ 0 ∧ n • P.coroot i ∈ positiveSpan P f := by
  by_cases hi : f (P.coroot i) = 0
  · have ht : ∃ l, 0 < f (P.coroot l) ∧ P.pairing i l ≠ 0 := by
      by_contra! hz
      have hle : positiveSpan P f ≤ LinearMap.ker (P.root' i) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨l,rfl⟩
        rw [SetLike.mem_coe,LinearMap.mem_ker,P.root'_coroot_eq_pairing]
        exact hz l.val l.property
      obtain ⟨m,hm,hj⟩ := hj
      have he := LinearMap.mem_ker.mp (hle hj)
      rw [map_smul,P.root'_coroot_eq_pairing,smul_eq_mul] at he
      exact mul_ne_zero hm h he
    obtain ⟨l,hl,hil⟩ := ht
    have hr : f (P.coroot (P.reflectionPerm i l)) ≠ 0 := by
      rw [P.coroot_reflectionPerm,P.coreflection_apply_coroot,map_sub,map_smul,hi,
        smul_zero,sub_zero]
      exact hl.ne'
    have hm := (positiveSpan P f).sub_mem (mem_positiveSpan P f hl.ne') (mem_positiveSpan P f hr)
    rw [P.coroot_reflectionPerm,P.coreflection_apply_coroot,sub_sub_cancel] at hm
    exact ⟨P.pairing i l,hil,hm⟩
  exact ⟨1,one_ne_zero,by rw [one_smul]; exact mem_positiveSpan P f hi⟩

private theorem scale_mem_of_component {i j : ι} (he : rootComp P i = rootComp P j) :
    (∃ n : ℤ, n ≠ 0 ∧ n • P.coroot i ∈ positiveSpan P f) ↔
      (∃ n : ℤ, n ≠ 0 ∧ n • P.coroot j ∈ positiveSpan P f) := by
  induction rootComp_eq_iff.mp he with
  | rel i j hij =>
    exact ⟨scale_mem_of_pairing P f (fun h => hij (P.pairing_eq_zero_iff'.mpr h)),
      scale_mem_of_pairing P f hij⟩
  | refl => rfl
  | symm _ _ h ih => exact (ih (rootComp_eq_iff.mpr h)).symm
  | trans _ _ _ h h' ih ih' =>
    exact (ih (rootComp_eq_iff.mpr h)).trans (ih' (rootComp_eq_iff.mpr h'))

theorem rank_le_sum_max [Fintype ι] (b : P.Base) {i : ι} (hi : f (P.coroot i) ≠ 0) :
    ((compDynkinType b (compOfRoot b i)).rank : ℤ) ≤ ∑ j, max 0 (f (P.coroot j)) := by
  classical
  let C := compOfRoot b i
  have hm (j : compSupport b C) :
      ∃ m : ℤ, m ≠ 0 ∧ m • P.coroot j.val.val ∈ positiveSpan P f := by
    have he : rootComp P j.val.val = rootComp P i :=
      (rootComp_eq_iff_compOfRoot_eq b).mpr ((compOfRoot_of_mem_support b j.val).trans j.property)
    exact (scale_mem_of_component P f he).mpr ⟨1,one_ne_zero,by
      rw [one_smul]; exact mem_positiveSpan P f hi⟩
  choose m hn hm using hm
  let v : compSupport b C → positiveSpan P f := fun j => ⟨_,hm j⟩
  have hli : LinearIndependent ℤ (fun j : compSupport b C => P.coroot j.val.val) :=
    b.linearIndepOn_coroot.comp (fun j : compSupport b C => j.val) Subtype.val_injective
  have hv : LinearIndependent ℤ v :=
    LinearIndependent.of_comp (positiveSpan P f).subtype
      (hli.smul_of_isRightRegular (w := m) (fun j => fun _ _ h => mul_right_cancel₀ (hn j) h))
  let u := fun j : {j // 0 < f (P.coroot j)} => P.coroot j.val
  have : Module.Finite ℤ (positiveSpan P f) :=
    Module.Finite.span_of_finite ℤ (Set.finite_range u)
  have hcard : Fintype.card (compSupport b C) ≤ Fintype.card {j // 0 < f (P.coroot j)} :=
    hv.fintype_card_le_finrank.trans (finrank_range_le_card u)
  rw [rank_compDynkinType_eq_card]
  refine (Int.ofNat_le.mpr hcard).trans ?_
  rw [Fintype.card_subtype,← Finset.sum_boole]
  exact Finset.sum_le_sum fun j _ => by split <;> omega

end AlgebraicGeometry.GroupScheme.LowHeight
