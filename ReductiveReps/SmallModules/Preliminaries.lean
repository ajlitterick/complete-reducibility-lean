/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.SimpleFactors.Simple
import ReductiveReps.HighestWeight.Casimir
import ReductiveReps.HighestWeight.LinkedLevi
import ReductiveReps.HighestWeight.PAdic
import ReductiveReps.Weights.ShortRootModule
import ReductiveReps.SmallModules.SaturatedWeights

/-!
# Auxiliary results on roots and weights

Let `G = Spec A` be connected reductive over an algebraically closed field, with maximal torus `T = Spec (A ⧸ I)`.

* `rootComp_eq_of_isOfDynkinType`: the root system of a group of simple type is irreducible.
* `cor_refl`, `refl_mem`, `wt_refl_ne_bot`: reflections of coroots, roots and weights.
* `finrank_charLattice_of_hasFundamental`: the rank of `T` is the number of simple roots if `G` is semisimple and the fundamental weights exist in `X(T)`.
* `finrank_wt_eq_one`: the conjugates of the highest weight of a simple module have multiplicity one.
* `wt_comp_subPt`, `coroot_subquot`: weight spaces and coroots for a closed subgroup which contains the torus.
* `IsShortFamily.cor_le`, `IsShortFamily.isSaturatedSet`: for the short roots of a root system of type `B_n` or `G₂` as in `IsShortFamily`, the largest value of the coroots at the
  weights of a module, and a condition for a saturated set of weights.
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct ReflectionParabolic RootPairing

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

omit [IsAlgClosed k] in
/-- A positive integer `n < p` is not zero in a field of characteristic `p`. -/
theorem natCast_ne_zero_of_lt (p : ℕ) [Fact p.Prime] [CharP k p] {n : ℕ} (hn : 0 < n) (hp : n < p) : (n : k) ≠ 0 := fun h0 =>
  absurd (Nat.le_of_dvd hn ((CharP.cast_eq_zero_iff k p n).1 h0)) (by omega)

section Weights

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}

/-- The root system of a group of simple type is irreducible. -/
theorem rootComp_eq_of_isOfDynkinType {t : SimpleDynkinType} (ht : IsOfDynkinType I hred hT t) (hc : t.IsCanonical) (i j : rootSet I hT.isTorus) :
    rootComp (reductiveRootDatum I hred hT) i = rootComp (reductiveRootDatum I hred hT) j := by
  have := ht.subsingleton_groupRootComponent hc
  exact Subsingleton.elim (α := GroupRootComponent I hred hT) _ _

/-! ### Reflections -/

namespace SmallModule

theorem s_smul_eq {b : CharLattice k I} (hb : b ∈ rootSet I hT.isTorus) (x : CharLattice k I) :
    (weylRootDatum I hred hT).s b • x = x - cor hred hT b x • b := (weylRootDatum I hred hT).s_smul hb x

/-- The coroot of `s_b a`. -/
theorem cor_refl {a b : CharLattice k I} (ha : a ∈ rootSet I hT.isTorus) (hb : b ∈ rootSet I hT.isTorus) (x : CharLattice k I) :
    cor hred hT (a - cor hred hT b a • b) x = cor hred hT a x - cor hred hT b x * cor hred hT a b := by
  rw [← s_smul_eq hb, cor_smul _ ha, (weylRootDatum I hred hT).s_inv_smul hb, s_smul_eq hb, map_sub, map_zsmul, smul_eq_mul]

theorem refl_mem {a b : CharLattice k I} (ha : a ∈ rootSet I hT.isTorus) (hb : b ∈ rootSet I hT.isTorus) : a - cor hred hT b a • b ∈ rootSet I hT.isTorus := by
  rw [← s_smul_eq hb]; exact smul_mem_rootSet I hT.isTorus _ ha

end SmallModule

variable {V : Type*} [AddCommGroup V] [Module k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V} {b : (reductiveRootDatum I hred hT).Base}

/-- If the group is semisimple and has fundamental weights, then the labels are coordinates of `X(T)`. -/
theorem finrank_charLattice_of_hasFundamental (hf : HasFundamental b) (hss : IsSemisimpleGroup I hred hT) :
    Module.finrank ℤ (CharLattice k I) = b.support.card := by
  let φ : CharLattice k I →+ (b.support → ℤ) := AddMonoidHom.mk' (fun x i => (weylRootDatum I hred hT).coroot i.1.1 x) fun x y => funext fun i => map_add _ x y
  have hφ : Function.Bijective φ := ⟨(injective_iff_map_eq_zero _).2 fun x hx => eq_zero_of_labels_of_isSemisimple (b := b) hss fun i hi => congrFun hx ⟨i, hi⟩,
    fun c => (hf c).imp fun x hx => funext hx⟩
  rw [(LinearEquiv.ofBijective φ.toIntLinearMap hφ).finrank_eq, Module.finrank_pi, Fintype.card_coe]

/-- The highest weight of a simple module has multiplicity one, and so do its conjugates. -/
theorem finrank_wt_eq_one [FiniteDimensional k V] (hρ : IsRational ρ) (hs : NoSub ρ) {lam : CharLattice k I} (h : IsHighest b ρ lam) (w : WeylGroup k I)
    {ν : CharLattice k I} (hν : w • ν = lam) : Module.finrank k (wt I ρ ν) = 1 := by
  obtain ⟨y, hy⟩ := exists_posOn b
  rw [← finrank_wt_smul w, hν]
  exact finrank_wt_eq_one_of_isTop hred hT hρ hs hy.isRegularCochar (h.isTop hy)

variable (hred hT) in
/-- Reflections preserve the set of weights. -/
theorem wt_refl_ne_bot [FiniteDimensional k V] {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) {μ : CharLattice k I} (h : wt I ρ μ ≠ ⊥) :
    wt I ρ (μ - cor hred hT α μ • α) ≠ ⊥ := by
  rw [← (weylRootDatum I hred hT).s_smul hα]; exact wt_smul_ne_bot _ h

/-! ### Short families -/

namespace IsShortFamily

variable {ι : Type*} [DecidableEq ι] {m : ℤ} {e : ι → CharLattice k I} (h : IsShortFamily hred hT m e)

include h

/-- The elements of a short family are short roots. -/
theorem abs_cor_le_one {g : CharLattice k I} (hg : g ∈ rootSet I hT.isTorus) {l : ι} (h1 : g ≠ e l) (h2 : g ≠ -e l) : |cor hred hT g (e l)| ≤ 1 := by
  rcases h.cases g hg with ⟨i, rfl | rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨rfl, i, j, hij, rfl | rfl⟩
  · have hil : i ≠ l := fun h => h1 (by rw [h])
    rw [h.pair, ite_eq_right hil]
    rcases h.two_or with rfl | rfl <;> simp
  · have hil : i ≠ l := fun h => h2 (by rw [h])
    rw [cor_neg (h.mem i), h.pair, ite_eq_right hil]
    rcases h.two_or with rfl | rfl <;> simp
  · have h3 := h.cor_sub hij (e l)
    rw [h.pair, h.pair] at h3
    have h4 : m * cor hred hT (e i - e j) (e l) = m ∨ m * cor hred hT (e i - e j) (e l) = -m ∨ m * cor hred hT (e i - e j) (e l) = 0 := by
      rw [h3]; split_ifs with a b b
      · exact absurd (a.trans b.symm) hij
      · left; ring
      · right; left; ring
      · right; right; ring
    have hm : m ≠ 0 := h.pos.ne'
    rcases h4 with h4 | h4 | h4
    · rw [mul_right_eq_self₀.1 h4 |>.resolve_right hm]; simp
    · rw [mul_left_cancel₀ hm (h4.trans (by ring : -m = m * (-1)))]; simp
    · rw [(mul_eq_zero.1 h4).resolve_left hm]; simp
  all_goals
    have h3 := h.cor_add rfl hij (e l)
    rw [h.pair, h.pair] at h3
    have h5 : ¬ (i = l ∧ j = l) := fun h => hij (h.1.trans h.2.symm)
    try rw [cor_neg (h.add_mem i j hij), abs_neg]
    rw [abs_le]
    split_ifs at h3 <;> first | (exfalso; tauto) | omega

/-- The root system is irreducible. -/
theorem rootComp_eq (i j : rootSet I hT.isTorus) : rootComp (reductiveRootDatum I hred hT) i = rootComp (reductiveRootDatum I hred hT) j := by
  have hne : ∀ i j : rootSet I hT.isTorus, cor hred hT j.1 i.1 ≠ 0 → rootComp (reductiveRootDatum I hred hT) i = rootComp (reductiveRootDatum I hred hT) j :=
    fun i j h => rootComp_eq_of_pairing_ne_zero h
  have h1 : ∀ a c, rootComp (reductiveRootDatum I hred hT) ⟨e a, h.mem a⟩ = rootComp (reductiveRootDatum I hred hT) ⟨e c, h.mem c⟩ := fun a c => by
    by_cases hac : a = c
    · subst hac; rfl
    · refine (hne ⟨e a - e c, h.sub_mem a c hac⟩ ⟨e a, h.mem a⟩ ?_).symm.trans (hne ⟨e a - e c, h.sub_mem a c hac⟩ ⟨e c, h.mem c⟩ ?_)
      · change cor hred hT (e a) (e a - e c) ≠ 0
        rw [map_sub, h.pair, h.pair, ite_eq_left rfl, ite_eq_right hac]; have := h.pos; omega
      · change cor hred hT (e c) (e a - e c) ≠ 0
        rw [map_sub, h.pair, h.pair, ite_eq_left rfl, ite_eq_right (Ne.symm hac)]; have := h.pos; omega
  have h2 : ∀ g : rootSet I hT.isTorus, ∃ a, rootComp (reductiveRootDatum I hred hT) g = rootComp (reductiveRootDatum I hred hT) ⟨e a, h.mem a⟩ := fun g => by
    by_contra! h0
    have h3 : g.1 = 0 := h.ext g.1 fun a => by
      by_contra h4
      exact h0 a (hne g ⟨e a, h.mem a⟩ h4)
    have h5 := cor_self hred hT g.2
    rw [h3, map_zero] at h5
    omega
  obtain ⟨a, ha⟩ := h2 i
  obtain ⟨c, hc⟩ := h2 j
  rw [ha, hc, h1 a c]

/-- The values of the coroots at the weights of a module of highest weight `lam`, where `e l` is the highest short root. -/
theorem cor_le [FiniteDimensional k V] {b : (reductiveRootDatum I hred hT).Base} {lam : CharLattice k I} (hl : IsHighest b ρ lam) {l : ι}
    (hd : ∀ i ∈ b.support, 0 ≤ cor hred hT i.1 (e l)) {ν : CharLattice k I} (hν : wt I ρ ν ≠ ⊥) {β : CharLattice k I} (hβ : β ∈ rootSet I hT.isTorus) :
    cor hred hT β ν ≤ cor hred hT (e l) lam :=
  hl.coroot_le h.rootComp_eq (t := ⟨e l, h.mem l⟩) hd (fun i h1 h2 => h.abs_cor_le_one i.2 (fun h => h1 (Subtype.ext h)) h2) hν hβ

theorem isSaturatedSet [FiniteDimensional k V] (p : ℕ) [Fact p.Prime] [CharP k p] (hρ : IsRational ρ) {b : (reductiveRootDatum I hred hT).Base}
    {lam : CharLattice k I} (hl : IsHighest b ρ lam) {l : ι} (hd : ∀ i ∈ b.support, 0 ≤ cor hred hT i.1 (e l)) (hlt : cor hred hT (e l) lam < p) :
    (reductiveRootDatum I hred hT).IsSaturatedSet {μ | wt I ρ μ ≠ ⊥} :=
  hl.isSaturatedSet_of_lt p hρ h.rootComp_eq (t := ⟨e l, h.mem l⟩) hd (fun i h1 h2 => h.abs_cor_le_one i.2 (fun h => h1 (Subtype.ext h)) h2) hlt

end IsShortFamily

end Weights

/-! ### Subgroups which contain the maximal torus -/

section Levi

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {C : Ideal A} [C.IsHopfIdeal k] [(I.map (Ideal.Quotient.mk C)).IsHopfIdeal k]

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] [IsDomain (A ⧸ I)] in
/-- The weight spaces of the restriction of a module to a subgroup which contains the torus. -/
theorem wt_comp_subPt (hCI : C ≤ I) {V : Type*} [AddCommGroup V] [Module k V] (ρ : Representation k (WithConv (A →ₐ[k] k)) V)
    (ν : CharLattice k (I.map (Ideal.Quotient.mk C))) :
    wt (I.map (Ideal.Quotient.mk C)) (ρ.comp (subPt C)) ν = wt I ρ (subquotCharEquiv (k := k) C I hCI ν) := by
  ext v
  constructor
  · intro h t ht
    obtain ⟨t', rfl⟩ := exists_subPt_eq (C := C) (g := t) fun a ha => ht a (hCI ha)
    have hk : ∀ a ∈ I.map (Ideal.Quotient.mk C), t'.ofConv a = 0 := fun z hz => by
      refine Submodule.span_induction ?_ (map_zero _) (fun _ _ _ _ hu hv => by rw [map_add, hu, hv, add_zero])
        (fun _ _ _ hu => by rw [smul_eq_mul, map_mul, hu, mul_zero]) hz
      rintro _ ⟨a, ha, rfl⟩
      exact ht a ha
    exact (h t' hk).trans (by rw [← torusPtChar_subPt hCI t' hk])
  · intro h t ht
    exact (h (subPt C t) (subPt_kills ht)).trans (by rw [torusPtChar_subPt hCI t ht])

variable [IsDomain (A ⧸ C)] [IsDomain ((A ⧸ C) ⧸ I.map (Ideal.Quotient.mk C))]
  {hredC : IsReductive k (Spec[k] (A ⧸ C))} {hTC : IsMaxTorusIdeal k (A ⧸ C) (I.map (Ideal.Quotient.mk C))}

/-- The coroots of a subgroup which contains the torus. -/
theorem coroot_subquot (hCI : C ≤ I) {ν : CharLattice k (I.map (Ideal.Quotient.mk C))} (hν : ν ∈ rootSet _ hTC.isTorus)
    (x : CharLattice k (I.map (Ideal.Quotient.mk C))) : (weylRootDatum _ hredC hTC).coroot ν x =
      (weylRootDatum I hred hT).coroot (subquotCharEquiv (k := k) C I hCI ν) (subquotCharEquiv (k := k) C I hCI x) := by
  obtain ⟨-, -, h⟩ := (subquotWeylIncl_properties (k := k) C I hCI hred hredC hT hTC).2.2.2.1 ν hν
  rw [← h]
  change _ = (weylRootDatum _ hredC hTC).coroot ν ((subquotCharEquiv (k := k) C I hCI).symm (subquotCharEquiv (k := k) C I hCI x))
  rw [AddEquiv.symm_apply_apply]

end Levi

end GroupScheme
end AlgebraicGeometry
