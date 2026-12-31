/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.Isomorphism.Pinning
import ReductiveReps.HighestWeight.DominantCoroot

/-!
# The matrix coefficient of a highest weight vector

Let `G = Spec A` be connected reductive with maximal torus `T = Spec (A ⧸ I)`, let `b` be a base of its roots and `c` a cocharacter of `T` which is
positive on `b`, so that `B = P_c` is a Borel subgroup and `U⁻ = U_{-c}` the unipotent radical of the opposite one.

* `exists_highestPair`: a highest weight vector `v` and a linear form `φ` with `φ v = 1` which is zero on the other weight spaces and invariant under `U⁻`.
* `eq_one_of_smul_twoRho`: the stabiliser of `2ρ` in the Weyl group is trivial.
* `exists_cell_function`: there is `s ≠ 0` in `A` such that `s(g) ≠ 0` only for `g` in the big cell `U⁻(k) B(k)`.
* `eq_one_of_forall_simple`: an element of `G(k)` which acts trivially on every simple rational module is `1`.
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct ReflectionParabolic

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {b : (reductiveRootDatum I hred hT).Base}

theorem exists_highestPair {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V}
    (hρ : IsRational ρ) {lam : CharLattice k I} (h : IsHighest b ρ lam) : ∃ (v : V) (φ : Module.Dual k V), φ v = 1 ∧ v ∈ wt I ρ lam ∧
      (∀ i : rootSet I hT.isTorus, b.IsPos i → ∀ a, ρ (rootPt I hred hT i.2 a) v = v) ∧
      (∀ i : rootSet I hT.isTorus, b.IsPos i → ∀ a w, φ (ρ (rootPt I hred hT (neg_mem_rootSet I hred hT i.2) a) w) = φ w) ∧
      ∀ ν ≠ lam, ∀ w ∈ wt I ρ ν, φ w = 0 := by
  obtain ⟨v, hv, hv0, hfix⟩ := h.exists_fixed hρ
  obtain ⟨π, hπ, hπ1, hπ2⟩ := exists_wtProj hT hρ lam
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual k V, f v = 1 := by
    obtain ⟨f, hf⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff k v).1 hv0)
    exact ⟨(f v)⁻¹ • f, by rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hf]⟩
  have h0 : ∀ ν ≠ lam, ∀ w ∈ wt I ρ ν, (f ∘ₗ π) w = 0 := fun ν hν w hw => by rw [LinearMap.comp_apply, hπ2 ν hν w hw, map_zero]
  refine ⟨v, f ∘ₗ π, by rw [LinearMap.comp_apply, hπ1 v hv, hf], hv, hfix, fun i hi a w => ?_, h0⟩
  have hw : w ∈ ⨆ μ, wt I ρ μ := by rw [iSup_wt_eq_top hT.isTorus hρ]; trivial
  induction hw using Submodule.iSup_induction' with
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
  | mem ν w hw =>
    by_cases hw0 : w = 0
    · rw [hw0, map_zero]
    obtain ⟨N, X, hX⟩ := exists_rootOps hred hT hρ (neg_mem_rootSet I hred hT i.2)
    rw [(hX.mono (Nat.le_succ N)).rep_apply, Finset.sum_range_succ', hX.zero, pow_zero, one_smul, one_apply_eq_self, map_add, map_sum,
      Finset.sum_eq_zero, zero_add]
    intro n _
    rw [map_smul, h0 _ (fun he => ?_) _ (hX.mem_wt hw (n + 1)), smul_zero]
    obtain ⟨y, hy⟩ := exists_posOn b
    have h1 := (hy.nonneg (h.sub_mem ν fun hb => hw0 (by rwa [hb, Submodule.mem_bot] at hw))).1
    have h2 := hy.pos_of_isPos hi
    rw [← he, add_sub_cancel_left, map_nsmul, map_neg, nsmul_eq_mul] at h1
    push_cast at h1
    nlinarith

variable (b) in
/-- The stabiliser of `2ρ` in the Weyl group is trivial. -/
theorem eq_one_of_smul_twoRho {w : WeylGroup k I} (h : w • twoRho b = twoRho b) : w = 1 := by
  have := finite_weylGroup I hT.isTorus
  have := free_charLattice I hT.isTorus
  have := moduleFinite_charLattice I hT.isTorus
  obtain ⟨y, hy⟩ := exists_posOn b
  have hdom : Dominant b (twoRho b) := fun j hj => by rw [coroot_twoRho hj]; norm_num
  have key : ∀ i : rootSet I hT.isTorus, b.IsPos i → 0 < y (w • i.1) := fun i hi => by
    have h1 : 0 < (weylRootDatum I hred hT).coroot (w • i.1) (twoRho b) := by
      rw [LatticeReflectionDatum.coroot_smul_eq _ w i.2, show w⁻¹ • twoRho b = twoRho b by rw [inv_smul_eq_iff, h]]
      exact coroot_twoRho_pos hi
    exact hy.pos_of_isPos (isPos_of_coroot_pos hdom (i := ⟨_, smul_mem_rootSet I hT.isTorus w i.2⟩) h1)
  refine (weylRootDatum I hred hT).free y hy.isRegularCochar w fun β hβ => ⟨fun h1 => ?_, fun h1 => key ⟨β, hβ⟩ ((hy.isPos_iff ⟨β, hβ⟩).2 h1)⟩
  refine (hy.isPos_iff ⟨β, hβ⟩).1 ((isPos_or_neg ⟨β, hβ⟩).resolve_right fun h2 => ?_)
  have h3 := key _ h2
  dsimp only at h3
  rw [smul_neg, map_neg] at h3
  omega

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] [IsDomain (A ⧸ I)] in
theorem torusPtChar_ne_zero {t : WithConv (A →ₐ[k] k)} (ht : ∀ a ∈ I, t.ofConv a = 0) (χ : Multiplicative (CharLattice k I)) :
    torusPtChar I t ht χ ≠ 0 := fun h0 => by
  have : torusPtChar I t ht χ * torusPtChar I t ht χ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  rw [h0, zero_mul] at this; exact zero_ne_one this

variable (hred hT) in
include hred hT in
theorem killsIdeal_of_mk_eq_one (n : normaliserPoints k I) (h : (QuotientGroup.mk n : WeylGroup k I) = 1) : KillsIdeal k A I n.1 := by
  have h1 : n.1 ∈ centraliserPoints k I := by
    rwa [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at h
  rw [centraliserPoints_eq_killSubgroup_of_isReductive I hred hT] at h1
  exact (mem_killSubgroup_iff I _).1 h1

omit [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] in
variable (hT) in
include hT in
theorem torus_le_parSubgroup {c : Cocharacter k (Spec[k] A)} (hc : CocharFactorsThrough I c) {t : WithConv (A →ₐ[k] k)}
    (ht : KillsIdeal k A I t) : t ∈ parSubgroup k k c :=
  (killsIdeal_parabolic_iff k _).1 fun _ hx => ht _ ((dynamicLeviIdeal_le_iff_cocharFactorsThrough c hT).2 hc
    (dynamicParabolicIdeal_le_dynamicLeviIdeal (R := k) (A := A) (c := c) hx))

section Cell

variable {c : Cocharacter k (Spec[k] A)} (hc : CocharFactorsThrough I c) (hy : PosOn b (cocharLatticeOf I c hc))

include hy in
/-- `P_c(k) = T(k) U_c(k)`. -/
theorem exists_torus_unipotent {p : WithConv (A →ₐ[k] k)} (hp : KillsIdeal k A (dynamicParabolicIdeal k A c) p) :
    ∃ t : WithConv (A →ₐ[k] k), (∀ a ∈ I, t.ofConv a = 0) ∧ KillsIdeal k A (dynamicUnipotentIdeal k A c) (t⁻¹ * p) := by
  obtain ⟨l, -, h2, h3⟩ := BMR.exists_limit c hp
  rw [dynamicLeviIdeal_eq_of_isRegularCochar I hred hT c hc hy.isRegularCochar] at h2
  exact ⟨l, h2, h3⟩

include hy in
/-- An element of `U_c(k)` is a product of positive root elements. -/
theorem unipotent_induction {p : WithConv (A →ₐ[k] k) → Prop} (h1 : p 1) (hmul : ∀ g h, p g → p h → p (g * h))
    (hroot : ∀ i : rootSet I hT.isTorus, b.IsPos i → ∀ a, p (rootPt I hred hT i.2 a)) {x : WithConv (A →ₐ[k] k)}
    (hx : KillsIdeal k A (dynamicUnipotentIdeal k A c) x) : p x := by
  obtain ⟨N, αs, hαs, hinj, hall⟩ := exists_posRootFamily I hT c hc
  obtain ⟨a, ha, -⟩ := existsUnique_prodPt_eq I hred hT c hc αs hαs hinj hall x hx
  rw [← ha]
  refine List.prod_induction p (fun a b ha hb => hmul a b ha hb) h1 fun z hz => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
  exact hroot ⟨_, (hαs i).1⟩ ((hy.isPos_iff ⟨_, (hαs i).1⟩).2 (hαs i).2) _

include hy in
/-- An element of `U_{-c}(k)` is a product of negative root elements. -/
theorem unipotent_neg_induction {p : WithConv (A →ₐ[k] k) → Prop} (h1 : p 1) (hmul : ∀ g h, p g → p h → p (g * h))
    (hroot : ∀ i : rootSet I hT.isTorus, b.IsPos i → ∀ a, p (rootPt I hred hT (neg_mem_rootSet I hred hT i.2) a)) {x : WithConv (A →ₐ[k] k)}
    (hx : KillsIdeal k A (dynamicUnipotentIdeal k A c.neg) x) : p x := by
  have hc' := CocharFactorsThrough.neg I hc
  obtain ⟨N, αs, hαs, hinj, hall⟩ := exists_posRootFamily I hT c.neg hc'
  obtain ⟨a, ha, -⟩ := existsUnique_prodPt_eq I hred hT c.neg hc' αs hαs hinj hall x hx
  rw [← ha]
  refine List.prod_induction p (fun a b ha hb => hmul a b ha hb) h1 fun z hz => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
  have h2 := (hαs i).2
  rw [cocharLatticeOf_neg I c hc, ← map_neg (cocharLatticeOf I c hc)] at h2
  have h3 := hroot ⟨_, neg_mem_rootSet I hred hT (hαs i).1⟩ ((hy.isPos_iff ⟨_, neg_mem_rootSet I hred hT (hαs i).1⟩).2 h2) (a i)
  rwa [rootPt_congr_root I hred hT (neg_neg _) _ (hαs i).1] at h3

include hy in
/-- The Borel subgroup `P_c` acts on a highest weight vector by scalars. -/
theorem borel_apply {V : Type*} [AddCommGroup V] [Module k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V} {lam : CharLattice k I} {v : V}
    (hv : v ∈ wt I ρ lam) (hfix : ∀ i : rootSet I hT.isTorus, b.IsPos i → ∀ a, ρ (rootPt I hred hT i.2 a) v = v)
    {p : WithConv (A →ₐ[k] k)} (hp : KillsIdeal k A (dynamicParabolicIdeal k A c) p) : ∃ s : k, s ≠ 0 ∧ ρ p v = s • v := by
  obtain ⟨t, ht, hu⟩ := exists_torus_unipotent hc hy hp
  refine ⟨_, torusPtChar_ne_zero ht (Multiplicative.ofAdd lam), ?_⟩
  have h1 : ρ (t⁻¹ * p) v = v := unipotent_induction hc hy (p := fun g => ρ g v = v) (by simp)
    (fun g h hg hh => by rw [map_mul, mul_apply_eq_comp, hh, hg]) hfix hu
  rw [← hv t ht]
  conv_rhs => rw [← h1]
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]

include hy in
/-- An element of `G(k)` which maps the line of a vector of weight `2ρ`, fixed by the positive root subgroups, to itself lies in `P_c`. -/
theorem mem_parSubgroup_of_apply_eq {V : Type*} [AddCommGroup V] [Module k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V} {v : V}
    (hv : v ∈ wt I ρ (twoRho b)) (hv0 : v ≠ 0) (hfix : ∀ i : rootSet I hT.isTorus, b.IsPos i → ∀ a, ρ (rootPt I hred hT i.2 a) v = v)
    {g : WithConv (A →ₐ[k] k)} (hg : ρ g v = v) : g ∈ parSubgroup k k c := by
  obtain ⟨p, hp, n, hn, q, hq, rfl⟩ := exists_bruhat I hred hT hc hy.isRegularCochar g
  obtain ⟨r, hr, h1⟩ := borel_apply hc hy hv hfix ((killsIdeal_parabolic_iff k _).2 (inv_mem hp))
  obtain ⟨s, hs, h2⟩ := borel_apply hc hy hv hfix ((killsIdeal_parabolic_iff k _).2 hq)
  have h3 : ρ n v = (s⁻¹ * r) • v := by
    have h4 := congrArg (ρ p⁻¹) hg
    rw [← mul_apply_eq_comp, ← map_mul, show p⁻¹ * (p * n * q) = n * q by group, map_mul, mul_apply_eq_comp, h2, map_smul, h1] at h4
    rw [mul_smul, ← h4, smul_smul, inv_mul_cancel₀ hs, one_smul]
  have h5 : (QuotientGroup.mk ⟨n, hn⟩ : WeylGroup k I) • twoRho b = twoRho b := by
    by_contra hne
    have h6 := rep_mem_wt_smul ⟨n, hn⟩ hv
    have h7 : ρ n v ∈ wt I ρ (twoRho b) := by rw [h3]; exact Submodule.smul_mem _ _ hv
    have h8 := (iSupIndep_wt (ρ := ρ) hT.isTorus).pairwiseDisjoint hne
    have h9 := (Submodule.disjoint_def.1 h8) _ h6 h7
    rw [h3, smul_eq_zero] at h9
    exact h9.elim (mul_ne_zero (inv_ne_zero hs) hr) hv0
  have h6 : KillsIdeal k A I n := killsIdeal_of_mk_eq_one hred hT ⟨n, hn⟩ (eq_one_of_smul_twoRho b h5)
  exact mul_mem (mul_mem hp (torus_le_parSubgroup hT hc h6)) hq

include hc hy in
/-- There is a regular function `s ≠ 0` which vanishes outside the big cell `U_{-c}(k) P_c(k)`. -/
theorem exists_cell_function : ∃ s : A, s ≠ 0 ∧ ∀ g : WithConv (A →ₐ[k] k), g.ofConv s ≠ 0 →
    ∃ u p, KillsIdeal k A (dynamicUnipotentIdeal k A c.neg) u ∧ KillsIdeal k A (dynamicParabolicIdeal k A c) p ∧ g = u * p := by
  have := finite_weylGroup I hT.isTorus
  have := free_charLattice I hT.isTorus
  have hc' := CocharFactorsThrough.neg I hc
  obtain ⟨m, ρ, h1, -, h3⟩ := hasSimple_iff_dominant.2 (show Dominant b (twoRho b) from fun j hj => by rw [coroot_twoRho hj]; norm_num)
  obtain ⟨v, φ, hφ, hv, hfix, hinv, h0⟩ := exists_highestPair h1 h3
  obtain ⟨s, hs⟩ := h1 φ v
  refine ⟨s, fun h => ?_, fun g hg => ?_⟩
  · have h4 := hs 1
    rw [map_one, one_apply_eq_self, hφ, h, map_zero] at h4
    exact one_ne_zero h4
  have hreg := hy.isRegularCochar
  have hreg' : (weylRootDatum I hred hT).Regular (-cocharLatticeOf I c hc) := fun α hα h => hreg α hα (by rwa [AddMonoidHom.neg_apply, neg_eq_zero] at h)
  obtain ⟨w, -, hw⟩ := LatticeReflectionDatum.exists_mem_closure_pos_iff (D := weylRootDatum I hred hT) hreg hreg'
  obtain ⟨n₀, rfl⟩ := QuotientGroup.mk_surjective w
  have hconj : ∀ p, KillsIdeal k A (dynamicParabolicIdeal k A c) p → n₀.1 * p * n₀.1⁻¹ ∈ parSubgroup k k c.neg := fun p hp => by
    obtain ⟨t, ht, hu⟩ := exists_torus_unipotent hc hy hp
    rw [show n₀.1 * p * n₀.1⁻¹ = (n₀.1 * t * n₀.1⁻¹) * (n₀.1 * (t⁻¹ * p) * n₀.1⁻¹) by group]
    refine mul_mem (torus_le_parSubgroup hT hc' ((mem_normaliserPoints_iff I n₀.1).1 n₀.2 t ht).1) ?_
    refine unipotent_induction hc hy (p := fun x => n₀.1 * x * n₀.1⁻¹ ∈ parSubgroup k k c.neg) (by simp [one_mem]) (fun x x' hx hx' => ?_)
      (fun i hi a => ?_) hu
    · rw [show n₀.1 * (x * x') * n₀.1⁻¹ = (n₀.1 * x * n₀.1⁻¹) * (n₀.1 * x' * n₀.1⁻¹) by group]; exact mul_mem hx hx'
    · obtain ⟨d, -, hd⟩ := exists_conj_rootPt_smul I hred hT i.2 n₀
      rw [hd]
      refine rootPt_mem_parSubgroup_of_pos I hred hT _ hc' ?_ _
      rw [cocharLatticeOf_neg I c hc]
      exact (hw i.1 i.2).2 (hy.pos_of_isPos hi)
  obtain ⟨p, hp, n, hn, q, hq, he⟩ := exists_bruhat I hred hT hc hreg (n₀.1⁻¹ * g)
  have hp' := hconj p ((killsIdeal_parabolic_iff k _).2 hp)
  obtain ⟨l, -, hl, hu⟩ := BMR.exists_limit c.neg ((killsIdeal_parabolic_iff k _).2 (inv_mem hp'))
  have hreg2 : IsRegularCochar I hT.isTorus (cocharLatticeOf I c.neg hc') := fun α hα h => hreg α hα (by rwa [cocharLatticeOf_neg I c hc, neg_eq_zero] at h)
  rw [dynamicLeviIdeal_eq_of_isRegularCochar I hred hT c.neg hc' hreg2] at hl
  have hu' : KillsIdeal k A (dynamicUnipotentIdeal k A c.neg) (l⁻¹ * (n₀.1 * p * n₀.1⁻¹)⁻¹)⁻¹ :=
    (killsIdeal_unipotent_iff k _).2 (inv_mem ((killsIdeal_unipotent_iff k _).1 hu))
  have hl' : KillsIdeal k A I l⁻¹ := (mem_killSubgroup_iff I _).1 (inv_mem ((mem_killSubgroup_iff I _).2 hl))
  let N : normaliserPoints k I := ⟨n₀.1 * n, mul_mem n₀.2 hn⟩
  have hg' : g = (l⁻¹ * (n₀.1 * p * n₀.1⁻¹)⁻¹)⁻¹ * (l⁻¹ * N.1 * q) := by
    rw [show g = n₀.1 * (n₀.1⁻¹ * g) by group, he]; change _ = _ * (l⁻¹ * (n₀.1 * n) * q); group
  obtain ⟨r, hr, hr'⟩ := borel_apply hc hy hv hfix ((killsIdeal_parabolic_iff k _).2 hq)
  have hN : (QuotientGroup.mk N : WeylGroup k I) • twoRho b = twoRho b := by
    by_contra hne
    refine hg ?_
    have h5 : ∀ w, φ (ρ (l⁻¹ * (n₀.1 * p * n₀.1⁻¹)⁻¹)⁻¹ w) = φ w :=
      unipotent_neg_induction hc hy (p := fun x => ∀ w, φ (ρ x w) = φ w) (by simp)
        (fun x x' hx hx' w => by rw [map_mul, mul_apply_eq_comp, hx, hx']) hinv hu'
    rw [← hs, hg', map_mul, mul_apply_eq_comp, h5, map_mul, mul_apply_eq_comp, hr', map_mul, mul_apply_eq_comp, map_smul, map_smul, map_smul]
    have h6 := rep_mem_wt_smul N hv
    rw [h6 l⁻¹ hl', map_smul, h0 _ hne _ h6, smul_zero, smul_zero]
  have hNT := killsIdeal_of_mk_eq_one hred hT N (eq_one_of_smul_twoRho b hN)
  exact ⟨_, _, hu', (killsIdeal_parabolic_iff k _).2 (mul_mem (mul_mem (torus_le_parSubgroup hT hc hl') (torus_le_parSubgroup hT hc hNT)) hq), hg'⟩

end Cell

variable (hred hT) in
include hred hT in
/-- **An element of `G(k)` which acts trivially on every simple rational module is the identity.** -/
theorem eq_one_of_forall_simple {g : WithConv (A →ₐ[k] k)}
    (h : ∀ (m : ℕ) (ρ : Representation k (WithConv (A →ₐ[k] k)) (Fin m → k)), IsRational ρ → NoSub ρ → ρ g = 1) : g = 1 := by
  classical
  have := finite_rootSet_subtype I hT
  have := isReduced_reductiveRootDatum I hred hT
  have := free_charLattice I hT.isTorus
  have := moduleFinite_charLattice I hT.isTorus
  have hpar : ∀ (b : (reductiveRootDatum I hred hT).Base) {c : Cocharacter k (Spec[k] A)} (hc : CocharFactorsThrough I c),
      PosOn b (cocharLatticeOf I c hc) → g ∈ parSubgroup k k c := fun b c hc hy => by
    obtain ⟨m, ρ, h1, h2, h3⟩ := hasSimple_iff_dominant.2 (show Dominant b (twoRho b) from fun j hj => by rw [coroot_twoRho hj]; norm_num)
    obtain ⟨v, φ, hφ, hv, hfix, -⟩ := exists_highestPair h1 h3
    exact mem_parSubgroup_of_apply_eq hc hy hv (fun h0 => by rw [h0, map_zero] at hφ; exact zero_ne_one hφ) hfix (by rw [h m ρ h1 h2, one_apply_eq_self])
  obtain ⟨b, -⟩ := RootDatum.exists_base_dominant (reductiveRootDatum I hred hT) 0
  obtain ⟨y, hy⟩ := exists_posOn b
  obtain ⟨c, hc, rfl⟩ := exists_cocharLatticeOf_eq I hT.isTorus y
  obtain ⟨b', hb'⟩ := RootDatum.exists_base_pos_of_regular (reductiveRootDatum I hred hT) (cocharLatticeOf I c.neg (CocharFactorsThrough.neg I hc)) fun i h0 => by
    rw [cocharLatticeOf_neg I c hc, neg_eq_zero] at h0
    exact hy.isRegularCochar _ i.2 h0
  have hL := (killsIdeal_levi_iff k _).2 (mem_leviSubgroup_of_mem_parSubgroup_of_neg c (hpar b hc hy) (hpar b' (CocharFactorsThrough.neg I hc) hb'))
  rw [dynamicLeviIdeal_eq_of_isRegularCochar I hred hT c hc hy.isRegularCochar] at hL
  have key : ∀ lam, Dominant b lam → torusPtChar I g hL (Multiplicative.ofAdd lam) = 1 := fun lam hlam => by
    obtain ⟨m, ρ, h1, h2, h3⟩ := hasSimple_iff_dominant.2 hlam
    obtain ⟨v, φ, hφ, hv, -⟩ := exists_highestPair h1 h3
    have h4 := congrArg φ (hv g hL)
    rwa [h m ρ h1 h2, one_apply_eq_self, map_smul, hφ, smul_eq_mul, mul_one, eq_comm] at h4
  have h1 : ∀ a ∈ I, (1 : WithConv (A →ₐ[k] k)).ofConv a = 0 := (mem_killSubgroup_iff I 1).1 (one_mem _)
  refine eq_of_torusPtChar_eq hT.isTorus hL h1 fun χ => ?_
  have h2 : torusPtChar I 1 h1 (Multiplicative.ofAdd χ) = 1 := by
    have h2 := torusPtChar_mul I h1 h1 (by rw [one_mul]; exact h1) (Multiplicative.ofAdd χ)
    simp only [one_mul] at h2
    exact (mul_eq_left₀ (torusPtChar_ne_zero h1 _)).1 h2.symm
  rw [h2]
  let N : ℕ := ∑ i ∈ b.support, ((weylRootDatum I hred hT).coroot i.1 χ).natAbs
  have h3 : Dominant b (χ + N • twoRho b) := fun i hi => by
    have h4 : ((weylRootDatum I hred hT).coroot i.1 χ).natAbs ≤ N :=
      Finset.single_le_sum (f := fun i : rootSet I hT.isTorus => ((weylRootDatum I hred hT).coroot i.1 χ).natAbs) (fun _ _ => Nat.zero_le _) hi
    rw [map_add, map_nsmul, coroot_twoRho hi, nsmul_eq_mul]
    omega
  have h5 := key _ h3
  rwa [ofAdd_add, map_mul, ofAdd_nsmul, map_pow, key (twoRho b) (fun j hj => by rw [coroot_twoRho hj]; norm_num), one_pow, mul_one] at h5

end GroupScheme
end AlgebraicGeometry
