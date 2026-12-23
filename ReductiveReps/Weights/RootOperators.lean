/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.Weights.Rational
import AlgGroups.Structure.RootSubgroups.WeylElements

/-!
# Root subgroups acting on weight spaces

Let `G = Spec A` be connected reductive with maximal torus `T = Spec (A ⧸ I)` and let `ρ` be a rational representation of `G(k)`.

* `exists_rootOps`: for a root `α` there are operators `X n` with `ρ (x_α(a)) = ∑ a ^ n • X n`, and `X n` maps the weight space of `μ` to that
  of `μ + n • α`.
* `IsRootOps.mul`: `X m * X n = (m + n).choose m • X (m + n)`.
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct

namespace AlgebraicGeometry
namespace GroupScheme

section Poly

variable {k V : Type*} [Field k] [Infinite k] [AddCommGroup V] [Module k V]

/-- A polynomial with coefficients in a vector space which vanishes outside a finite set is zero. -/
theorem coeff_eq_zero_of_forall_notMem {S : Set k} (hS : S.Finite) {N : ℕ} {v : ℕ → V}
    (h : ∀ a ∉ S, ∑ n ∈ Finset.range N, a ^ n • v n = 0) {n : ℕ} (hn : n < N) : v n = 0 := by
  rw [← Module.forall_dual_apply_eq_zero_iff k]
  intro f
  let p : Polynomial k := ∑ n ∈ Finset.range N, Polynomial.monomial n (f (v n))
  have hp : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p (hS.infinite_compl.mono fun a ha => by
    have h1 := congrArg f (h a ha)
    rw [map_sum, map_zero] at h1
    change p.eval a = 0
    rw [Polynomial.eval_finsetSum, ← h1]
    exact Finset.sum_congr rfl fun n _ => by rw [Polynomial.eval_monomial, map_smul, smul_eq_mul, mul_comm])
  have h2 := congrArg (fun q : Polynomial k => q.coeff n) hp
  simpa [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply, hn] using h2

theorem coeff_eq_zero_of_forall_sum_pow {N : ℕ} {v : ℕ → V} (h : ∀ a : k, ∑ n ∈ Finset.range N, a ^ n • v n = 0) {n : ℕ} (hn : n < N) :
    v n = 0 := coeff_eq_zero_of_forall_notMem Set.finite_empty (fun a _ => h a) hn

omit [Infinite k] in
/-- The binomial theorem for polynomials with coefficients in `V`. -/
theorem sum_add_pow_smul {N : ℕ} {w : ℕ → V} (hw : ∀ n, N ≤ n → w n = 0) (a b : k) :
    ∑ l ∈ Finset.range N, (a + b) ^ l • w l =
      ∑ j ∈ Finset.range N, b ^ j • ∑ i ∈ Finset.range N, a ^ i • ((i + j).choose i : k) • w (i + j) := by
  have h1 : ∀ l, (a + b) ^ l • w l = ∑ x ∈ Finset.antidiagonal l, (a ^ x.1 * b ^ x.2 * ((x.1 + x.2).choose x.1 : k)) • w (x.1 + x.2) := fun l => by
    rw [(Commute.all a b).add_pow', Finset.sum_smul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    rw [hx, nsmul_eq_mul, mul_comm]
  simp only [h1, Finset.smul_sum]
  rw [Finset.sum_sigma', ← Finset.sum_product']
  refine Finset.sum_bij_ne_zero (fun x _ _ => (x.2.2, x.2.1)) (fun x hx _ => ?_) (fun x hx _ y hy _ hxy => ?_) (fun y hy hne => ?_) (fun x hx _ => ?_)
  · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal, Finset.mem_product] at hx ⊢; omega
  · obtain ⟨l, i, j⟩ := x; obtain ⟨l', i', j'⟩ := y
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal, Prod.mk.injEq] at hx hy hxy
    obtain ⟨rfl, rfl⟩ := hxy
    obtain ⟨-, rfl⟩ := hx; obtain ⟨-, rfl⟩ := hy; rfl
  · refine ⟨⟨y.2 + y.1, y.2, y.1⟩, ?_, ?_, rfl⟩
    · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal, and_true]
      by_contra hl
      exact hne (by rw [hw _ (by omega)]; simp)
    · intro h0; exact hne (by rw [← h0, smul_smul, smul_smul]; congr 1; ring)
  · rw [smul_smul, smul_smul]; congr 1; ring

end Poly

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)
  {V : Type*} [AddCommGroup V] [Module k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V}

/-- `X` is the family of coefficients of `a ↦ ρ (x_α(a))`. -/
structure IsRootOps (ρ : Representation k (WithConv (A →ₐ[k] k)) V) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
    (N : ℕ) (X : ℕ → Module.End k V) : Prop where
  eq_zero : ∀ n, N ≤ n → X n = 0
  rep : ∀ a : k, ρ (rootPt I hred hT hα a) = ∑ n ∈ Finset.range N, a ^ n • X n

omit [IsDomain (A ⧸ I)] in
theorem exists_rootOps [FiniteDimensional k V] (hρ : IsRational ρ) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) :
    ∃ N X, IsRootOps hred hT ρ hα N X := by
  classical
  let b := Module.finBasis k V
  choose F hF using fun i j => hρ (b.coord i) (b j)
  let p : Fin (Module.finrank k V) → Fin (Module.finrank k V) → Polynomial k := fun i j =>
    (GaHopf.equivPoly k).symm ((rootSubgroupBialgEquiv I hred hT hα).symm (Ideal.Quotient.mk _ (F i j)))
  have hp : ∀ i j a, b.coord i (ρ (rootPt I hred hT hα a) (b j)) = (p i j).eval a := fun i j a => by
    rw [hF, ← Polynomial.coe_aeval_eq_eval]; rfl
  let N := (Finset.univ.sup fun i => Finset.univ.sup fun j => (p i j).natDegree) + 1
  have hN : ∀ i j, (p i j).natDegree < N := fun i j => Nat.lt_succ_of_le
    ((Finset.le_sup (f := fun j => (p i j).natDegree) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun i => Finset.univ.sup fun j => (p i j).natDegree) (Finset.mem_univ i)))
  refine ⟨N, fun n => Matrix.toLin b b (Matrix.of fun i j => (p i j).coeff n), fun n hn => ?_, fun a => ?_⟩
  · have : (Matrix.of fun i j => (p i j).coeff n) = 0 := by
      ext i j
      exact Polynomial.coeff_eq_zero_of_natDegree_lt ((hN i j).trans_le hn)
    rw [this, map_zero]
  · refine b.ext fun j => b.ext_elem fun i => ?_
    refine (hp i j a).trans ?_
    rw [Polynomial.eval_eq_sum_range' (hN i j), LinearMap.sum_apply, map_sum, sum_apply]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [LinearMap.smul_apply, map_smul, smul_apply, Matrix.toLin_self, map_sum, sum_apply]
    simp [Finsupp.single_apply, mul_comm]

namespace IsRootOps

variable {hred hT} {α : CharLattice k I} {hα : α ∈ rootSet I hT.isTorus} {N : ℕ} {X : ℕ → Module.End k V}

omit [IsDomain (A ⧸ I)] in
theorem rep_apply (h : IsRootOps hred hT ρ hα N X) (a : k) (v : V) : ρ (rootPt I hred hT hα a) v = ∑ n ∈ Finset.range N, a ^ n • X n v := by
  rw [h.rep, LinearMap.sum_apply]; rfl

omit [IsDomain (A ⧸ I)] in
theorem mono (h : IsRootOps hred hT ρ hα N X) {N' : ℕ} (hN : N ≤ N') : IsRootOps hred hT ρ hα N' X :=
  ⟨fun n hn => h.eq_zero n (hN.trans hn), fun a => by
    rw [h.rep]
    exact Finset.sum_subset (Finset.range_mono hN) fun n _ hn => by rw [h.eq_zero n (by simpa using hn), smul_zero]⟩

omit [IsDomain (A ⧸ I)] in
/-- Coefficients can be compared. -/
theorem eq_of_forall (h : IsRootOps hred hT ρ hα N X) {v : V} {w : ℕ → V} {M : ℕ}
    (hw : ∀ a : k, ρ (rootPt I hred hT hα a) v = ∑ n ∈ Finset.range M, a ^ n • w n) (n : ℕ) : X n v = if n < M then w n else 0 := by
  have := IsAlgClosed.instInfinite (K := k)
  have h1 : ∀ a : k, ∑ n ∈ Finset.range (max N M + n + 1), a ^ n • (X n v - if n < M then w n else 0) = 0 := fun a => by
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [← (h.mono (show N ≤ max N M + n + 1 by omega)).rep_apply, hw, sub_eq_zero]
    refine (Finset.sum_congr rfl fun i hi => ?_).trans (Finset.sum_subset (Finset.range_mono (show M ≤ max N M + n + 1 by omega)) fun i _ hi => ?_)
    · rw [ite_eq_left (Finset.mem_range.1 hi)]
    · rw [ite_eq_right (by simpa using hi), smul_zero]
  exact sub_eq_zero.1 (coeff_eq_zero_of_forall_sum_pow h1 (by omega))

omit [IsDomain (A ⧸ I)] in
theorem zero (h : IsRootOps hred hT ρ hα N X) : X 0 = 1 := by
  ext v
  have h1 := h.mono (Nat.le_succ N) |>.rep_apply 0 v
  rw [rootPt_zero, map_one, Finset.sum_range_succ', Finset.sum_eq_zero (fun n _ => by simp)] at h1
  simpa using h1.symm

omit [IsDomain (A ⧸ I)] in
/-- `X n` maps the weight space of `μ` to that of `μ + n • α`. -/
theorem mem_wt (h : IsRootOps hred hT ρ hα N X) {μ : CharLattice k I} {v : V} (hv : v ∈ wt I ρ μ) (n : ℕ) : X n v ∈ wt I ρ (μ + n • α) := by
  intro t ht
  let c := torusPtChar I t ht (Multiplicative.ofAdd α)
  let m := torusPtChar I t ht (Multiplicative.ofAdd μ)
  have ht' : t ∈ killSubgroup (k := k) I := (mem_killSubgroup_iff I t).2 ht
  have hm : m ≠ 0 := torusVal_ne_zero μ (⟨t, ht'⟩ : torusPts (k := k) I)
  have hc : c ≠ 0 := torusVal_ne_zero α (⟨t, ht'⟩ : torusPts (k := k) I)
  -- compare `t x_α(a) v` with `x_α(α(t) a) t v`
  have h1 : ∀ a : k, ρ t (ρ (rootPt I hred hT hα a) v) = m • ρ (rootPt I hred hT hα (c * a)) v := fun a => by
    rw [← map_smul, ← hv t ht, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, ← torusPt_mul_rootPt_mul_inv I hred hT hα t ht a]
    congr 2; group
  have h2 : ∀ a : k, ρ (rootPt I hred hT hα a) v = ∑ n ∈ Finset.range N, a ^ n • ((m * c ^ n)⁻¹ • ρ t (X n v)) := fun a => by
    have h3 := h1 (c⁻¹ * a)
    rw [mul_inv_cancel_left₀ hc] at h3
    rw [← inv_smul_eq_iff₀ hm] at h3
    rw [← h3, h.rep_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_smul, smul_smul, smul_smul]
    congr 1
    rw [mul_pow, mul_inv, inv_pow]; ring
  have h4 := h.eq_of_forall h2 n
  have h5 : torusPtChar I t ht (Multiplicative.ofAdd (μ + n • α)) = m * c ^ n := by
    rw [ofAdd_add, map_mul, ofAdd_nsmul, map_pow]
  rw [h5]
  by_cases hn : n < N
  · rw [ite_eq_left hn] at h4
    rw [h4, smul_smul, mul_inv_cancel₀ (mul_ne_zero hm (pow_ne_zero _ hc)), one_smul]
    rw [← h4]
  · rw [h.eq_zero n (by omega)]; simp

omit [IsDomain (A ⧸ I)] in
/-- `X m X n = C(m + n, m) X (m + n)`. -/
theorem mul (h : IsRootOps hred hT ρ hα N X) (m n : ℕ) (v : V) : X m (X n v) = ((m + n).choose m : k) • X (m + n) v := by
  have := IsAlgClosed.instInfinite (K := k)
  by_cases hn : N ≤ n
  · rw [h.eq_zero n hn, h.eq_zero (m + n) (by omega)]; simp
  have h1 : ∀ a : k, ρ (rootPt I hred hT hα a) (X n v) = ∑ i ∈ Finset.range N, a ^ i • ((i + n).choose i : k) • X (i + n) v := fun a => by
    refine sub_eq_zero.1 (coeff_eq_zero_of_forall_sum_pow (k := k) (N := N) (v := fun j => ρ (rootPt I hred hT hα a) (X j v) -
      ∑ i ∈ Finset.range N, a ^ i • ((i + j).choose i : k) • X (i + j) v) (fun b => ?_) (by omega : n < N))
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [← sum_add_pow_smul (w := fun l => X l v) (fun l hl => by rw [h.eq_zero l hl]; rfl), ← h.rep_apply, rootPt_add, map_mul, mul_apply_eq_comp,
      h.rep_apply b, map_sum, sub_eq_zero]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul]
  rw [h.eq_of_forall h1 m]
  split_ifs with hm
  · rfl
  · rw [h.eq_zero (m + n) (by omega)]; simp

omit [IsDomain (A ⧸ I)] in
/-- A subspace which is stable under `x_α(a)` for all `a` is stable under the operators `X n`. -/
theorem mem_of_stable (h : IsRootOps hred hT ρ hα N X) {U : Submodule k V} (hU : ∀ a, ∀ u ∈ U, ρ (rootPt I hred hT hα a) u ∈ U) {u : V}
    (hu : u ∈ U) (n : ℕ) : X n u ∈ U := by
  have := IsAlgClosed.instInfinite (K := k)
  by_cases hn : N ≤ n
  · rw [h.eq_zero n hn]; exact zero_mem _
  rw [← Submodule.Quotient.mk_eq_zero]
  refine coeff_eq_zero_of_forall_sum_pow (k := k) (N := N) (v := fun n => (Submodule.Quotient.mk (X n u) : V ⧸ U)) (fun a => ?_) (by omega : n < N)
  have h1 := (Submodule.Quotient.mk_eq_zero U).2 (hU a u hu)
  rw [h.rep_apply, ← Submodule.mkQ_apply, map_sum] at h1
  rw [← h1]
  exact Finset.sum_congr rfl fun n _ => by rw [map_smul]; rfl

end IsRootOps

/-! ### Stable sums of weight spaces -/

include hred hT in
/-- A subspace which is stable under `T(k)` and the root subgroups is stable under `G(k)`. -/
theorem stable_of_torus_of_root {U : Submodule k V} (h1 : ∀ t ∈ killSubgroup (k := k) I, ∀ u ∈ U, ρ t u ∈ U)
    (h2 : ∀ (α : CharLattice k I) (hα : α ∈ rootSet I hT.isTorus) (a : k), ∀ u ∈ U, ρ (rootPt I hred hT hα a) u ∈ U)
    (g : WithConv (A →ₐ[k] k)) : ∀ u ∈ U, ρ g u ∈ U := by
  have hg : g ∈ Subgroup.closure ((killSubgroup (k := k) I : Set (WithConv (A →ₐ[k] k))) ∪ rootPtSet I hred hT) := by
    rw [closure_killSubgroup_union_rootPtSet_eq_top I hred hT]; trivial
  have key : (∀ u ∈ U, ρ g u ∈ U) ∧ ∀ u ∈ U, ρ g⁻¹ u ∈ U := by
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with hx | ⟨α, hα, a, rfl⟩
      · exact ⟨h1 x hx, h1 _ (inv_mem hx)⟩
      · refine ⟨h2 α hα a, ?_⟩
        rw [← rootPt_neg]; exact h2 α hα (-a)
    | one => simp
    | mul x y _ _ hx hy =>
      refine ⟨fun u hu => ?_, fun u hu => ?_⟩
      · rw [map_mul]; exact hx.1 _ (hy.1 u hu)
      · rw [mul_inv_rev, map_mul]; exact hy.2 _ (hx.2 u hu)
    | inv x _ hx => exact ⟨hx.2, by rw [inv_inv]; exact hx.1⟩
  exact key.1

include hred in
/-- **Separated weights.** If no weight outside `S` is `μ + n • α` with `μ ∈ S` and `α` a root, then the sum of the weight spaces for `S`
is a submodule. -/
theorem stable_iSup_wt [FiniteDimensional k V] (hρ : IsRational ρ) (S : Set (CharLattice k I))
    (hS : ∀ μ ∈ S, ∀ α ∈ rootSet I hT.isTorus, ∀ n : ℕ, wt I ρ (μ + n • α) ≠ ⊥ → μ + n • α ∈ S) (g : WithConv (A →ₐ[k] k)) :
    ∀ u ∈ ⨆ μ ∈ S, wt I ρ μ, ρ g u ∈ ⨆ μ ∈ S, wt I ρ μ := by
  have key : ∀ g : WithConv (A →ₐ[k] k), (∀ μ ∈ S, ∀ u ∈ wt I ρ μ, ρ g u ∈ ⨆ μ ∈ S, wt I ρ μ) →
      ∀ u ∈ ⨆ μ ∈ S, wt I ρ μ, ρ g u ∈ ⨆ μ ∈ S, wt I ρ μ := fun g h => by
    have : ⨆ μ ∈ S, wt I ρ μ ≤ (⨆ μ ∈ S, wt I ρ μ).comap (ρ g) := iSup₂_le fun μ hμ u hu => h μ hμ u hu
    exact this
  refine stable_of_torus_of_root hred hT (fun t ht => key t fun μ hμ u hu => ?_) (fun α hα a => key _ fun μ hμ u hu => ?_) g
  · rw [hu t ((mem_killSubgroup_iff I t).1 ht)]
    exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ hu))
  · obtain ⟨N, X, hX⟩ := exists_rootOps hred hT hρ hα
    rw [hX.rep_apply]
    refine Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ ?_
    have h1 := hX.mem_wt hu n
    by_cases h0 : wt I ρ (μ + n • α) = ⊥
    · rw [h0, Submodule.mem_bot] at h1; rw [h1]; exact zero_mem _
    · exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem (hS μ hμ α hα n h0) h1)

/-! ### Weyl elements -/

theorem torusPtChar_weyl_smul (n : normaliserPoints k I) (μ : CharLattice k I) (t : WithConv (A →ₐ[k] k))
    (ht : ∀ a ∈ I, t.ofConv a = 0) (ht' : ∀ a ∈ I, (n.1⁻¹ * t * n.1).ofConv a = 0) :
    torusPtChar I t ht (Multiplicative.ofAdd ((QuotientGroup.mk n : WeylGroup k I) • μ)) =
      torusPtChar I (n.1⁻¹ * t * n.1) ht' (Multiplicative.ofAdd μ) := by
  rw [torusPtChar_ofAdd, torusPtChar_ofAdd]
  have h1 : (Additive.toMul ((QuotientGroup.mk n : WeylGroup k I) • μ)).val = quotConj I n⁻¹ (Additive.toMul μ).val := rfl
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (Additive.toMul μ).val
  rw [h1, ← ha, quotConj_mk]
  change t.ofConv (conjAlgEquiv n.1⁻¹ a) = (n.1⁻¹ * t * n.1).ofConv a
  rw [ofConv_conjAlgEquiv_apply, inv_inv]

/-- An element of `N_G(T)` over `w ∈ W` maps the weight space of `μ` to that of `w • μ`. -/
theorem rep_mem_wt_smul (n : normaliserPoints k I) {μ : CharLattice k I} {v : V} (hv : v ∈ wt I ρ μ) :
    ρ n.1 v ∈ wt I ρ ((QuotientGroup.mk n : WeylGroup k I) • μ) := fun t ht => by
  have ht' := ((mem_normaliserPoints_iff I n.1).1 n.2 t ht).2
  rw [torusPtChar_weyl_smul n μ t ht ht', ← map_smul, ← hv _ ht', ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
  congr 2; group

theorem finrank_wt_smul [FiniteDimensional k V] (w : WeylGroup k I) (μ : CharLattice k I) :
    Module.finrank k (wt I ρ (w • μ)) = Module.finrank k (wt I ρ μ) := by
  have key : ∀ (w : WeylGroup k I) (μ : CharLattice k I), Module.finrank k (wt I ρ μ) ≤ Module.finrank k (wt I ρ (w • μ)) := fun w μ => by
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
    refine LinearMap.finrank_le_finrank_of_injective (f := (ρ n.1).restrict fun v hv => rep_mem_wt_smul n hv) fun x y h => ?_
    have h1 : ρ n.1 x = ρ n.1 y := congrArg Subtype.val h
    have h2 := congrArg (ρ n.1⁻¹) h1
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one] at h2
    exact Subtype.ext h2
  refine le_antisymm ?_ (key w μ)
  have := key w⁻¹ (w • μ)
  rwa [inv_smul_smul] at this

theorem wt_smul_ne_bot [FiniteDimensional k V] (w : WeylGroup k I) {μ : CharLattice k I} (h : wt I ρ μ ≠ ⊥) : wt I ρ (w • μ) ≠ ⊥ := by
  rw [Ne, ← Submodule.finrank_eq_zero (R := k)] at h ⊢
  rwa [finrank_wt_smul]

/-! ### Projections and strings -/

include hT in
/-- The projection to a weight space. -/
theorem exists_wtProj [FiniteDimensional k V] (hρ : IsRational ρ) (μ : CharLattice k I) : ∃ π : V →ₗ[k] V, (∀ v, π v ∈ wt I ρ μ) ∧
    (∀ v ∈ wt I ρ μ, π v = v) ∧ ∀ ν ≠ μ, ∀ v ∈ wt I ρ ν, π v = 0 := by
  have hc : IsCompl (wt I ρ μ) (⨆ (ν) (_ : ν ≠ μ), wt I ρ ν) := by
    refine ⟨iSupIndep_wt hT.isTorus μ, codisjoint_iff.2 ?_⟩
    rw [eq_top_iff, ← iSup_wt_eq_top hT.isTorus hρ]
    refine iSup_le fun ν => ?_
    by_cases h : ν = μ
    · subst h; exact le_sup_left
    · exact le_sup_of_le_right (le_iSup₂_of_le ν h le_rfl)
  refine ⟨(wt I ρ μ).subtype ∘ₗ Submodule.projectionOnto _ _ hc, fun v => Subtype.property _, fun v hv => ?_, fun ν hν v hv => ?_⟩
  · exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hc ⟨v, hv⟩)
  · have h1 : v ∈ ⨆ (ν) (_ : ν ≠ μ), wt I ρ ν := Submodule.mem_iSup_of_mem ν (Submodule.mem_iSup_of_mem hν hv)
    exact congrArg Subtype.val ((Submodule.projectionOnto_apply_eq_zero_iff hc).2 h1)

/-- **Strings.** Let `v` have weight `μ`, let `X` and `Y` be the operators for `α` and `-α`, and suppose that `X n v = 0` for `n ≥ 1`. If
`m = ⟨μ, α^∨⟩ ≥ 0`, then `X j (Y j v) = C(m, j) v` up to a factor `c ^ j ≠ 0`. -/
theorem exists_string [FiniteDimensional k V] (hρ : IsRational ρ) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) {N N' : ℕ} {X Y : ℕ → Module.End k V}
    (hX : IsRootOps hred hT ρ hα N X) (hY : IsRootOps hred hT ρ (neg_mem_rootSet I hred hT hα) N' Y) : ∃ c : k, c ≠ 0 ∧
    ∀ {μ : CharLattice k I} {v : V} {m : ℕ}, v ∈ wt I ρ μ → (∀ n, 1 ≤ n → X n v = 0) → (weylRootDatum I hred hT).coroot α μ = m →
      ∀ j, c ^ j • X j (Y j v) = (m.choose j : k) • v := by
  have := IsAlgClosed.instInfinite (K := k)
  obtain ⟨c, hc, -, -, -, -, -, h⟩ := steinberg_calculus I hred hT hα
  obtain ⟨γ, hγ, hγα⟩ := exists_cocharLatticeOf_eq I hT.isTorus ((weylRootDatum I hred hT).coroot α)
  refine ⟨c, hc, fun {μ v m} hv hv0 hm j => ?_⟩
  have hst := (h γ hγ hγα).2
  obtain ⟨π, -, hπ1, hπ2⟩ := exists_wtProj hT hρ μ
  have hfix : ∀ a, ρ (rootPt I hred hT hα a) v = v := fun a => by
    rw [(hX.mono (Nat.le_succ N)).rep_apply, Finset.sum_range_succ', Finset.sum_eq_zero (fun n _ => by rw [hv0 _ (by omega), smul_zero]), hX.zero]
    simp
  have hαt : ∀ i j : ℕ, μ + j • -α + i • α = μ → i = j := fun i j hij => by
    have h1 := congrArg ((weylRootDatum I hred hT).coroot α) hij
    rw [map_add, map_add, map_nsmul, map_nsmul, map_neg, (weylRootDatum I hred hT).coroot_self hα, nsmul_eq_mul, nsmul_eq_mul] at h1
    omega
  have hYa : ∀ b, ρ (steinY I hred hT hα c b) v = ∑ j ∈ Finset.range (N' + 1), (c * b) ^ j • Y j v := fun b =>
    (hY.mono (Nat.le_succ N')).rep_apply (c * b) v
  have hY0 : ∀ j, Y j v ∈ wt I ρ (μ + j • -α) := fun j => hY.mem_wt hv j
  have hπY : ∀ b, π (ρ (steinY I hred hT hα c b) v) = v := fun b => by
    rw [hYa, map_sum, Finset.sum_range_succ', Finset.sum_eq_zero (fun n _ => ?_), hY.zero]
    · simp [hπ1 v hv]
    · rw [map_smul, hπ2 _ (fun h0 => ?_) _ (hY0 (n + 1)), smul_zero]
      have := hαt 0 (n + 1) (by rw [zero_nsmul, add_zero]; exact h0)
      omega
  have hπX : ∀ i j, π (X i (Y j v)) = if i = j then X i (Y j v) else 0 := fun i j => by
    have h1 := hX.mem_wt (hY0 j) i
    split_ifs with h2
    · subst h2
      refine hπ1 _ ?_
      have h3 : μ + i • -α + i • α = μ := by rw [neg_nsmul, neg_add_cancel_right]
      rwa [h3] at h1
    · exact hπ2 _ (fun h0 => h2 (hαt i j h0)) _ h1
  have key : ∀ b ∉ ({-1} : Set k), ∑ n ∈ Finset.range (max (N' + 1) (m + 1) + j + 1), b ^ n • (c ^ n • X n (Y n v) - (m.choose n : k) • v) = 0 := by
    intro b hb
    have hb' : 1 + 1 * b ≠ 0 := fun h0 => hb (by rw [Set.mem_singleton_iff]; linear_combination h0)
    have h1 := congrArg (fun g => π (ρ g v)) (hst 1 b hb')
    simp only [map_mul, mul_apply_eq_comp] at h1
    rw [hfix, hv _ (cocharEval_kills I γ hγ _), torusPtChar_cocharEval I γ hγ, hγα, map_smul, map_smul, hπY, hYa, map_sum, map_sum] at h1
    have hm' : (weylRootDatum I hred hT).coroot α μ = m := hm
    rw [hm', zpow_natCast, Units.val_mk0, one_mul, add_comm 1 b, add_pow, Finset.sum_smul] at h1
    have h2 : ∀ n, π (ρ (rootPt I hred hT hα 1) ((c * b) ^ n • Y n v)) = b ^ n • c ^ n • X n (Y n v) := fun n => by
      rw [map_smul, map_smul, (hX.mono (show N ≤ N + n + 1 by omega)).rep_apply, map_sum, Finset.sum_eq_single n]
      · rw [map_smul, hπX, ite_eq_left rfl, one_pow, one_smul, mul_pow, mul_comm, mul_smul]
      · intro i _ hi; rw [map_smul, hπX, ite_eq_right hi, smul_zero]
      · intro hn; exact absurd (Finset.mem_range.2 (by omega)) hn
    rw [Finset.sum_congr rfl fun n _ => h2 n] at h1
    simp only [smul_sub, Finset.sum_sub_distrib, sub_eq_zero]
    refine Eq.trans (Eq.trans ?_ h1) ?_
    · refine (Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hn => ?_).symm
      rw [hY.eq_zero n (by simp at hn; omega)]; simp
    · refine Eq.trans (Finset.sum_congr rfl fun n _ => ?_) (Finset.sum_subset (Finset.range_mono (show m + 1 ≤ _ by omega)) fun n _ hn => ?_)
      · rw [one_pow, mul_one, mul_smul]
      · rw [Nat.choose_eq_zero_of_lt (by simp at hn; omega)]; simp
  exact sub_eq_zero.1 (coeff_eq_zero_of_forall_notMem (k := k) (Set.finite_singleton _) key (by omega : j < _))

include hT in
/-- **Strings of weights.** If `μ` is a weight, `μ + n • α` is not a weight for `n ≥ 1`, and `C(m, j) ≠ 0` in `k` for `m = ⟨μ, α^∨⟩`, then
`μ - j • α` is a weight. -/
theorem wt_sub_smul_ne_bot [FiniteDimensional k V] (hρ : IsRational ρ) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) {μ : CharLattice k I}
    (hμ : wt I ρ μ ≠ ⊥) (htop : ∀ n : ℕ, 1 ≤ n → wt I ρ (μ + n • α) = ⊥) {m : ℕ} (hm : (weylRootDatum I hred hT).coroot α μ = m) {j : ℕ}
    (hj : (m.choose j : k) ≠ 0) : wt I ρ (μ - j • α) ≠ ⊥ := by
  obtain ⟨N, X, hX⟩ := exists_rootOps hred hT hρ hα
  obtain ⟨N', Y, hY⟩ := exists_rootOps hred hT hρ (neg_mem_rootSet I hred hT hα)
  obtain ⟨c, -, h⟩ := exists_string hred hT hρ hα hX hY
  obtain ⟨v, hv, hv0⟩ := (wt I ρ μ).ne_bot_iff.1 hμ
  have h1 := h hv (fun n hn => by have := hX.mem_wt hv n; rwa [htop n hn] at this) hm j
  intro h0
  have h2 := hY.mem_wt hv j
  rw [neg_nsmul, ← sub_eq_add_neg, h0, Submodule.mem_bot] at h2
  rw [h2, map_zero, smul_zero] at h1
  exact (smul_ne_zero hj hv0) h1.symm

end GroupScheme
end AlgebraicGeometry
