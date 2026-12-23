/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.Weights.Equivariant
import AlgGroups.Structure.RootSubgroups.CommutatorUnit

/-!
# Highest weights relative to a base of the root system

Let `G = Spec A` be connected reductive with maximal torus `T = Spec (A ⧸ I)` and let `b` be a base of its roots.

* `exists_posOn`: a cocharacter `y` of `T` which is positive on the simple roots; `PosOn.isPos_iff`: then a root is positive for `b` iff it is
  positive on `y`.
* `stable_of_simple`: a subspace which is stable under `T(k)`, the positive root subgroups and the root subgroups of the negatives of the simple roots
  is a submodule.
* `Dominant b lam`, `Restricted b p lam`: `0 ≤ ⟨lam, α^∨⟩`, and `0 ≤ ⟨lam, α^∨⟩ < p`, for all simple roots `α`.
* `IsHighest b ρ lam`: `lam` is a weight of `ρ`, and every weight is `lam` minus a sum of simple roots.
* `IsHighest.dominant`: highest weights are dominant.
* `exists_isHighest`: a simple module has a highest weight; `IsHighest.unique`; `exists_equiv_of_isHighest`: it determines the module.
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct ReflectionParabolic

namespace AlgebraicGeometry
namespace GroupScheme

section Form

/-- A linear form on a lattice with prescribed values on linearly independent vectors, up to a common multiple. -/
theorem exists_form_of_linearIndependent {X ι : Type*} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [Finite ι] {x : ι → X}
    (hx : LinearIndependent ℤ x) (c : ι → ℤ) : ∃ (N : ℕ) (y : X →+ ℤ), 0 < N ∧ ∀ i, y (x i) = N * c i := by
  classical
  let B := Module.finBasis ℤ X
  let e : X →ₗ[ℤ] (Fin (Module.finrank ℤ X) → ℚ) := (LinearMap.compLeft (Algebra.linearMap ℤ ℚ) _) ∘ₗ B.equivFun.toLinearMap
  have he : ∀ z j, e z j = (B.repr z j : ℚ) := fun z j => rfl
  have hinj : Function.Injective e := fun z w h => B.repr.injective (Finsupp.ext fun j => by
    have := congrFun h j; rw [he, he] at this; exact_mod_cast this)
  have h1 : LinearIndependent ℚ (fun i => e (x i)) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).1 (hx.map' e (LinearMap.ker_eq_bot.2 hinj))
  obtain ⟨g, hg⟩ : ∃ g : (Fin (Module.finrank ℤ X) → ℚ) →ₗ[ℚ] ℚ, ∀ i, g (e (x i)) = c i := by
    obtain ⟨g, hg⟩ := LinearMap.exists_extend ((Finsupp.linearCombination ℚ fun i => (c i : ℚ)) ∘ₗ h1.repr)
    refine ⟨g, fun i => ?_⟩
    let z : Submodule.span ℚ (Set.range fun i => e (x i)) := ⟨e (x i), Submodule.subset_span ⟨i, rfl⟩⟩
    have h2 : g z.1 = Finsupp.linearCombination ℚ (fun i => (c i : ℚ)) (h1.repr z) := LinearMap.congr_fun hg z
    have h3 : h1.repr z = Finsupp.single i 1 := h1.repr_eq_single i z rfl
    rw [h3, Finsupp.linearCombination_single, one_smul] at h2
    exact h2
  obtain ⟨⟨N, hN⟩, hN'⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun j => g (Pi.single j 1)
  have hN0 : N ≠ 0 := nonZeroDivisors.ne_zero hN
  choose m hm using hN'
  have hm' : ∀ j, (m j : ℚ) = N * g (Pi.single j 1) := fun j => (hm j).trans (by rw [zsmul_eq_mul])
  let y : X →ₗ[ℤ] ℤ := B.constr ℤ m
  have hy : ∀ z, (y z : ℚ) = N * g (e z) := fun z => by
    rw [show y z = _ from B.constr_apply_fintype ℤ m z, show e z = ∑ j, (B.repr z j : ℚ) • Pi.single j (1 : ℚ) from ?_, map_sum, Finset.mul_sum]
    · push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, smul_eq_mul, Int.cast_mul, hm', B.equivFun_apply]; ring
    · ext j; simp [he, Finset.sum_apply, Pi.single_apply]
  refine ⟨N.natAbs, N.sign • y.toAddMonoidHom, Int.natAbs_pos.2 hN0, fun i => ?_⟩
  have h2 : y (x i) = N * c i := by have := hy (x i); rw [hg] at this; exact_mod_cast this
  change N.sign • y (x i) = _
  rw [h2, smul_eq_mul, ← mul_assoc, Int.sign_mul_self_eq_natAbs]

end Form

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  (b : (reductiveRootDatum I hred hT).Base)

/-- `y` is positive on the simple roots. -/
def PosOn (y : CocharLattice k I) : Prop := ∀ i ∈ b.support, 0 < y i.1

/-- `⟨lam, α^∨⟩ ≥ 0` for the simple roots `α`. -/
def Dominant (lam : CharLattice k I) : Prop := ∀ i ∈ b.support, 0 ≤ (weylRootDatum I hred hT).coroot i.1 lam

/-- `0 ≤ ⟨lam, α^∨⟩ < p` for the simple roots `α`. -/
def Restricted (p : ℕ) (lam : CharLattice k I) : Prop :=
  ∀ i ∈ b.support, 0 ≤ (weylRootDatum I hred hT).coroot i.1 lam ∧ (weylRootDatum I hred hT).coroot i.1 lam < p

theorem Restricted.dominant {p : ℕ} {lam : CharLattice k I} (h : Restricted b p lam) : Dominant b lam := fun i hi => (h i hi).1

/-- The monoid of sums of simple roots. -/
def posCone : AddSubmonoid (CharLattice k I) := AddSubmonoid.closure (Subtype.val '' (b.support : Set (rootSet I hT.isTorus)))

variable {b}

theorem mem_posCone_of_simple {i : rootSet I hT.isTorus} (hi : i ∈ b.support) : i.1 ∈ posCone b :=
  AddSubmonoid.subset_closure ⟨i, hi, rfl⟩

theorem mem_posCone_of_isPos {i : rootSet I hT.isTorus} (hi : b.IsPos i) : i.1 ∈ posCone b := by
  have := finite_rootSet_subtype I hT
  refine hi.induction_on_add (p := fun i => i.1 ∈ posCone b) (fun i hi => mem_posCone_of_simple hi) fun i j l h h1 h2 => ?_
  have h' : l.1 = i.1 + j.1 := h
  rw [h']
  exact add_mem h1 (mem_posCone_of_simple h2)

theorem PosOn.nonneg {y : CocharLattice k I} (hy : PosOn b y) {μ : CharLattice k I} (hμ : μ ∈ posCone b) : 0 ≤ y μ ∧ (y μ = 0 → μ = 0) := by
  induction hμ using AddSubmonoid.closure_induction with
  | mem x hx => obtain ⟨i, hi, rfl⟩ := hx; have := hy i hi; exact ⟨this.le, fun h => absurd h this.ne'⟩
  | zero => simp
  | add x z _ _ hx hz =>
    rw [map_add]
    refine ⟨add_nonneg hx.1 hz.1, fun h => ?_⟩
    rw [hx.2 (by linarith [hx.1, hz.1]), hz.2 (by linarith [hx.1, hz.1]), add_zero]

theorem PosOn.pos_of_isPos {y : CocharLattice k I} (hy : PosOn b y) {i : rootSet I hT.isTorus} (hi : b.IsPos i) : 0 < y i.1 := by
  obtain ⟨h1, h2⟩ := hy.nonneg (mem_posCone_of_isPos hi)
  exact lt_of_le_of_ne h1 fun h => i.2.1 (h2 h.symm)

theorem isPos_or_neg (i : rootSet I hT.isTorus) : b.IsPos i ∨ b.IsPos ⟨-i.1, neg_mem_rootSet I hred hT i.2⟩ := by
  have h := RootPairing.Base.IsPos.or_neg b i
  have h1 : (reductiveRootDatum I hred hT).reflectionPerm i i = ⟨-i.1, neg_mem_rootSet I hred hT i.2⟩ :=
    Subtype.ext (show (weylRootDatum I hred hT).s i.1 • i.1 = -i.1 from LatticeReflectionDatum.s_smul_self i.2)
  rw [← h1]; exact h

theorem PosOn.isPos_iff {y : CocharLattice k I} (hy : PosOn b y) (i : rootSet I hT.isTorus) : b.IsPos i ↔ 0 < y i.1 := by
  refine ⟨hy.pos_of_isPos, fun h => (isPos_or_neg i).resolve_right fun h1 => ?_⟩
  have h2 : 0 < y (-i.1) := hy.pos_of_isPos h1
  rw [map_neg] at h2
  omega

theorem PosOn.isRegularCochar {y : CocharLattice k I} (hy : PosOn b y) : IsRegularCochar I hT.isTorus y := fun α hα h0 => by
  rcases isPos_or_neg (b := b) ⟨α, hα⟩ with h | h
  · exact (hy.pos_of_isPos h).ne' h0
  · have h2 : 0 < y (-α) := hy.pos_of_isPos h
    rw [map_neg, h0] at h2; exact lt_irrefl _ h2

variable (b) in
theorem exists_posOn : ∃ y : CocharLattice k I, PosOn b y := by
  have := free_charLattice I hT.isTorus
  have := moduleFinite_charLattice I hT.isTorus
  obtain ⟨N, y, hN, hy⟩ := exists_form_of_linearIndependent (x := fun i : b.support => i.1.1) b.linearIndepOn_root fun _ => 1
  exact ⟨y, fun i hi => by rw [hy ⟨i, hi⟩]; positivity⟩

/-! ### Generation by simple roots -/

variable {V : Type*} [AddCommGroup V] [Module k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V}

variable (b) in
/-- A subspace which is stable under `T(k)`, the positive root subgroups and the root subgroups for the negatives of the simple roots is a
submodule. -/
theorem stable_of_simple {U : Submodule k V} (h1 : ∀ t ∈ killSubgroup (k := k) I, ∀ u ∈ U, ρ t u ∈ U)
    (h2 : ∀ i : rootSet I hT.isTorus, b.IsPos i → ∀ (a : k), ∀ u ∈ U, ρ (rootPt I hred hT i.2 a) u ∈ U)
    (h3 : ∀ i ∈ b.support, ∀ (a : k), ∀ u ∈ U, ρ (rootPt I hred hT (neg_mem_rootSet I hred hT i.2) a) u ∈ U)
    (g : WithConv (A →ₐ[k] k)) : ∀ u ∈ U, ρ g u ∈ U := by
  have := finite_rootSet_subtype I hT
  have := isReduced_reductiveRootDatum I hred hT
  let p : rootSet I hT.isTorus → Prop := fun i => ∀ (a : k), ∀ u ∈ U, ρ (rootPt I hred hT (neg_mem_rootSet I hred hT i.2) a) u ∈ U
  have key : ∀ i, b.IsPos i → p i := fun i hi => by
    refine hi.induction_on_reflect (p := p) h3 fun i j hi hj a u hu => ?_
    obtain ⟨c, hc, hm, -, hms, -⟩ := steinberg_calculus I hred hT j.2
    set n := steinM I hred hT j.2 c 1 with hn
    have hnU : ∀ u ∈ U, ρ n u ∈ U := fun u hu => by
      rw [hn, steinM, map_mul, map_mul]
      exact h2 j (RootPairing.Base.isPos_of_mem_support hj) _ _ (h3 j hj _ _ (h2 j (RootPairing.Base.isPos_of_mem_support hj) _ _ hu))
    have hnU' : ∀ u ∈ U, ρ n⁻¹ u ∈ U := fun u hu => by
      rw [hn, steinM_one_inv, steinM, map_mul, map_mul]
      exact h2 j (RootPairing.Base.isPos_of_mem_support hj) _ _ (h3 j hj _ _ (h2 j (RootPairing.Base.isPos_of_mem_support hj) _ _ hu))
    obtain ⟨d, hd, hconj⟩ := exists_conj_rootPt_smul I hred hT (neg_mem_rootSet I hred hT i.2) ⟨n, hm⟩
    have h4 := hconj (d⁻¹ * a)
    rw [mul_inv_cancel_left₀ hd] at h4
    have h5 : (QuotientGroup.mk (⟨n, hm⟩ : normaliserPoints k I) : WeylGroup k I) • -i.1 =
        -((reductiveRootDatum I hred hT).reflectionPerm j i).1 := by
      rw [smul_neg, hms]
      rfl
    rw [← rootPt_congr_root I hred hT h5 (smul_mem_rootSet I hT.isTorus _ (neg_mem_rootSet I hred hT i.2)), ← h4, map_mul, map_mul]
    exact hnU _ (hi _ _ (hnU' _ hu))
  refine stable_of_torus_of_root hred hT h1 (fun α hα a => ?_) g
  rcases isPos_or_neg (b := b) ⟨α, hα⟩ with h | h
  · exact h2 _ h a
  · have h4 := key _ h a
    rwa [rootPt_congr_root I hred hT (neg_neg α) _ hα] at h4

/-! ### Highest weights -/

variable (b) in
/-- `lam` is the highest weight of `ρ`: it is a weight, and every weight is `lam` minus a sum of simple roots. -/
structure IsHighest (ρ : Representation k (WithConv (A →ₐ[k] k)) V) (lam : CharLattice k I) : Prop where
  ne_bot : wt I ρ lam ≠ ⊥
  sub_mem : ∀ ν, wt I ρ ν ≠ ⊥ → lam - ν ∈ posCone b

theorem IsHighest.isTop {lam : CharLattice k I} (h : IsHighest b ρ lam) {y : CocharLattice k I} (hy : PosOn b y) : IsTop ρ y lam :=
  ⟨h.ne_bot, fun ν hν hne => by
    obtain ⟨h1, h2⟩ := hy.nonneg (h.sub_mem ν hν)
    rw [map_sub] at h1 h2
    refine lt_of_le_of_ne (by linarith) fun h3 => hne ?_
    exact (sub_eq_zero.1 (h2 (by rw [h3, sub_self]))).symm⟩

theorem IsHighest.unique {lam mu : CharLattice k I} (h : IsHighest b ρ lam) (h' : IsHighest b ρ mu) : lam = mu := by
  obtain ⟨y, hy⟩ := exists_posOn b
  obtain ⟨h1, h2⟩ := hy.nonneg (h.sub_mem mu h'.ne_bot)
  obtain ⟨h3, -⟩ := hy.nonneg (h'.sub_mem lam h.ne_bot)
  rw [map_sub] at h1 h2 h3
  exact sub_eq_zero.1 (h2 (by linarith))

/-- Highest weights are dominant. -/
theorem IsHighest.dominant [FiniteDimensional k V] {lam : CharLattice k I} (h : IsHighest b ρ lam) : Dominant b lam := fun i hi => by
  obtain ⟨y, hy⟩ := exists_posOn b
  have h1 := h.sub_mem _ (wt_smul_ne_bot ((weylRootDatum I hred hT).s i.1) h.ne_bot)
  rw [(weylRootDatum I hred hT).s_smul i.2, sub_sub_cancel] at h1
  have h2 := (hy.nonneg h1).1
  rw [map_zsmul, smul_eq_mul] at h2
  exact nonneg_of_mul_nonneg_left h2 (hy i hi)

variable (b) in
/-- If `v` has weight `mu`, is fixed by the positive root subgroups and generates `V`, then `mu` is the highest weight. -/
theorem isHighest_of_cyclic [FiniteDimensional k V] (hρ : IsRational ρ) {mu : CharLattice k I} {v : V}
    (hs : ∀ N : Submodule k V, (∀ g, ∀ w ∈ N, ρ g w ∈ N) → v ∈ N → N = ⊤) (hv : v ∈ wt I ρ mu) (hv0 : v ≠ 0)
    (hfix : ∀ i : rootSet I hT.isTorus, b.IsPos i → ∀ a, ρ (rootPt I hred hT i.2 a) v = v) : IsHighest b ρ mu := by
  obtain ⟨y, hy⟩ := exists_posOn b
  obtain ⟨c, hc, rfl⟩ := exists_cocharLatticeOf_eq I hT.isTorus y
  let S : Set (CharLattice k I) := {ν | mu - ν ∈ posCone b}
  let U : Submodule k V := ⨆ ν ∈ S, wt I ρ ν
  have hvU : v ∈ U := Submodule.mem_iSup_of_mem mu (Submodule.mem_iSup_of_mem (by change mu - mu ∈ posCone b; rw [sub_self]; exact zero_mem _) hv)
  -- `U` is stable under the negative root subgroups
  have hneg : ∀ α (hα : α ∈ rootSet I hT.isTorus), cocharLatticeOf I c hc α < 0 → ∀ a, ∀ u ∈ U, ρ (rootPt I hred hT hα a) u ∈ U := fun α hα hlt a => by
    obtain ⟨N, X, hX⟩ := exists_rootOps hred hT hρ hα
    have : U ≤ U.comap (ρ (rootPt I hred hT hα a)) := iSup₂_le fun ν hν u hu => by
      rw [Submodule.mem_comap, hX.rep_apply]
      refine Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem ?_ (hX.mem_wt hu n)))
      have h1 : -α ∈ posCone b := by
        refine mem_posCone_of_isPos (i := ⟨-α, neg_mem_rootSet I hred hT hα⟩) ((hy.isPos_iff _).2 ?_)
        rw [map_neg]; omega
      have h2 : mu - (ν + n • α) = (mu - ν) + n • -α := by rw [neg_nsmul]; abel
      change mu - (ν + n • α) ∈ posCone b
      rw [h2]; exact add_mem hν (AddSubmonoid.nsmul_mem _ h1 n)
    exact this
  have hU : U = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top U (lt_top_iff_ne_top.2 hne)
    have hcell : ∀ g, f (ρ g v) = 0 := fun g => by
      obtain ⟨F, hF⟩ := hρ f v
      suffices F = 0 by rw [hF, this, map_zero]
      refine eq_zero_of_forall_cell c fun u p hu hp => ?_
      rw [← hF]
      obtain ⟨l, x, hl, hx, rfl⟩ := exists_levi_mul_unipotent c hp
      rw [dynamicLeviIdeal_eq_of_isRegularCochar I hred hT c hc hy.isRegularCochar] at hl
      have hxv : ρ x v = v := by
        obtain ⟨N, αs, hαs, hinj, hall⟩ := exists_posRootFamily I hT c hc
        obtain ⟨a, ha, -⟩ := existsUnique_prodPt_eq I hred hT c hc αs hαs hinj hall x hx
        rw [← ha]
        refine List.prod_induction (fun g => ρ g v = v) (fun a b ha hb => ?_) (by rw [map_one]; rfl) (fun z hz => ?_)
        · rw [map_mul, mul_apply_eq_comp, hb, ha]
        · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
          exact hfix ⟨αs i, (hαs i).1⟩ ((hy.isPos_iff _).2 (hαs i).2) _
      have huU : ∀ w ∈ U, ρ u w ∈ U := by
        have hc' := CocharFactorsThrough.neg I hc
        obtain ⟨N, αs, hαs, hinj, hall⟩ := exists_posRootFamily I hT c.neg hc'
        obtain ⟨a, ha, -⟩ := existsUnique_prodPt_eq I hred hT c.neg hc' αs hαs hinj hall u hu
        rw [← ha]
        refine List.prod_induction (fun g => ∀ w ∈ U, ρ g w ∈ U) (fun a b ha hb w hw => ?_) (fun w hw => by rw [map_one]; exact hw) (fun z hz => ?_)
        · rw [map_mul, mul_apply_eq_comp]; exact ha _ (hb _ hw)
        · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
          have h1 := (hαs i).2
          rw [cocharLatticeOf_neg I c hc] at h1
          exact hneg _ (hαs i).1 (by change 0 < -(cocharLatticeOf I c hc (αs i)) at h1; omega) _
      rw [map_mul, mul_apply_eq_comp, map_mul, mul_apply_eq_comp, hxv, hv l hl]
      exact hf (huU _ (Submodule.smul_mem _ _ hvU))
    let N : Submodule k V := ⨅ g, (LinearMap.ker f).comap (ρ g)
    have hN : ∀ w, w ∈ N ↔ ∀ g, f (ρ g w) = 0 := fun w => by simp [N, Submodule.mem_iInf]
    have h := hs N (fun g w hw => (hN _).2 fun h => by rw [← mul_apply_eq_comp, ← map_mul]; exact (hN w).1 hw _) ((hN v).2 hcell)
    refine hf0 (LinearMap.ext fun w => ?_)
    have h1 := (hN w).1 (h ▸ trivial) 1
    rwa [map_one] at h1
  refine ⟨(Submodule.ne_bot_iff _).2 ⟨v, hv, hv0⟩, fun ν hν => ?_⟩
  by_contra hnot
  refine hν ?_
  have h1 := iSupIndep_wt (ρ := ρ) hT.isTorus ν
  have h2 : (⨆ (j) (_ : j ≠ ν), wt I ρ j) = ⊤ := by
    rw [eq_top_iff, ← hU]
    exact iSup₂_le fun j hj => le_iSup₂_of_le j (fun h => hnot (h ▸ hj)) le_rfl
  rwa [h2, disjoint_top] at h1

variable (b) in
/-- In a simple module, the weight of a nonzero vector fixed by the positive root subgroups is the highest weight. -/
theorem isHighest_of_fixed [FiniteDimensional k V] (hρ : IsRational ρ) (hs : NoSub ρ) {mu : CharLattice k I} {v : V} (hv : v ∈ wt I ρ mu) (hv0 : v ≠ 0)
    (hfix : ∀ i : rootSet I hT.isTorus, b.IsPos i → ∀ a, ρ (rootPt I hred hT i.2 a) v = v) : IsHighest b ρ mu :=
  isHighest_of_cyclic b hρ (fun N hN hvN => (hs N hN).resolve_left fun h => hv0 (by rwa [h, Submodule.mem_bot] at hvN)) hv hv0 hfix

variable (b) in
/-- A simple module has a highest weight. -/
theorem exists_isHighest [FiniteDimensional k V] [Nontrivial V] (hρ : IsRational ρ) (hs : NoSub ρ) : ∃ lam, IsHighest b ρ lam := by
  obtain ⟨y, hy⟩ := exists_posOn b
  have hne : {μ | wt I ρ μ ≠ ⊥}.Nonempty := by
    by_contra h
    have h2 : ∀ μ, wt I ρ μ = ⊥ := fun μ => by
      by_contra h3
      exact h ⟨μ, h3⟩
    have h1 := iSup_wt_eq_top hT.isTorus hρ
    simp only [h2, iSup_bot] at h1
    exact bot_ne_top h1
  obtain ⟨μ, hμ, hmax⟩ := (finite_weights hT ρ).exists_maximalFor (fun μ => y μ) _ hne
  obtain ⟨v, hv, hv0⟩ := (wt I ρ μ).ne_bot_iff.1 hμ
  refine ⟨μ, isHighest_of_fixed b hρ hs hv hv0 fun i hi a => ?_⟩
  obtain ⟨N, X, hX⟩ := exists_rootOps hred hT hρ i.2
  rw [(hX.mono (Nat.le_succ N)).rep_apply, Finset.sum_range_succ', Finset.sum_eq_zero (fun n _ => ?_), hX.zero]
  · simp
  · have h1 := hX.mem_wt hv (n + 1)
    by_cases h0 : wt I ρ (μ + (n + 1) • i.1) = ⊥
    · rw [h0, Submodule.mem_bot] at h1; rw [h1, smul_zero]
    · have h2 : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) * y i.1 := mul_pos (by omega) (hy.pos_of_isPos hi)
      have h3 : y μ < y (μ + (n + 1) • i.1) := by rw [map_add, map_nsmul, nsmul_eq_mul]; omega
      exact absurd (hmax h0 h3.le) (not_le.2 h3)

/-- **A simple module is determined by its highest weight.** -/
theorem exists_equiv_of_isHighest {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k V] [FiniteDimensional k W]
    {σ : Representation k (WithConv (A →ₐ[k] k)) W} (hρ : IsRational ρ) (hσ : IsRational σ) (h1 : NoSub ρ) (h2 : NoSub σ) {lam : CharLattice k I}
    (h : IsHighest b ρ lam) (h' : IsHighest b σ lam) : ∃ e : V ≃ₗ[k] W, ∀ g v, e (ρ g v) = σ g (e v) := by
  obtain ⟨y, hy⟩ := exists_posOn b
  exact exists_equiv_of_isTop hred hT hρ hσ h1 h2 hy.isRegularCochar (h.isTop hy) (h'.isTop hy)

end GroupScheme
end AlgebraicGeometry
