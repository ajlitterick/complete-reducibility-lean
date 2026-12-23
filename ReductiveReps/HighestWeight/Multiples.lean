/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.HighestWeight.Primitive
import AlgGroups.Structure.Lie.TwoRootFixed

/-!
# Multiples of dominant weights

Let `G = Spec A` be connected reductive with maximal torus `T = Spec (A ⧸ I)` and let `b` be a base of its roots. A positive multiple of every
dominant weight is the highest weight of a simple module.

* `exists_fundamental`: for a simple root `α` there is such a highest weight `χ` with `⟨χ, α^∨⟩ > 0` and `⟨χ, β^∨⟩ = 0` for the other simple roots
  `β`. It is the weight of the line in Chevalley's theorem whose stabiliser is the maximal parabolic subgroup of `α`.
* `exists_central`: a multiple of a weight orthogonal to the simple coroots is the restriction of a character of `G`, a determinant.
* `exists_nsmul_hasSimple`: the general case.
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct ReflectionParabolic

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {b : (reductiveRootDatum I hred hT).Base}

theorem exists_fundamental {i : rootSet I hT.isTorus} (hi : i ∈ b.support) : ∃ χ, HasSimple b χ ∧
    (∀ j ∈ b.support, j ≠ i → (weylRootDatum I hred hT).coroot j.1 χ = 0) ∧ 0 < (weylRootDatum I hred hT).coroot i.1 χ := by
  classical
  have := free_charLattice I hT.isTorus
  have := moduleFinite_charLattice I hT.isTorus
  obtain ⟨N, y, hN, hy⟩ := exists_form_of_linearIndependent (x := fun i : b.support => i.1.1) b.linearIndepOn_root
    fun j => if j.1 = i then 1 else 0
  have hyi : 0 < y i.1 := by rw [hy ⟨i, hi⟩]; simpa using hN
  have hyj : ∀ j ∈ b.support, j ≠ i → y j.1 = 0 := fun j hj hji => by rw [hy ⟨j, hj⟩]; simp [hji]
  have hypos : ∀ j : rootSet I hT.isTorus, b.IsPos j → 0 ≤ y j.1 := fun j hj => by
    have key : ∀ μ ∈ posCone b, 0 ≤ y μ := fun μ hμ => by
      induction hμ using AddSubmonoid.closure_induction with
      | mem x hx =>
        obtain ⟨l, hl, rfl⟩ := hx
        by_cases hli : l = i
        · rw [hli]; exact hyi.le
        · exact (hyj l hl hli).ge
      | zero => rw [map_zero]
      | add x z _ _ hx hz => rw [map_add]; exact add_nonneg hx hz
    exact key _ (mem_posCone_of_isPos hj)
  obtain ⟨c, hc, hcy⟩ := exists_cocharLatticeOf_eq I hT.isTorus y
  obtain ⟨m, τ, -, hstab⟩ := chevalley_semi_invariant (k := k) (A := A) (dynamicParabolicIdeal k A c)
  let v : Fin (m + 1) → k := Pi.single 0 1
  have hv0 : v ≠ 0 := fun h => one_ne_zero (α := k) (by simpa [v] using congrFun h 0)
  have hstab' : ∀ g, KillsIdeal k A (dynamicParabolicIdeal k A c) g ↔ ∃ d : k, τ.rep g v = d • v := hstab
  have hrat := τ.isRational_rep
  obtain ⟨χ, hχ⟩ := exists_mem_wt_of_line (hT := hT) hrat hv0 fun t ht => (hstab' t).1 fun a ha =>
    ht a (dynamicLeviIdeal_le_of_cocharFactorsThrough hT.toIsTorusIdeal hc (dynamicParabolicIdeal_le_dynamicLeviIdeal (R := k) (A := A) (c := c) ha))
  have hfix : ∀ α (hα : α ∈ rootSet I hT.isTorus), 0 ≤ y α → ∀ a, τ.rep (rootPt I hred hT hα a) v = v := fun α hα h0 =>
    rootPt_apply_of_line hχ hv0 hα fun a => (hstab' _).1 ((killsIdeal_parabolic_iff k _).2 (by
      rcases h0.eq_or_lt with h | h
      · exact leviSubgroup_le_parSubgroup_kPoints c (rootPt_mem_leviSubgroup_of_eq_zero I hred hT hα hc (by rw [hcy, ← h]) a)
      · exact rootPt_mem_parSubgroup_of_pos I hred hT hα hc (by rw [hcy]; exact h) a))
  have hs : HasSimple b χ := hasSimple_of_fixed hrat hχ hv0 fun j hj => hfix j.1 j.2 (hypos j hj)
  refine ⟨χ, hs, fun j hj hji => coroot_eq_zero_of_fixed hχ hv0 j.2 (hfix _ _ (hyj j hj hji).ge)
    (hfix _ _ (by rw [map_neg, hyj j hj hji, neg_zero])), lt_of_le_of_ne (hs.dominant i hi) fun h0 => ?_⟩
  -- otherwise the root subgroup of `-α` stabilises the line
  obtain ⟨U, hU, hvU, hcyc⟩ := exists_cyclic τ.rep v
  have hχ' : (⟨v, hvU⟩ : U) ∈ wt I (τ.rep.subrepresentation U hU) χ := fun t ht => Subtype.ext (hχ t ht)
  have hh : IsHighest b (τ.rep.subrepresentation U hU) χ := isHighest_of_cyclic b (hrat.sub U hU) hcyc hχ'
    (fun h => hv0 (congrArg Subtype.val h)) fun j hj a => Subtype.ext (hfix j.1 j.2 (hypos j hj) a)
  have hneg := neg_mem_rootSet I hred hT i.2
  obtain ⟨M, X, hX⟩ := exists_rootOps hred hT (hrat.sub U hU) hneg
  have h1 : τ.rep (rootPt I hred hT hneg 1) v = (1 : k) • v := by
    have h2 : τ.rep.subrepresentation U hU (rootPt I hred hT hneg 1) ⟨v, hvU⟩ = ⟨v, hvU⟩ := by
      rw [(hX.mono (Nat.le_succ M)).rep_apply, Finset.sum_range_succ', Finset.sum_eq_zero (fun n _ => ?_), hX.zero]
      · simp
      · have h3 := hX.mem_wt hχ' (n + 1)
        rw [hh.wt_sub_eq_bot hi (by rw [← h0]; positivity), Submodule.mem_bot] at h3
        rw [h3, smul_zero]
    rw [one_smul]; exact congrArg Subtype.val h2
  exact rootPt_notMem_parSubgroup_of_neg I hred hT hneg hc (by rw [hcy, map_neg]; omega) one_ne_zero ((killsIdeal_parabolic_iff k _).1 ((hstab' _).2 ⟨1, h1⟩))

/-- An integral combination of simple roots which is orthogonal to the simple coroots is zero. -/
theorem eq_zero_of_orthogonal {x : CharLattice k I} (hx : x ∈ AddSubgroup.closure (Subtype.val '' (b.support : Set (rootSet I hT.isTorus))))
    (h : ∀ i ∈ b.support, (weylRootDatum I hred hT).coroot i.1 x = 0) : x = 0 := by
  have : Finite (WeylGroup k I) := finite_weylGroup I hT.isTorus
  have := Fintype.ofFinite (WeylGroup k I)
  have := free_charLattice I hT.isTorus
  have := moduleFinite_charLattice I hT.isTorus
  by_contra hne
  obtain ⟨N, y, hN, hy⟩ := exists_form_of_linearIndependent (x := fun _ : Unit => x) (LinearIndependent.of_subsingleton () hne) fun _ => 1
  have key : ∀ z ∈ AddSubgroup.closure (Subtype.val '' (b.support : Set (rootSet I hT.isTorus))),
      LatticeReflectionDatum.form (W := WeylGroup k I) y x z = 0 := fun z hz => by
    induction hz using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨i, hi, rfl⟩ := hz
      have h1 := (weylRootDatum I hred hT).coroot_mul_form (y := y) i.2 x
      rw [h i hi, zero_mul] at h1
      linarith
    | zero => simp [LatticeReflectionDatum.form]
    | add z w _ _ hz hw => rw [LatticeReflectionDatum.form_add_right, hz, hw, add_zero]
    | neg z _ hz => rw [← neg_one_zsmul, LatticeReflectionDatum.form_zsmul_right, hz, mul_zero]
  have h1 := LatticeReflectionDatum.form_self_pos (W := WeylGroup k I) (y := y) (x := x) (by rw [hy ()]; positivity)
  rw [key x hx] at h1
  exact lt_irrefl _ h1

theorem posCone_le_closure {x : CharLattice k I} (hx : x ∈ posCone b) :
    x ∈ AddSubgroup.closure (Subtype.val '' (b.support : Set (rootSet I hT.isTorus))) :=
  (AddSubmonoid.closure_le (S := (AddSubgroup.closure (Subtype.val '' (b.support : Set (rootSet I hT.isTorus)))).toAddSubmonoid)).2
    AddSubgroup.subset_closure hx

/-- A multiple of a weight orthogonal to the simple coroots is the restriction of a character of `G`. -/
theorem exists_central {μ : CharLattice k I} (h : ∀ i ∈ b.support, (weylRootDatum I hred hT).coroot i.1 μ = 0) :
    ∃ n : ℕ, 0 < n ∧ HasSimple b (n • μ) := by
  classical
  obtain ⟨W, hW, w, hw, hw0⟩ := exists_wt_vector (hT := hT) μ
  obtain ⟨m, σ, v, hσ, hs, hv0, hv⟩ := exists_simple_of_vector W.toComodule.isRational_rep hw0
  have hvμ : v ∈ wt I σ μ := fun t ht => hv _ _ (hw t ht)
  have : Nontrivial (Fin m → k) := ⟨v, 0, hv0⟩
  obtain ⟨lam, hlam⟩ := exists_isHighest b hσ hs
  -- a basis of weight vectors
  have hint := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_wt hT.isTorus (ρ := σ)) (iSup_wt_eq_top hT.isTorus hσ)
  let e := hint.collectedBasis fun μ => Module.finBasis k (wt I σ μ)
  have : Finite (Σ μ : CharLattice k I, Fin (Module.finrank k (wt I σ μ))) := Module.Finite.finite_basis e
  have := Fintype.ofFinite (Σ μ : CharLattice k I, Fin (Module.finrank k (wt I σ μ)))
  have he : ∀ j, e j ∈ wt I σ j.1 := fun j => hint.collectedBasis_mem _ j
  have hne : Nonempty (Σ μ : CharLattice k I, Fin (Module.finrank k (wt I σ μ))) := e.index_nonempty
  -- the determinant
  let χ : WithConv (A →ₐ[k] k) →* k := LinearMap.det.comp σ
  let B := Pi.basisFun k (Fin m)
  choose F hF using fun i j => hσ (B.coord i) (B j)
  have hχF : ∀ g, χ g = g.ofConv (Matrix.of F).det := fun g => by
    change LinearMap.det (σ g) = _
    rw [← LinearMap.det_toMatrix B, AlgHom.map_det]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply]; exact hF i j g
  have hχT : ∀ t (ht : ∀ a ∈ I, t.ofConv a = 0), χ t =
      torusPtChar I t ht (Multiplicative.ofAdd (∑ j : (Σ μ : CharLattice k I, Fin (Module.finrank k (wt I σ μ))), j.1)) := fun t ht => by
    change LinearMap.det (σ t) = _
    have h1 : LinearMap.toMatrix e e (σ t) = Matrix.diagonal fun j => torusPtChar I t ht (Multiplicative.ofAdd j.1) := by
      ext i j
      rw [LinearMap.toMatrix_apply, he j t ht, map_smul, smul_apply, Module.Basis.repr_self, Matrix.diagonal_apply, Finsupp.single_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [← LinearMap.det_toMatrix e, h1, Matrix.det_diagonal, ofAdd_sum, map_prod]
  obtain ⟨h1, h2⟩ := hasSimple_of_char (b := b) χ _ hχF hχT
  refine ⟨Fintype.card (Σ μ : CharLattice k I, Fin (Module.finrank k (wt I σ μ))), Fintype.card_pos, ?_⟩
  suffices h3 : (∑ j : (Σ μ : CharLattice k I, Fin (Module.finrank k (wt I σ μ))), j.1) -
      Fintype.card (Σ μ : CharLattice k I, Fin (Module.finrank k (wt I σ μ))) • μ = 0 by
    rwa [← sub_eq_zero.1 h3]
  refine eq_zero_of_orthogonal (b := b) ?_ fun i hi => by rw [map_sub, map_nsmul, h2 i.1 i.2, h i hi, smul_zero, sub_zero]
  rw [← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_sub_distrib]
  refine AddSubgroup.sum_mem _ fun j _ => ?_
  have h4 := posCone_le_closure (hlam.sub_mem μ ((Submodule.ne_bot_iff _).2 ⟨v, hvμ, hv0⟩))
  have h5 := posCone_le_closure (hlam.sub_mem j.1 ((Submodule.ne_bot_iff _).2 ⟨e j, he j, e.ne_zero j⟩))
  have h6 := AddSubgroup.sub_mem _ h4 h5
  rwa [sub_sub_sub_cancel_left] at h6

/-- **A positive multiple of every dominant weight is a highest weight.** -/
theorem exists_nsmul_hasSimple {lam : CharLattice k I} (h : Dominant b lam) : ∃ n : ℕ, 0 < n ∧ HasSimple b (n • lam) := by
  classical
  choose χ h1 h2 h3 using fun i : b.support => exists_fundamental (b := b) i.2
  let P := weylRootDatum I hred hT
  let d : b.support → ℤ := fun i => P.coroot i.1.1 (χ i)
  let n : ℤ := ∏ i, d i
  have hn : 0 < n := Finset.prod_pos fun i _ => h3 i
  let a : b.support → ℤ := fun i => P.coroot i.1.1 lam * ∏ j ∈ Finset.univ.erase i, d j
  have ha : ∀ i, 0 ≤ a i := fun i => mul_nonneg (h i.1 i.2) (Finset.prod_nonneg fun j _ => (h3 j).le)
  let μ := n • lam - ∑ i, a i • χ i
  have hμ : ∀ i ∈ b.support, P.coroot i.1 μ = 0 := fun i hi => by
    have h4 : ∑ j, P.coroot i.1 (a j • χ j) = a ⟨i, hi⟩ * d ⟨i, hi⟩ := by
      rw [Finset.sum_eq_single ⟨i, hi⟩ (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ _) h), map_zsmul, smul_eq_mul]
      rw [map_zsmul, h2 j i hi (fun h => hj (Subtype.ext h.symm)), smul_zero]
    have h5 : d ⟨i, hi⟩ * ∏ j ∈ Finset.univ.erase ⟨i, hi⟩, d j = n := Finset.mul_prod_erase _ d (Finset.mem_univ _)
    rw [map_sub, map_sum, h4, map_zsmul, smul_eq_mul, ← h5]
    change _ - P.coroot i.1 lam * _ * _ = 0
    ring
  obtain ⟨m, hm, h4⟩ := exists_central hμ
  refine ⟨m * n.toNat, Nat.mul_pos hm (by omega), ?_⟩
  have h5 : (m * n.toNat) • lam = m • μ + ∑ i, (m * (a i).toNat) • χ i := by
    have h6 : ∀ (z : ℤ) (x : CharLattice k I), 0 ≤ z → z.toNat • x = z • x := fun z x hz => by
      rw [← natCast_zsmul, Int.toNat_of_nonneg hz]
    simp only [mul_nsmul', h6 _ _ hn.le, h6 _ _ (ha _)]
    rw [← Finset.smul_sum, ← smul_add, sub_add_cancel]
  rw [h5]
  exact h4.add (HasSimple.sum _ fun i _ => (h1 i).nsmul _)

end GroupScheme
end AlgebraicGeometry
