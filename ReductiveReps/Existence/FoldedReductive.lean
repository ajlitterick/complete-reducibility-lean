/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.Existence.FoldedElements
import ReductiveReps.Existence.FixedReductive
import AlgGroups.Structure.FixedPoints.FixedRadical
import ReductiveReps.Isomorphism.IsogenyData

/-!
# The fixed points of a diagram automorphism are reductive

Let `σ` be a diagram automorphism of the simply connected group `G`, such that distinct simple roots in an orbit are orthogonal, and `H = (G^σ)°`. There is no assumption
on the characteristic.

* `IsFold.foldX_mem`, `foldY_mem`, `foldN_mem`: the fixed root elements, and the products of the `n_α` over an orbit, lie in `H`.
* `IsFold.exists_orbitCochar`: the sum of the simple coroots in an orbit is a cocharacter of `H`.
* `exists_regular_fixedCochar`: `T` has a regular dominant cocharacter fixed by `σ`.
* `IsFold.isReductive`: `H` is reductive.
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct ReflectionParabolic

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]
  {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {b : (reductiveRootDatum I hred hT).Base}

omit [IsAlgClosed k] in
/-- There is a non-zero element of an infinite field whose square is not `1`. -/
theorem exists_sq_ne_one [Infinite k] : ∃ s : kˣ, (s : k) ^ 2 ≠ 1 := by
  classical
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset ({0, 1, -1} : Finset k)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
  exact ⟨Units.mk0 s hs.1, fun h => by
    rcases mul_self_eq_one_iff.1 ((sq s).symm.trans h) with h | h
    · exact hs.2.1 h
    · exact hs.2.2 h⟩

/-- A one-parameter group of fixed points which is scaled by an element of `(G^σ)°` lies in `(G^σ)°`. -/
theorem killsIdeal_fixedIdentity_of_scaled {k : Type u} [Field k] [IsAlgClosed k]
    {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
    (σ : A →ₐc[k] A) (u : k → WithConv (A →ₐ[k] k)) (hu : ∀ r s, u (r + s) = u r * u s)
    (hf : ∀ r, pointsPullHom σ k (u r) = u r) {t : WithConv (A →ₐ[k] k)} (ht : KillsIdeal k A (fixedIdentityIdeal σ) t) {z : k} (hz : z ≠ 1)
    (hconj : ∀ r, t * u r * t⁻¹ = u (z * r)) (r : k) : KillsIdeal k A (fixedIdentityIdeal σ) (u r) := by
  have hz' : z - 1 ≠ 0 := sub_ne_zero.2 hz
  set r' := (z - 1)⁻¹ * r with hr'
  have h1 : u r = t * (u r' * t⁻¹ * (u r')⁻¹) := by
    have h2 : u (z * r') = u r * u r' := by rw [← hu]; congr 1; rw [hr']; field_simp; ring
    rw [← mul_assoc, ← mul_assoc, hconj, h2, mul_inv_cancel_right]
  have h3 : KillsIdeal k A (fixedIdentityIdeal σ) t⁻¹ := by
    rw [← mem_killSubgroup_iff] at ht ⊢; exact inv_mem ht
  have h4 := killsIdeal_fixedIdentityIdeal_conj σ (u r') (hf r') h3
  rw [h1]
  rw [← mem_killSubgroup_iff] at ht h4 ⊢
  exact mul_mem ht h4

/-- In a semisimple group a cocharacter is determined by its values on the simple roots. -/
theorem cochar_ext_simple (hss : IsSemisimpleGroup I hred hT) {y y' : CocharLattice k I} (h : ∀ i : b.support, y i.1.1 = y' i.1.1) : y = y' := by
  have h1 : ∀ μ ∈ posCone b, y μ = y' μ := fun μ hμ => by
    induction hμ using AddSubmonoid.closure_induction with
    | mem x hx => obtain ⟨i, hi, rfl⟩ := hx; exact h ⟨i, hi⟩
    | zero => simp
    | add x z _ _ hx hz => rw [map_add, map_add, hx, hz]
  have h2 : ∀ α ∈ rootSet I hT.isTorus, y α = y' α := fun α hα => by
    rcases isPos_or_neg (b := b) ⟨α, hα⟩ with h3 | h3
    · exact h1 _ (mem_posCone_of_isPos h3)
    · have h4 := h1 _ (mem_posCone_of_isPos h3)
      rw [map_neg, map_neg] at h4; exact neg_injective h4
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨n, hn, hx⟩ := hss.exists_smul_mem_rootSpan x
  have h3 : y (n • x) = y' (n • x) := by
    generalize n • x = z at hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact h2 x hx
    | zero => simp
    | add x z _ _ hx hz => rw [map_add, map_add, hx, hz]
    | smul a x _ hx => rw [map_zsmul, map_zsmul, hx]
  rw [map_zsmul, map_zsmul] at h3
  exact smul_right_injective ℤ hn h3

/-- **A regular dominant cocharacter fixed by `D`.** -/
theorem exists_regular_fixedCochar (hss : IsSemisimpleGroup I hred hT) (D : BaseIso b b) :
    ∃ (c : Cocharacter k (Spec[k] A)) (hc : CocharFactorsThrough I c), PosOn b (cocharLatticeOf I c hc) ∧
      ∀ χ, cocharLatticeOf I c hc (D.ψ χ) = cocharLatticeOf I c hc χ := by
  have := free_charLattice I hT.isTorus
  have := moduleFinite_charLattice I hT.isTorus
  obtain ⟨N, y, hN, hy⟩ := exists_form_of_linearIndependent (x := fun i : b.support => i.1.1) b.linearIndepOn_root fun _ => 1
  obtain ⟨c, hc, h⟩ := exists_cocharLatticeOf_eq I hT.isTorus y
  refine ⟨c, hc, fun i hi => ?_, fun χ => ?_⟩
  · rw [h, hy ⟨i, hi⟩]; simpa using hN
  · rw [h]
    exact DFunLike.congr_fun (cochar_ext_simple (b := b) hss (y := y.comp D.ψ.toAddMonoidHom) (y' := y) fun i => by
      change y (D.ψ i.1.1) = _
      rw [D.root, hy, hy]) χ

namespace IsFold

variable {D : BaseIso b b} {κ : Type*} [DecidableEq κ] {q : b.support → κ} (hq : IsFold D q) (P : Pinning b) {σ : A →ₐc[k] A} (hσ : IsGraphAut P D σ)
include hq hσ

omit P hσ in
/-- The sum of the simple coroots in an orbit is fixed by `D`. -/
theorem sum_coroot_ψ (c : κ) (χ : CharLattice k I) : ∑ i ∈ Finset.univ.filter (fun i => q i = c), (weylRootDatum I hred hT).coroot i.1.1 (D.ψ χ) =
    ∑ i ∈ Finset.univ.filter (fun i => q i = c), (weylRootDatum I hred hT).coroot i.1.1 χ := by
  symm
  refine Finset.sum_bij (fun i _ => D.e i) (fun i hi => ?_) (fun i _ j _ h => D.e.injective h) (fun j hj => ?_) fun i _ => (D.coroot i χ).symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; rw [hq.q_e, hi]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨D.e.symm j, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [← hq.q_e, Equiv.apply_symm_apply, hj], D.e.apply_symm_apply j⟩

/-- **The sum of the simple coroots in an orbit** as a cocharacter of `(G^σ)°`. -/
theorem exists_orbitCochar (c : κ) : ∃ (y : Cocharacter k (Spec[k] A)) (hy : CocharFactorsThrough I y),
    CocharFactorsThrough (fixedIdentityIdeal σ) y ∧ (∀ s, pointsPullHom σ k (cocharEval (k := k) y s) = cocharEval (k := k) y s) ∧
    (∀ χ, cocharLatticeOf I y hy χ = ∑ i ∈ Finset.univ.filter (fun i => q i = c), (weylRootDatum I hred hT).coroot i.1.1 χ) ∧
    ∀ i, q i = c → cocharLatticeOf I y hy i.1.1 = 2 := by
  classical
  obtain ⟨y, hy, h⟩ := exists_cocharLatticeOf_eq I hT.isTorus (∑ i ∈ Finset.univ.filter (fun i => q i = c), (weylRootDatum I hred hT).coroot i.1.1)
  have h1 : ∀ χ, cocharLatticeOf I y hy χ = ∑ i ∈ Finset.univ.filter (fun i => q i = c), (weylRootDatum I hred hT).coroot i.1.1 χ := fun χ => by
    rw [h]; exact AddMonoidHom.finsetSum_apply _ _ _
  have h2 := hσ.cocharEval_fixed hy fun χ => by rw [h1, h1, hq.sum_coroot_ψ]
  refine ⟨y, hy, cocharFactorsThrough_fixedIdentityIdeal σ y h2, h2, h1, fun i hi => ?_⟩
  rw [h1, Finset.sum_eq_single i, (weylRootDatum_s_smul I hred hT i.1.2).1]
  · exact fun j hj hji => hq.orth i j (hi.trans (Finset.mem_filter.1 hj).2.symm) hji.symm
  · exact fun h => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩) h

theorem foldX_mem (c : κ) (a : k) : KillsIdeal k A (fixedIdentityIdeal σ) (hq.foldX P c fun _ => a) := by
  obtain ⟨y, hy, hyJ, -, -, h2⟩ := hq.exists_orbitCochar P hσ c
  obtain ⟨s, hs⟩ := exists_sq_ne_one (k := k)
  refine killsIdeal_fixedIdentity_of_scaled σ (fun a => hq.foldX P c fun _ => a) (fun r s => hq.foldX_add P c _ _) (fun r => hq.foldX_fixed P hσ c r)
    ((cocharFactorsThrough_iff_forall_cocharEval _ y).1 hyJ s) hs (fun r => ?_) a
  rw [hq.conj_foldX P c _ (cocharEval_kills I y hy s)]
  refine orbitProd_congr _ _ fun i hi => ?_
  beta_reduce
  rw [torusPtChar_cocharEval I y hy, h2 i hi]; norm_cast

theorem foldY_mem (c : κ) (a : k) : KillsIdeal k A (fixedIdentityIdeal σ) (hq.foldY P c fun _ => a) := by
  obtain ⟨y, hy, hyJ, -, -, h2⟩ := hq.exists_orbitCochar P hσ c
  obtain ⟨s, hs⟩ := exists_sq_ne_one (k := k)
  refine killsIdeal_fixedIdentity_of_scaled σ (fun a => hq.foldY P c fun _ => a) (fun r s => hq.foldY_add P c _ _) (fun r => hq.foldY_fixed P hσ c r)
    ((cocharFactorsThrough_iff_forall_cocharEval _ y).1 hyJ s) (z := ((s : k) ^ 2)⁻¹) (by rwa [ne_eq, inv_eq_one]) (fun r => ?_) a
  rw [hq.conj_foldY P c _ (cocharEval_kills I y hy s)]
  refine orbitProd_congr _ _ fun i hi => ?_
  beta_reduce
  rw [torusPtChar_cocharEval I y hy, h2 i hi]; norm_cast

theorem foldN_mem (c : κ) : KillsIdeal k A (fixedIdentityIdeal σ) (hq.foldN P c).1 := by
  have h1 := hq.foldX_mem P hσ c 1
  have h2 := hq.foldY_mem P hσ c (-1)
  rw [hq.foldN_eq]
  rw [← mem_killSubgroup_iff] at h1 h2 ⊢
  exact mul_mem (mul_mem h1 h2) h1

omit hq hσ [DecidableEq κ] [IsDomain A] [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] in
/-- The torus lies in `P_G(d)` for a cocharacter `d` of `T`. -/
theorem torus_mem_parSubgroup (hT : IsMaxTorusIdeal k A I) {d : Cocharacter k (Spec[k] A)} (hd : CocharFactorsThrough I d) {t : WithConv (A →ₐ[k] k)}
    (ht : KillsIdeal k A I t) : t ∈ parSubgroup k k d :=
  (killsIdeal_parabolic_iff k _).1 fun _ ha =>
    ht _ (dynamicLeviIdeal_le_of_cocharFactorsThrough hT.toIsTorusIdeal hd (dynamicParabolicIdeal_le_dynamicLeviIdeal k A d ha))

/-- **The fixed points of a diagram automorphism**: `(G^σ)°` is reductive, in every characteristic. -/
theorem isReductive (hss : IsSemisimpleGroup I hred hT) : IsReductive k (Spec[k] (A ⧸ fixedIdentityIdeal σ)) := by
  obtain ⟨c, hc, hpos, hD⟩ := exists_regular_fixedCochar hss D
  obtain ⟨s, hs⟩ := exists_sq_ne_one (k := k)
  have hroot : ∀ (z : ℤ) (y : CocharLattice k I), (∀ i : b.support, 0 ≤ z * y i.1.1) → ∀ μ ∈ posCone b, 0 ≤ z * y μ := fun z y hy μ hμ => by
    induction hμ using AddSubmonoid.closure_induction with
    | mem x hx => obtain ⟨i, hi, rfl⟩ := hx; exact hy ⟨i, hi⟩
    | zero => simp
    | add x z _ _ hx hz => rw [map_add, mul_add]; exact add_nonneg hx hz
  refine isReductive_fixedIdentity_of_regular hred hT σ c hc hpos.isRegularCochar (hσ.cocharEval_fixed hc hD) (fun d hd h α hα h0 => ?_)
    fun d hd h α hα h0 => ?_
  · have h1 : ∀ i : b.support, 0 ≤ cocharLatticeOf I d hd i.1.1 := fun i => by
      by_contra hneg
      have h2 := h _ (hq.foldX_mem P hσ (q i) 1) (orbitProd_mem _ _ fun j _ => rootPt_mem_parSubgroup_of_pos I hred hT j.1.2 hc (hpos _ j.2) _)
      have h3 := torus_mem_parSubgroup hT hd (cocharEval_kills I (P.γ i) (P.hγ i) s)
      have h4 := mul_mem (mul_mem (mul_mem h3 h2) (inv_mem h3)) (inv_mem h2)
      rw [hq.commutator_foldX P rfl] at h4
      exact rootPt_notMem_parSubgroup_of_neg I hred hT i.1.2 hd (not_le.1 hneg) (sub_ne_zero.2 hs) h4
    rcases isPos_or_neg (b := b) ⟨α, hα⟩ with h2 | h2
    · simpa using hroot 1 _ (by simpa using h1) _ (mem_posCone_of_isPos h2)
    · have h3 := hpos.pos_of_isPos h2
      change 0 < cocharLatticeOf I c hc (-α) at h3
      rw [map_neg] at h3; omega
  · have h1 : ∀ i : b.support, cocharLatticeOf I d hd i.1.1 ≤ 0 := fun i => by
      by_contra hneg
      have h2 := h _ (hq.foldY_mem P hσ (q i) 1) (orbitProd_mem _ _ fun j _ =>
        rootPt_mem_parSubgroup_of_pos I hred hT (neg_mem_rootSet I hred hT j.1.2) hc.neg (by
          rw [cocharLatticeOf_neg I c hc]; change 0 < -(cocharLatticeOf I c hc (-j.1.1)); rw [map_neg, neg_neg]; exact hpos _ j.2) _)
      have h3 := torus_mem_parSubgroup hT hd (cocharEval_kills I (P.γ i) (P.hγ i) s)
      have h4 := mul_mem (mul_mem (mul_mem h3 h2) (inv_mem h3)) (inv_mem h2)
      rw [hq.commutator_foldY P rfl] at h4
      exact rootPt_notMem_parSubgroup_of_neg I hred hT (neg_mem_rootSet I hred hT i.1.2) hd (by rw [map_neg]; omega)
        (mul_ne_zero (P.c_ne i) (sub_ne_zero.2 (by rwa [ne_eq, inv_eq_one]))) h4
    rcases isPos_or_neg (b := b) ⟨α, hα⟩ with h2 | h2
    · have h3 := hpos.pos_of_isPos h2
      change 0 < cocharLatticeOf I c hc α at h3; omega
    · have h3 := hroot (-1) _ (by simpa using h1) _ (mem_posCone_of_isPos h2)
      simpa using h3

end IsFold

end GroupScheme
end AlgebraicGeometry
