/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.Existence.FixedTorus
import ReductiveReps.HighestWeight.Casimir
import AlgGroups.Structure.RootDatum.CorootOfRoots
import AlgGroups.RootData.CartanSubmatrix

/-!
# The root datum of the fixed points of a diagram automorphism

Let `σ` be a diagram automorphism of the simply connected group `G`, such that distinct simple roots in an orbit are orthogonal, and `H = (G^σ)°`, a reductive group
with maximal torus `S = T ∩ H`. Let `res : X(T) → X(S)` be the restriction of characters. No assumption is made on the
characteristic. The type of `H` is determined in `ReductiveReps.Existence.Folding`.

* `IsFold.res_eq`: the simple roots in an orbit have the same restriction to `S`.
* `IsFold.exists_orbitForm`: the sum of the simple coroots in an orbit gives an element of `Y(S)`.
* `IsFold.reflection_mem`: the reflection in the restriction of a simple root, with this element as coroot, stabilises the roots of `H`.
* `IsFold.res_mem_rootSet`: the restrictions of the simple roots are roots of `H`.
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct ReflectionParabolic

namespace AlgebraicGeometry
namespace GroupScheme


variable {k : Type u} [Field k] [IsAlgClosed k]
  {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {b : (reductiveRootDatum I hred hT).Base}

set_option maxHeartbeats 1000000 in
/-- A positive combination of pairwise orthogonal simple roots which is a root is one of them. -/
theorem eq_simple_of_orthogonal {δ : CharLattice k I} (hδ : δ ∈ rootSet I hT.isTorus) (n : b.support → ℤ) (hn : ∀ i, 0 ≤ n i) (he : δ = ∑ i, n i • i.1.1)
    (ho : ∀ i j, n i ≠ 0 → n j ≠ 0 → i ≠ j → (weylRootDatum I hred hT).coroot j.1.1 i.1.1 = 0) : ∃ i, n i ≠ 0 ∧ δ = i.1.1 := by
  classical
  have := free_charLattice I hT.isTorus
  have := moduleFinite_charLattice I hT.isTorus
  obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
    by_contra h
    push Not at h
    exact hδ.1 (by rw [he]; exact Finset.sum_eq_zero fun i _ => by rw [h, zero_smul])
  have key : ∀ j : b.support, ∃ (N : ℕ) (y : CocharLattice k I), 0 < N ∧ ∀ l : b.support, y l.1.1 = if l = j then (N : ℤ) else 0 := fun j => by
    obtain ⟨N, y, hN, hy⟩ := exists_form_of_linearIndependent (x := fun i : b.support => i.1.1) b.linearIndepOn_root fun l => if l = j then 1 else 0
    exact ⟨N, y, hN, fun l => by rw [hy l]; split <;> simp⟩
  have hcone : ∀ (N : ℕ) (y : CocharLattice k I) (j : b.support), (∀ l : b.support, y l.1.1 = if l = j then (N : ℤ) else 0) → ∀ μ ∈ posCone b, 0 ≤ y μ :=
    fun N y j hy μ hμ => by
      induction hμ using AddSubmonoid.closure_induction with
      | mem x hx => obtain ⟨l, hl, rfl⟩ := hx; rw [hy ⟨l, hl⟩]; split <;> simp
      | zero => simp
      | add x z _ _ hx hz => rw [map_add]; exact add_nonneg hx hz
  have hyδ : ∀ (N : ℕ) (y : CocharLattice k I) (j : b.support), (∀ l : b.support, y l.1.1 = if l = j then (N : ℤ) else 0) → y δ = n j * N :=
    fun N y j hy => by
      rw [he, map_sum, Finset.sum_eq_single j]
      · rw [map_zsmul, hy, ite_eq_left rfl, smul_eq_mul]
      · intro l _ hl; rw [map_zsmul, hy, ite_eq_right hl, smul_zero]
      · exact fun h => absurd (Finset.mem_univ j) h
  have hcor : (weylRootDatum I hred hT).coroot i.1.1 δ = 2 * n i := by
    rw [he, map_sum, Finset.sum_eq_single i]
    · rw [map_zsmul, (weylRootDatum_s_smul I hred hT i.1.2).1, smul_eq_mul, mul_comm]
    · intro l _ hl
      rw [map_zsmul]
      by_cases h : n l = 0
      · rw [h, zero_smul]
      · rw [ho l i h hi hl, smul_zero]
    · exact fun h => absurd (Finset.mem_univ i) h
  have hs := smul_mem_rootSet I hT.isTorus ((weylRootDatum I hred hT).s i.1.1) hδ
  rw [(weylRootDatum_s_smul I hred hT i.1.2).2, hcor] at hs
  have hni : 0 < n i := lt_of_le_of_ne (hn i) (Ne.symm hi)
  have h0 : ∀ j, j ≠ i → n j = 0 := fun j hj => by
    obtain ⟨N, y, hN, hy⟩ := key i
    obtain ⟨N', y', hN', hy'⟩ := key j
    have hN1 : (0 : ℤ) < N := by exact_mod_cast hN
    have hN1' : (0 : ℤ) < N' := by exact_mod_cast hN'
    rcases isPos_or_neg (b := b) ⟨_, hs⟩ with h | h
    · have h1 := hcone N y i hy _ (mem_posCone_of_isPos h)
      rw [map_sub, hyδ N y i hy, map_zsmul, hy, ite_eq_left rfl, smul_eq_mul] at h1
      nlinarith [mul_pos hni hN1]
    · have h1 := hcone N' y' j hy' _ (mem_posCone_of_isPos h)
      rw [map_neg, map_sub, hyδ N' y' j hy', map_zsmul, hy', ite_eq_right hj.symm, smul_zero, sub_zero] at h1
      by_contra hne
      have := lt_of_le_of_ne (hn j) (Ne.symm hne)
      nlinarith [mul_pos this hN1']
  have h1 : δ = n i • i.1.1 := by
    rw [he, Finset.sum_eq_single i]
    · intro l _ hl; rw [h0 l hl, zero_smul]
    · exact fun h => absurd (Finset.mem_univ i) h
  refine ⟨i, hi, ?_⟩
  rcases eq_or_eq_neg_of_mem_rootSet_of_zsmul_eq' I hred hT i.1.2 hδ one_ne_zero (by rw [one_smul]; exact h1) with h | h
  · exact h
  · exfalso
    obtain ⟨N, y, hN, hy⟩ := key i
    have h2 := hyδ N y i hy
    rw [h, map_neg, hy, ite_eq_left rfl] at h2
    have hN1 : (0 : ℤ) < N := by exact_mod_cast hN
    nlinarith [mul_pos hni hN1]

/-- Integral non-negative coordinates of the elements of the positive cone. -/
theorem exists_nonneg_of_mem_posCone {μ : CharLattice k I} (hμ : μ ∈ posCone b) : ∃ n : b.support → ℤ, (∀ i, 0 ≤ n i) ∧ μ = ∑ i, n i • i.1.1 := by
  classical
  induction hμ using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    refine ⟨fun j => if j = ⟨i, hi⟩ then 1 else 0, fun j => by dsimp only; split <;> simp, ?_⟩
    rw [Finset.sum_eq_single ⟨i, hi⟩]
    · beta_reduce; rw [ite_eq_left rfl, one_smul]
    · intro j _ hj; beta_reduce; rw [ite_eq_right hj, zero_smul]
    · exact fun h => absurd (Finset.mem_univ _) h
  | zero => exact ⟨0, fun _ => le_rfl, by simp⟩
  | add x z _ _ hx hz =>
    obtain ⟨n, hn, rfl⟩ := hx
    obtain ⟨m, hm, rfl⟩ := hz
    exact ⟨n + m, fun i => add_nonneg (hn i) (hm i), by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => (add_smul _ _ _).symm⟩

namespace IsFold

variable {D : BaseIso b b} {κ : Type*} [DecidableEq κ] {q : b.support → κ} (hq : IsFold D q) (P : Pinning b) {σ : A →ₐc[k] A} (hσ : IsGraphAut P D σ)
  {I' : Ideal (A ⧸ fixedIdentityIdeal σ)} [I'.IsHopfIdeal k] [IsDomain ((A ⧸ fixedIdentityIdeal σ) ⧸ I')]
  (hle : I ≤ I'.comap (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdentityIdeal σ)))
  (hredH : IsReductive k (Spec[k] (A ⧸ fixedIdentityIdeal σ))) (hT' : IsMaxTorusIdeal k (A ⧸ fixedIdentityIdeal σ) I')
  (hS : ∀ h, KillsIdeal k (A ⧸ fixedIdentityIdeal σ) I' h ↔ KillsIdeal k A I (kPointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdentityIdeal σ)) h))

/-- Restriction of characters from `T` to `S = T ∩ H`. -/
noncomputable abbrev fixedRes : CharLattice k I →+ CharLattice k I' := charLatticeRes (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdentityIdeal σ)) I I' hle

omit [IsDomain ((A ⧸ fixedIdentityIdeal σ) ⧸ I')] in
include hσ hT' in
theorem res_ψ (χ : CharLattice k I) : fixedRes hle (D.ψ χ) = fixedRes hle χ := by
  refine char_ext hT'.isTorus fun t ht => ?_
  have h1 : ∀ a ∈ I, (kPointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdentityIdeal σ)) t).ofConv a = 0 := fun a ha => ht _ (hle ha)
  rw [torusPtChar_res hle t ht h1, torusPtChar_res hle t ht h1]
  exact hσ.torusPtChar_of_fixed h1 (pointsPullHom_eq_of_killsIdeal_fixedIdentityIdeal σ (killsIdeal_kPointsPullHom_mk _ t)) χ

omit [IsDomain ((A ⧸ fixedIdentityIdeal σ) ⧸ I')] [DecidableEq κ] in
include hq hσ hT' in
theorem res_eq {i j : b.support} (h : q i = q j) : fixedRes hle i.1.1 = fixedRes hle j.1.1 := by
  obtain ⟨n, rfl⟩ := hq.trans i j h
  clear h
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ← ih, ← D.root, res_ψ P hσ hle hT']

set_option maxHeartbeats 1000000 in
omit [IsDomain ((A ⧸ fixedIdentityIdeal σ) ⧸ I')] in
include hq hσ hS in
/-- The sum of the simple coroots in an orbit as an element of `Y(S)`. -/
theorem exists_orbitForm (c : κ) : ∃ y : CocharLattice k I', ∀ χ, y (fixedRes hle χ) =
    ∑ i ∈ Finset.univ.filter (fun i => q i = c), (weylRootDatum I hred hT).coroot i.1.1 χ := by
  obtain ⟨y, hy, hyJ, -, h1, -⟩ := hq.exists_orbitCochar P hσ c
  obtain ⟨τ, hev⟩ : ∃ τ : Cocharacter k (Spec[k] (A ⧸ fixedIdentityIdeal σ)),
      ∀ s, kPointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdentityIdeal σ)) (cocharEval (k := k) τ s) = cocharEval (k := k) y s :=
    ⟨_, pointsPullHom_cocharEval_cocharRestrict _ y hyJ⟩
  have h2 : CocharFactorsThrough I' τ := (cocharFactorsThrough_iff_forall_cocharEval _ _).2 fun s => by
    rw [hS, hev]; exact cocharEval_kills I y hy s
  refine ⟨cocharLatticeOf I' τ h2, fun χ => ?_⟩
  rw [← h1]
  exact cocharLatticeOf_eq_of_eval hle hy h2 hev χ

set_option maxHeartbeats 1000000 in
include hq hσ hS in
/-- The reflection in an orbit stabilises the roots of `H`. -/
theorem reflection_mem {i : b.support} {y : CocharLattice k I'}
    (hy : ∀ χ, y (fixedRes hle χ) = ∑ j ∈ Finset.univ.filter (fun j => q j = q i), (weylRootDatum I hred hT).coroot j.1.1 χ)
    {x : CharLattice k I'} (hx : x ∈ rootSet I' hT'.isTorus) : x - y x • fixedRes hle i.1.1 ∈ rootSet I' hT'.isTorus := by
  set π := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdentityIdeal σ)) with hπ
  obtain ⟨m, hm⟩ := exists_kPointsPullHom_mk_eq (fixedIdentityIdeal σ) (hq.foldN_mem P hσ (q i))
  have hnN := (mem_normaliserPoints_iff I _).1 (hq.foldN P (q i)).2
  have hmN : m ∈ normaliserPoints k I' := (mem_normaliserPoints_iff I' m).2 fun h hh => by
    rw [hS] at hh
    obtain ⟨h1, h2⟩ := hnN _ hh
    rw [hS, hS, map_mul, map_mul, map_mul, map_mul, map_inv, hm]
    exact ⟨h1, h2⟩
  let mN : normaliserPoints k I' := ⟨m, hmN⟩
  have key : ∀ χ, (QuotientGroup.mk mN : WeylGroup k I') • fixedRes hle χ =
      fixedRes hle ((QuotientGroup.mk (hq.foldN P (q i)) : WeylGroup k I) • χ) := fun χ => by
    refine char_ext hT'.isTorus fun t ht => ?_
    have ht1 : KillsIdeal k A I (π t) := (hS t).1 ht
    have ht2 : KillsIdeal k (A ⧸ fixedIdentityIdeal σ) I' (m⁻¹ * t * m) := ((mem_normaliserPoints_iff I' m).1 hmN t ht).2
    have ht3 : KillsIdeal k A I ((hq.foldN P (q i)).1⁻¹ * π t * (hq.foldN P (q i)).1) := (hnN _ ht1).2
    have he : π (m⁻¹ * t * m) = (hq.foldN P (q i)).1⁻¹ * π t * (hq.foldN P (q i)).1 := by rw [map_mul, map_mul, map_inv, hm]
    rw [torusPtChar_weyl_smul mN _ t ht ht2, torusPtChar_res hle _ ht2 (by rw [← hπ, he]; exact ht3), torusPtChar_res hle t ht ht1,
      torusPtChar_weyl_smul (hq.foldN P (q i)) χ _ ht1 ht3]
    simp only [← hπ, he]
  obtain ⟨χ, rfl⟩ := charLatticeRes_surjective Ideal.Quotient.mk_surjective hle hT.isTorus hT'.isTorus x
  have h1 := smul_mem_rootSet I' hT'.isTorus (QuotientGroup.mk mN : WeylGroup k I') hx
  rw [key, hq.foldN_smul, map_sub, map_sum] at h1
  convert h1 using 2
  rw [hy, Finset.sum_smul]
  exact Finset.sum_congr rfl fun j hj => by rw [map_zsmul, hq.res_eq P hσ hle hT' (Finset.mem_filter.1 hj).2]

set_option maxHeartbeats 1000000 in
include hq hσ hS hredH in
/-- **The restrictions of the simple roots are roots of `H`**, if there is a cocharacter of `S` vanishing on the given one and positive on the others. -/
theorem res_mem_rootSet {i : b.support} (ν : CocharLattice k I') (h0 : ν (fixedRes hle i.1.1) = 0) (hν : ∀ j, q j ≠ q i → 0 < ν (fixedRes hle j.1.1)) :
    fixedRes hle i.1.1 ∈ rootSet I' hT'.isTorus := by
  classical
  by_contra hne
  obtain ⟨τ, hτ, hτν⟩ := exists_cocharLatticeOf_eq I' hT'.isTorus ν
  obtain ⟨u, hu⟩ := exists_kPointsPullHom_mk_eq (fixedIdentityIdeal σ) (hq.foldX_mem P hσ (q i) 1)
  -- no root of `H` is killed by `ν`
  have hno : ∀ γ ∈ rootSet I' hT'.isTorus, ν γ ≠ 0 := fun γ hγ hγ0 => by
    obtain ⟨δ, hδ, rfl⟩ := exists_root_res_eq hT.isTorus hT'.isTorus hle hγ
    have hpos : ∀ δ ∈ rootSet I hT.isTorus, δ ∈ posCone b → ν (fixedRes hle δ) = 0 → fixedRes hle δ = fixedRes hle i.1.1 := fun δ hδ hc h1 => by
      obtain ⟨n, hn, he⟩ := exists_nonneg_of_mem_posCone hc
      have h2 : ∀ j, q j ≠ q i → n j = 0 := fun j hj => by
        rw [he, map_sum, map_sum] at h1
        have h3 : ∀ l ∈ Finset.univ, 0 ≤ ν (fixedRes hle (n l • l.1.1)) := fun l _ => by
          rw [map_zsmul, map_zsmul, smul_eq_mul]
          refine mul_nonneg (hn l) ?_
          by_cases hl : q l = q i
          · rw [hq.res_eq P hσ hle hT' hl, h0]
          · exact (hν l hl).le
        have h4 := (Finset.sum_eq_zero_iff_of_nonneg h3).1 h1 j (Finset.mem_univ j)
        rw [map_zsmul, map_zsmul, smul_eq_mul] at h4
        exact (mul_eq_zero.1 h4).resolve_right (hν j hj).ne'
      obtain ⟨j, hj, rfl⟩ := eq_simple_of_orthogonal hδ n hn he fun l j hl hj hlj =>
        hq.orth l j ((not_not.1 fun h => hl (h2 l h)).trans (not_not.1 fun h => hj (h2 j h)).symm) hlj
      exact hq.res_eq P hσ hle hT' (not_not.1 fun h => hj (h2 j h))
    rcases isPos_or_neg (b := b) ⟨δ, hδ⟩ with h | h
    · exact hne (by rw [← hpos δ hδ (mem_posCone_of_isPos h) hγ0]; exact hγ)
    · refine hne ?_
      have h1 := hpos (-δ) (neg_mem_rootSet I hred hT hδ) (mem_posCone_of_isPos h) (by rw [map_neg, map_neg, hγ0, neg_zero])
      rw [← h1, map_neg]
      exact neg_mem_rootSet I' hredH hT' hγ
  -- the fixed root element lies in the torus
  have h1 : u ∈ leviSubgroup k k τ := by
    rw [← killsIdeal_levi_iff, killsIdeal_dynamicLeviIdeal_iff_commute]
    intro s
    refine kPointsPullHom_mk_injective (fixedIdentityIdeal σ) ?_
    have ht : KillsIdeal k A I (kPointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdentityIdeal σ)) (cocharEval (k := k) τ s)) :=
      (hS _).1 (cocharEval_kills I' τ hτ s)
    rw [map_mul, map_mul, hu, ← mul_inv_eq_iff_eq_mul, hq.conj_foldX P _ _ ht]
    refine orbitProd_congr _ _ fun j hj => ?_
    beta_reduce
    rw [← torusPtChar_res hle _ (cocharEval_kills I' τ hτ s) ht, torusPtChar_cocharEval I' τ hτ, hτν]
    change P.x j ((s : k) ^ ν (fixedRes hle j.1.1) * 1) = _
    rw [hq.res_eq P hσ hle hT' hj, h0, zpow_zero, one_mul]
  have h2 : u ∈ killSubgroup (k := k) I' := by
    refine (Subgroup.closure_le _).2 ?_ (leviSubgroup_le_closure I' hredH hT' τ hτ h1)
    rintro g (hg | ⟨γ, hγ, hγ0, -⟩)
    · exact hg
    · exact absurd (hτν ▸ hγ0) (hno γ hγ)
  rw [mem_killSubgroup_iff, hS, hu] at h2
  obtain ⟨s, hs⟩ := exists_sq_ne_one (k := k)
  have h3 := hq.commutator_foldX P (i := i) rfl s
  rw [mul_comm_of_killsIdeal_isTorus I hT.isTorus (cocharEval_kills I (P.γ i) (P.hγ i) s) h2, mul_inv_cancel_right, mul_inv_cancel] at h3
  have h4 : P.x i 0 = 1 := by
    have := P.x_add i 0 0
    rw [add_zero] at this
    exact (mul_eq_left.1 this.symm)
  exact hs (sub_eq_zero.1 (rootPt_injective I hred hT i.1.2 (h3.symm.trans h4.symm)))

end IsFold

end GroupScheme
end AlgebraicGeometry
