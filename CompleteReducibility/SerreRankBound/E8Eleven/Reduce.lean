/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.Bracket.Eleven
import CompleteReducibility.SerreRankBound.E8Eleven.Case

/-!
# From groups of type `E₈` in characteristic `11` to the two cases: the facts

* `exists_case`: if the image of `φ` is not completely reducible then there are values with the properties in `CaseI` or in `CaseII`.
-/

open CategoryTheory AlgebraicGeometry WithConv SL2Poly SL2Restricted SL2Restricted.IsRestricted SL2Ext Module.End
open scoped TensorProduct Classical

universe u

set_option linter.unusedSectionVars false

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1
namespace Eleven

open IntVector Dat IsLabelled LeviProjection SerreBound LinearlyReductiveExtension LevelCohomology LevelModule DiagonalCocharacter
open _root_.AlgebraicGeometry.GroupScheme.SerreRankBound.Graded
open _root_.AlgebraicGeometry.GroupScheme.SerreRankBound.Dominance (exists_dominant)
open SL2Hom (ptHom)

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}

variable {b : (reductiveRootDatum I hred hT).Base} {a : Fin 8 → rootSet I hT.isTorus}

/-- The functional `cw s` is the coefficient at `s`. -/
theorem val_cw (h : IsLabelled b a datE8) (s : Fin 8) (l : List ℤ) : val (fun t => cw hred hT a datE8 s (a t).1) l = l.getD s 0 := by
  rw [val, Finset.sum_eq_single s (fun t _ ht => by rw [cw_simple h validE8, ite_eq_right ht, mul_zero]) (by simp), cw_simple h validE8, ite_eq_left rfl]
  exact mul_one _

theorem zer_getD : ∀ s : Fin 8, (zer 8).getD s 0 = 0 := by decide

variable [CharP k 11] {c γ : Cocharacter k (Spec[k] A)} (hc : CocharFactorsThrough I c) (hγI : CocharFactorsThrough I γ) {φ ψ : A →ₐc[k] SLHopf k (Fin 2)} {i : ℕ}

set_option maxHeartbeats 1000000 in
/-- **The first case.** -/
theorem caseI_of (h : IsLabelled b a datE8) (hss : IsSemisimpleGroup I hred hT) (hγ : ∀ s, ptHom ψ (tor s) = cocharEval (k := k) γ s)
    (hirr : LIrr c (kPointsPullHom (k := k) ψ).range) (hca : ∀ j, 0 ≤ cocharLatticeOf I c hc (a j).1) (hγa : ∀ j, cocharLatticeOf I c hc (a j).1 = 0 → 0 ≤ cocharLatticeOf I γ hγI (a j).1)
    (hpar : ∀ (j : Fin 8) (θ : Cocharacter k (Spec[k] A)) (hθ : CocharFactorsThrough I θ), cocharLatticeOf I θ hθ = cw hred hT a datE8 j → ptHom ψ (upper 1) ∈ parSubgroup k k θ)
    (hφ : ∀ x, kPointsPullHom (k := k) φ x ∈ parSubgroup k k c) (hψ : ∀ x, kPointsPullHom (k := k) ψ x = limitMapPoints c ⟨kPointsPullHom (k := k) φ x, hφ x⟩)
    (hn : ¬ GCR (kPointsPullHom (k := k) φ).range) {n : ℤ} (hn0 : 0 < n) (hlink : HasLink 11 i (mat (adAct ψ)) (lev c n))
    (hdiv : ∀ β ∈ rootSet I hT.isTorus, ((11 ^ i : ℕ) : ℤ) ∣ cocharLatticeOf I γ hγI β) : ∃ X e, CaseI X e := by
  set C := cocharLatticeOf I c hc with hC
  set Γ := cocharLatticeOf I γ hγI with hΓ
  have hq : (0 : ℤ) < (11 ^ i : ℕ) := by positivity
  choose X hX using fun s => hdiv (a s).1 (a s).2
  have hX' : (fun s => Γ (a s).1) = fun s => X s * ((11 ^ i : ℕ) : ℤ) := funext fun s => by rw [hX, mul_comm]
  have hv : ∀ {χ : CharLattice k I}, (χ ≠ 0 → χ ∈ rootSet I hT.isTorus) → val X (vec hred hT a χ) * (11 ^ i : ℕ) = Γ χ := fun {χ} hχ => by
    rw [← val_scaled, ← hX', apply_vec h Γ hχ]
  obtain ⟨β₀, β₁, β₂, h1, h2, h3, h4, h5, h6⟩ := exists_root_chain hc hγI h hss hγ hirr.1 hca hγa hpar hn0 hlink
  have hvr : ∀ β : rootSet I hT.isTorus, val X (vec hred hT a β.1) * (11 ^ i : ℕ) = Γ β.1 := fun β => hv fun _ => β.2
  have hXR : ∀ β ∈ rootSet I hT.isTorus, ((11 ^ i : ℕ) : ℤ) ∣ Γ β → UA ∅ (vec hred hT a β) ∧ val X (vec hred hT a β) * (11 ^ i : ℕ) = Γ β := fun β hβ _ => ⟨UA_empty _, hv fun _ => hβ⟩
  obtain ⟨ι, _, _, σ, w, V, M, hU, hθ⟩ := exists_model (hred := hred) h hss hc hγI hγ hirr.1 i (X := X) (U := fun _ => True) (R := RStep X (fun s => C (a s).1) ∅)
    (fun χ hχ => ⟨fun _ => by
      by_cases h0 : χ = 0
      · rw [h0, map_zero]; exact dvd_zero _
      · exact hdiv χ (hχ h0), fun _ => trivial⟩)
    (fun l _ => by rw [← hΓ, hX', val_scaled])
    (fun β δ hβ hδ _ _ _ h7 h8 => by
      have h9 : Γ (δ - β) = 2 * (11 ^ i : ℕ) := by rw [map_sub, h7]; ring
      rcases closure_split h8 h9 with ⟨g1, g2⟩ | g1
      · refine ⟨_, vec_mem h ⟨_, g1⟩, UA_empty _, (apply_vec h C fun _ => g1).trans g2, ?_, fun s => by rw [← vec_add, add_sub_cancel]⟩
        have := hv (χ := δ - β) fun _ => g1
        rw [h9] at this
        exact mul_right_cancel₀ hq.ne' this
      · have h10 : Small hT C Γ i = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          rintro ν ⟨k1, -, j, k2, k3⟩
          have k4 := Int.le_of_dvd (by rw [k3]; positivity) (hdiv ν k1)
          rw [k3] at k4
          have k5 : 11 ^ (j + 1) ≤ 11 ^ i := Nat.pow_le_pow_right (by norm_num) k2
          rw [pow_succ] at k5
          have k6 : ((11 ^ j * 11 : ℕ) : ℤ) ≤ (11 ^ i : ℕ) := by exact_mod_cast k5
          have k7 : (0 : ℤ) < (11 ^ j : ℕ) := by positivity
          push_cast at k4 k6 k7; linarith
        rw [h10, AddSubmonoid.closure_empty, AddSubmonoid.mem_bot] at g1
        rw [g1, map_zero] at h9; linarith)
  refine ⟨X, fun s => C (a s).1, hca, fun s hs => ?_, ⟨_, vec_mem h β₀, _, vec_mem h β₁, _, vec_mem h β₂, ?_, ?_, h3.map (fun β => Eleven.vec hred hT a β.1) (fun β _ g => ⟨vec_mem h β, g.vec h hXR⟩) 9, fun s => ?_, ?_, ?_⟩, M.facts, fun κ hκ => ?_,
    ⟨i, fun j hj hj' => ?_⟩, fun h0 h0' hXe => ?_⟩
  · have := hγa s hs
    rw [show Γ (a s).1 = _ from hX s] at this
    exact nonneg_of_mul_nonneg_right this hq
  · rw [apply_vec h C fun _ => β₀.2, h1]; exact hn0
  · refine mul_right_cancel₀ hq.ne' ?_
    rw [hvr, h2]
  · rw [vec_getD, vec_getD]; exact h6 s
  · rw [apply_vec h C fun _ => β₁.2, apply_vec h C fun _ => β₂.2, h4]
  · refine mul_right_cancel₀ hq.ne' ?_
    rw [hvr, h5, add_mul, hvr]
  · -- the sum of the values of a fibre
    have h7 := Model.sum_zero (X := X) (L := fun l => True ∧ ∀ s : Fin 8, C (a s).1 ≠ 0 → l.getD s 0 = κ s) (M.sym (L := fun l => ∀ s : Fin 8, C (a s).1 ≠ 0 → l.getD s 0 = κ s)
      (by positivity) (fun _ _ _ => trivial) (fun g t t' ht => ?_) fun h0 => ?_)
    · simpa only [true_and] using h7
    · refine forall_congr' fun s => imp_congr_right fun hs => ?_
      obtain ⟨θ, hθc, hθs⟩ := exists_cocharLatticeOf_eq I hT.isTorus (cw hred hT a datE8 s)
      have h8 := hθ θ hθc (hirr.1.trans (levi_le hc hθc hT fun β hβ h9 => by
        rw [hθs, ← vec_getD (hred := hred) (a := a)]
        rcases sign_Z8 _ (vec_mem (hred := hred) h ⟨β, hβ⟩) with g1 | g1
        · have g2 : ∑ t : Fin 8, (vec hred hT a β).getD t 0 * C (a t).1 = 0 := (apply_vec h C fun _ => hβ).trans h9
          exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun t _ => mul_nonneg (g1 t) (hca t)).1 g2 s (Finset.mem_univ s))).resolve_right hs
        · have g2 : ∑ t : Fin 8, (vec hred hT a β).getD t 0 * C (a t).1 = 0 := (apply_vec h C fun _ => hβ).trans h9
          exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonpos fun t _ => mul_nonpos_of_nonpos_of_nonneg (g1 t) (hca t)).1 g2 s (Finset.mem_univ s))).resolve_right hs)) g t t' ht
      rw [hθs, val_cw h, val_cw h] at h8
      rw [h8]
    · obtain ⟨s, hs, hs'⟩ := hκ
      refine hs' ((h0 s hs).symm.trans ?_)
      exact zer_getD s
  · have h7 := lis_of_levi (p := 11) (by decide) h validE8 hss rootList_E8' rootGen_E8 full_E8 zer_not_mem hc hγI hγ hirr.1 hpar i hj hj'
    rwa [← hΓ, hX'] at h7
  · exact false_of_values_eleven (i := i) h hss hc hγI hγ hpar hφ hψ (hirr.gcr hred) h0 h0' (fun s => by rw [← hΓ, hX, mul_comm, hXe]; rfl) hn

set_option maxHeartbeats 1000000 in
/-- **The second case.** -/
theorem caseII_of (h : IsLabelled b a datE8) (hss : IsSemisimpleGroup I hred hT) (hty : IsOfDynkinType I hred hT .E8) (hγ : ∀ s, ptHom ψ (tor s) = cocharEval (k := k) γ s)
    (hψ : (kPointsPullHom (k := k) ψ).range ≤ leviSubgroup k k c) (hca : ∀ j, 0 ≤ cocharLatticeOf I c hc (a j).1)
    (hγa : ∀ j, cocharLatticeOf I c hc (a j).1 = 0 → 0 ≤ cocharLatticeOf I γ hγI (a j).1)
    (hpar : ∀ (j : Fin 8) (θ : Cocharacter k (Spec[k] A)) (hθ : CocharFactorsThrough I θ), cocharLatticeOf I θ hθ = cw hred hT a datE8 j → ptHom ψ (upper 1) ∈ parSubgroup k k θ)
    {n : ℤ} (hn0 : 0 < n) (hlink : HasLink 11 i (mat (adAct ψ)) (lev c n))
    (hdiv : ¬ ∀ β ∈ rootSet I hT.isTorus, ((11 ^ i : ℕ) : ℤ) ∣ cocharLatticeOf I γ hγI β) : ∃ X e S, CaseII X e S := by
  set C := cocharLatticeOf I c hc with hC
  set Γ := cocharLatticeOf I γ hγI with hΓ
  have hq : (0 : ℤ) < (11 ^ i : ℕ) := by positivity
  obtain ⟨β₀, β₁, β₂, h1, h2, h3, -⟩ := exists_root_chain hc hγI h hss hγ hψ hca hγa hpar hn0 hlink
  -- the new base
  obtain ⟨L, hL⟩ := exists_lambda hss hty Γ i
  obtain ⟨N, hN⟩ := exists_lex C Γ hT
  obtain ⟨N', hN'⟩ := exists_lex L (N • C + Γ) hT
  clear h hca hγa hpar
  obtain ⟨b, a, h, hdom⟩ := rebase hty (N' • L + (N • C + Γ))
  have hLa : ∀ s, 0 ≤ L (a s).1 := fun s => (hN' _ (a s).2 (hdom s)).1
  have hCa : ∀ s, L (a s).1 = 0 → 0 ≤ C (a s).1 := fun s hs => (hN _ (a s).2 ((hN' _ (a s).2 (hdom s)).2 hs)).1
  have hΓa : ∀ s, L (a s).1 = 0 → C (a s).1 = 0 → 0 ≤ Γ (a s).1 := fun s hs => (hN _ (a s).2 ((hN' _ (a s).2 (hdom s)).2 hs)).2
  let S : Finset (Fin 8) := Finset.univ.filter fun s => 0 < L (a s).1
  have hS : ∀ s, s ∉ S ↔ L (a s).1 = 0 := fun s => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; exact ⟨fun h0 => le_antisymm h0 (hLa s), fun h0 => h0.le⟩
  have hSL : ∀ β ∈ rootSet I hT.isTorus, UA S (vec hred hT a β) ↔ L β = 0 := fun β hβ => by
    have g0 : L β = ∑ t : Fin 8, (vec hred hT a β).getD t 0 * L (a t).1 := (apply_vec h L fun _ => hβ).symm
    constructor
    · intro g1
      rw [g0]
      refine Finset.sum_eq_zero fun t _ => ?_
      by_cases ht : t ∈ S
      · rw [g1 t ht, zero_mul]
      · rw [(hS t).1 ht, mul_zero]
    · intro g1 s hs
      rw [g0] at g1
      have hs' : L (a s).1 ≠ 0 := fun h0 => (hS s).2 h0 hs
      rcases sign_Z8 _ (vec_mem (hred := hred) h ⟨β, hβ⟩) with g2 | g2
      · exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun t _ => mul_nonneg (g2 t) (hLa t)).1 g1 s (Finset.mem_univ s))).resolve_right hs'
      · exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonpos fun t _ => mul_nonpos_of_nonpos_of_nonneg (g2 t) (hLa t)).1 g1 s (Finset.mem_univ s))).resolve_right hs'
  have hSd : ∀ β ∈ rootSet I hT.isTorus, UA S (vec hred hT a β) ↔ ((11 ^ i : ℕ) : ℤ) ∣ Γ β := fun β hβ => (hSL β hβ).trans (hL β hβ)
  let X : Fin 8 → ℤ := fun s => if s ∈ S then 0 else Γ (a s).1 / (11 ^ i : ℕ)
  have hXS : ∀ s, s ∉ S → X s * (11 ^ i : ℕ) = Γ (a s).1 := fun s hs => by
    simp only [X, ite_eq_right hs]
    exact Int.ediv_mul_cancel ((hL _ (a s).2).1 ((hS s).1 hs))
  have hXv : ∀ l, UA S l → val (fun s => Γ (a s).1) l = val X l * (11 ^ i : ℕ) := fun l hl => by
    rw [val, val, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : s ∈ S
    · rw [hl s hs, zero_mul, zero_mul, zero_mul]
    · rw [mul_assoc, hXS s hs]
  have hXR : ∀ β ∈ rootSet I hT.isTorus, ((11 ^ i : ℕ) : ℤ) ∣ Γ β → UA S (vec hred hT a β) ∧ val X (vec hred hT a β) * (11 ^ i : ℕ) = Γ β := fun β hβ g =>
    ⟨(hSd β hβ).2 g, by rw [← hXv _ ((hSd β hβ).2 g), apply_vec h Γ fun _ => hβ]⟩
  have hz : UA S (zer 8) := fun s _ => zer_getD s
  obtain ⟨ι, _, _, σ, w, V, M, hU, hθ⟩ := exists_model (hred := hred) h hss hc hγI hγ hψ i (X := X) (U := UA S) (R := LStep (fun s => C (a s).1) S)
    (fun χ hχ => by
      by_cases h0 : χ = 0
      · rw [h0, vec_zero, map_zero]; exact ⟨fun _ => dvd_zero _, fun _ => hz⟩
      · exact hSd χ (hχ h0))
    hXv (fun β δ hβ hδ g1 g2 g3 _ _ => ⟨g1, g2, by rw [apply_vec h C hβ, apply_vec h C hδ, g3]⟩)
  obtain ⟨g1, g2⟩ := hXR β₀.1 β₀.2 (by rw [h2]; exact dvd_mul_left _ _)
  refine ⟨X, fun s => C (a s).1, S, ⟨?_, fun s hs => hCa s ((hS s).1 hs), fun s hs h0 => ?_, fun s hs => ite_eq_left hs, ⟨_, vec_mem h β₀, _, vec_mem h β₁, g1, ?_, ?_, h3.map (fun β => Eleven.vec hred hT a β.1) (fun β _ g => ⟨vec_mem h β, g.vec h hXR⟩) 9⟩, M.facts,
    fun n hn v => ?_⟩⟩
  · rw [← Finset.ne_empty_iff_nonempty]
    intro h0
    exact hdiv fun β hβ => (hSd β hβ).1 (by rw [h0]; exact UA_empty _)
  · have := hΓa s ((hS s).1 hs) h0
    rw [← hXS s hs] at this
    exact nonneg_of_mul_nonneg_left this hq
  · rw [apply_vec h C fun _ => β₀.2, h1]; exact hn0
  · refine mul_right_cancel₀ hq.ne' ?_
    rw [g2, h2]
  · exact M.sym (L := fun l => val (fun s => C (a s).1) l = n) (by positivity) (fun t _ => hU t) (fun g t t' ht => by rw [hθ c hc hψ g t t' ht]) (fun h0 => hn (h0.symm.trans (val_zer _))) v

/-- **The two cases.** -/
theorem exists_case (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I) (hss : IsSemisimpleGroup I hred hT) (hty : IsOfDynkinType I hred hT .E8) (φ : A →ₐc[k] SLHopf k (Fin 2))
    (hn : ¬ GCR (kPointsPullHom (k := k) φ).range) : (∃ X e, CaseI X e) ∨ ∃ X e S, CaseII X e S := by
  obtain ⟨J, _, _, hJ, b, a, c, hc, ψ, γ, hγJ, n, i, hssJ, h, hirr, hγ, hn0, hca, hγa, hlink, hpar, ⟨hφ, hψ⟩, -⟩ :=
    exists_generic_chain_hom (p := 11) cartE8 validE8 rootList_E8' hss hty (by decide) φ hn
  by_cases hdiv : ∀ β ∈ rootSet J hJ.isTorus, ((11 ^ i : ℕ) : ℤ) ∣ cocharLatticeOf J γ hγJ β
  · exact .inl (caseI_of hc hγJ h hssJ hγ hirr hca hγa hpar hφ hψ hn hn0 hlink hdiv)
  · exact .inr (caseII_of hc hγJ h hssJ (isOfDynkinType_of_isMaxTorus hJ hty) hγ hirr.1 hca hγa hpar hn0 hlink hdiv)

end Eleven
end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
