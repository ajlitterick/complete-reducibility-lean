/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.Char.Cases

/-!
# Chains of roots, together with the homomorphism

* `exists_generic_chain_hom`: the statement of `exists_generic_chain` with one more conclusion. The given homomorphism `φ : SL₂ → H` has its image in `P_c`, and `ψ` is its composite with
  `P_c → L_c`.
* `Reach.height`: let a chain of `n` steps of weight `2 m` lead from `β` to `β'`, and suppose that `⟨α_s, γ⟩ ≠ 2 m`. If no two roots of the list differ by a multiple `e α_s`, `e ≥ 2`, then the
  difference of the heights is at least `n` plus the difference of the coefficients at `α_s`.
* `limit_of_fundamental`: if `α_j` is the only simple root outside the Levi subgroup `L_c`, then `c` can be replaced by the fundamental coweight of `α_j`.
-/

open CategoryTheory AlgebraicGeometry WithConv SL2Poly SL2Restricted SL2Restricted.IsRestricted SL2Ext Module.End
open scoped TensorProduct Classical

universe u

set_option linter.unusedSectionVars false

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1

open IntVector Dat IsLabelled LeviProjection SerreBound LinearlyReductiveExtension LevelCohomology LevelModule DiagonalCocharacter
open _root_.AlgebraicGeometry.GroupScheme.SerreRankBound.Graded
open _root_.AlgebraicGeometry.GroupScheme.SerreRankBound.Dominance (exists_dominant)
open SL2Hom (ptHom)

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}

section Generic
variable {p : ℕ} [Fact p.Prime] [CharP k p]

set_option maxHeartbeats 1000000 in
/-- **Chains of roots, together with the homomorphism.** -/
theorem exists_generic_chain_hom {t : SimpleDynkinType} {D : Dat} (hC : ∀ i j, t.cartanMatrix i j = D.cart t.rank i j) (hD : D.Valid t.rank) {L : List (List ℤ)} {N₀ : ℕ}
    (hL : RootList D t.rank L N₀) (hss : IsSemisimpleGroup I hred hT) (hty : IsOfDynkinType I hred hT t) (h2 : Odd p) (φ : A →ₐc[k] SLHopf k (Fin 2))
    (hn : ¬ GCR (kPointsPullHom (k := k) φ).range) :
    ∃ (J : Ideal A) (_ : J.IsHopfIdeal k) (_ : IsDomain (A ⧸ J)) (hJ : IsMaxTorusIdeal k A J) (b : (reductiveRootDatum J hred hJ).Base) (a : Fin t.rank → rootSet J hJ.isTorus)
      (c : Cocharacter k (Spec[k] A)) (hc : CocharFactorsThrough J c) (ψ : A →ₐc[k] SLHopf k (Fin 2)) (γ : Cocharacter k (Spec[k] A)) (hγ : CocharFactorsThrough J γ) (n : ℤ) (i : ℕ),
      IsSemisimpleGroup J hred hJ ∧ IsLabelled b a D ∧ LIrr c (kPointsPullHom (k := k) ψ).range ∧ (∀ s, ptHom ψ (tor s) = cocharEval (k := k) γ s) ∧ 0 < n ∧
      (∀ j, 0 ≤ cocharLatticeOf J c hc (a j).1) ∧ (∀ j, cocharLatticeOf J c hc (a j).1 = 0 → 0 ≤ cocharLatticeOf J γ hγ (a j).1) ∧ HasLink p i (mat (adAct ψ)) (lev c n) ∧
      (∀ (j : Fin t.rank) (θ : Cocharacter k (Spec[k] A)) (hθ : CocharFactorsThrough J θ), cocharLatticeOf J θ hθ = cw hred hJ a D j → ptHom ψ (upper 1) ∈ parSubgroup k k θ) ∧
      (∃ hφ : ∀ x, kPointsPullHom (k := k) φ x ∈ parSubgroup k k c, ∀ x, kPointsPullHom (k := k) ψ x = limitMapPoints c ⟨kPointsPullHom (k := k) φ x, hφ x⟩) ∧
      ∀ s s' : ℕ, s + s' + 2 = p → ∃ β₀ β₁ β₂ β₃ : rootSet J hJ.isTorus, cocharLatticeOf J c hc β₀.1 = n ∧ cocharLatticeOf J γ hγ β₀.1 = -(2 * (p - 1 : ℕ) * (p : ℤ) ^ i) ∧
        Reach (Up hred hJ a D (cocharLatticeOf J c hc) (cocharLatticeOf J γ hγ) (p ^ i)) s β₀ β₁ ∧
        Up hred hJ a D (cocharLatticeOf J c hc) (cocharLatticeOf J γ hγ) (p ^ (i + 1)) β₁ β₂ ∧
        Reach (Up hred hJ a D (cocharLatticeOf J c hc) (cocharLatticeOf J γ hγ) (p ^ i)) s' β₂ β₃ := by
  have := SLHopf.isDomain (k := k) (n := 2) (by norm_num)
  obtain ⟨c, hmin⟩ := exists_minimal (kPointsPullHom (k := k) φ).range
  have hφ : ∀ x, kPointsPullHom (k := k) φ x ∈ parSubgroup k k c := fun x => hmin.1 ⟨x, rfl⟩
  obtain ⟨ψ, hψ⟩ := exists_limHom c φ hφ
  have hψL : ∀ x, kPointsPullHom (k := k) ψ x ∈ leviSubgroup k k c := fun x => by rw [hψ]; exact limitMapPoints_mem_leviSubgroup c _
  obtain ⟨γ, hγ⟩ := exists_cochar ψ
  obtain ⟨J, hJ, hc, hγJ⟩ := exists_maxTorus_pair c γ fun s s' => by rw [← hγ]; exact (mem_leviSubgroup_iff_commute c _).1 (hψL _) s
  have := hJ.isHopfIdeal
  have := hJ.isDomain
  have hssJ := isSemisimpleGroup_of_maxTorus hred hT hJ hss
  obtain ⟨b₀, e₀, he₀⟩ := isOfDynkinType_of_isMaxTorus hJ hty
  -- a base for which `N c + γ` is dominant
  let N : ℕ := 1 + ∑ β : rootSet J hJ.isTorus, (cocharLatticeOf J γ hγJ β.1).natAbs
  have hN : ∀ β : rootSet J hJ.isTorus, |cocharLatticeOf J γ hγJ β.1| < N := fun β => by
    have h1 : (cocharLatticeOf J γ hγJ β.1).natAbs ≤ ∑ β : rootSet J hJ.isTorus, (cocharLatticeOf J γ hγJ β.1).natAbs :=
      Finset.single_le_sum (f := fun β : rootSet J hJ.isTorus => (cocharLatticeOf J γ hγJ β.1).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ β)
    have h3 : (cocharLatticeOf J γ hγJ β.1).natAbs < N := by simp only [N]; omega
    rw [Int.abs_eq_natAbs]; exact_mod_cast h3
  obtain ⟨y, hy, hyN⟩ := exists_cocharLatticeOf_eq J hJ.isTorus (cocharLatticeOf J γ hγJ + N • cocharLatticeOf J c hc)
  have hyv : ∀ x, cocharLatticeOf J y hy x = cocharLatticeOf J γ hγJ x + N * cocharLatticeOf J c hc x := fun x => by
    rw [hyN, AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul]
  obtain ⟨b, ε, he, hya⟩ := exists_dominant b₀ e₀ (cocharLatticeOf J y hy)
  let a : Fin t.rank → rootSet J hJ.isTorus := fun i => (ε i).1
  have h : IsLabelled b a D := isLabelled_of_cartanMatrix (he.trans he₀) hC
  have hca : ∀ j, 0 ≤ cocharLatticeOf J c hc (a j).1 := fun j => by
    by_contra hlt
    have h1 := hya j
    rw [hyv] at h1
    have h3 := abs_lt.1 (hN (a j))
    change 0 ≤ cocharLatticeOf J γ hγJ (a j).1 + N * cocharLatticeOf J c hc (a j).1 at h1
    have h4 : (N : ℤ) * cocharLatticeOf J c hc (a j).1 ≤ N * (-1) := mul_le_mul_of_nonneg_left (by omega) (by positivity)
    linarith
  have hγa : ∀ j, cocharLatticeOf J c hc (a j).1 = 0 → 0 ≤ cocharLatticeOf J γ hγJ (a j).1 := fun j h0 => by
    have h1 := hya j
    rw [hyv] at h1
    change 0 ≤ cocharLatticeOf J γ hγJ (a j).1 + N * cocharLatticeOf J c hc (a j).1 at h1
    rwa [h0, mul_zero, add_zero] at h1
  have hirr : LIrr c (kPointsPullHom (k := k) ψ).range := by
    have h1 := hmin.lirr
    rwa [show limitImage c (kPointsPullHom (k := k) φ).range = (kPointsPullHom (k := k) ψ).range from by
      ext y
      rw [mem_limitImage_iff c hmin.1]
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, hψ x⟩
      · rintro ⟨x, rfl⟩; exact ⟨_, ⟨x, rfl⟩, (hψ x).symm⟩] at h1
  obtain ⟨n, hn0, hns⟩ : ∃ n : ℤ, 0 < n ∧ ¬ LevelSplits J hred hJ c hc ψ n := by
    by_contra! hcon
    exact hn (gcr_of_levelSplits hred J hJ φ c hc hmin ψ hψ hcon)
  obtain ⟨i, hlink⟩ := exists_link_of_not_levelSplits (p := p) h2 hns
  exact ⟨J, inferInstance, inferInstance, hJ, b, a, c, hc, ψ, γ, hγJ, n, i, hssJ, h, hirr, hγ, hn0, hca, hγa, hlink,
    fun j θ hθ hθj => upper_mem_parSubgroup hred hJ h hD hL hc hγJ hy hγ (fun x hx => by obtain ⟨x, rfl⟩ := hx; exact hψL x) hyN hya hθ hθj, ⟨hφ, hψ⟩, fun s s' hs =>
    exists_chain_of_link hred hJ h hD hL hc hγJ hy hγ (fun x hx => by obtain ⟨x, rfl⟩ := hx; exact hψL x) hyN hya hn0.ne' hlink hs⟩

end Generic

variable {r : ℕ} {b : (reductiveRootDatum I hred hT).Base} {a : Fin r → rootSet I hT.isTorus} {D : Dat} {C Γ : CharLattice k I →+ ℤ}

/-- **The height of a chain.** -/
theorem Reach.height (h : IsLabelled b a D) (hD : D.Valid r) (hC : ∀ j, 0 ≤ C (a j).1) (hΓ : ∀ j, C (a j).1 = 0 → 0 ≤ Γ (a j).1) {m : ℕ} (hm : 0 < m) {n₀ : ℤ} {s : Fin r}
    (hs : Γ (a s).1 ≠ 2 * m) (hone : ∀ β β' : rootSet I hT.isTorus, C β.1 = n₀ → C β'.1 = n₀ → (∀ j, j ≠ s → mc hred hT a D β j = mc hred hT a D β' j) →
      mc hred hT a D β' s ≤ mc hred hT a D β s + 1) (n : ℕ) :
    ∀ {β β' : rootSet I hT.isTorus}, C β.1 = n₀ → Reach (Up hred hT a D C Γ m) n β β' →
      ∑ j, mc hred hT a D β j + n + (mc hred hT a D β' s - mc hred hT a D β s) ≤ ∑ j, mc hred hT a D β' j := by
  induction n with
  | zero => rintro β _ - rfl; simp
  | succ n ih =>
    rintro β β' hβ ⟨δ, h1, h2⟩
    have hδ : C δ.1 = n₀ := (Reach.level n h1).trans hβ
    have h3 := ih hβ h1
    obtain ⟨f1, -, -, f4, -⟩ := h2.coeffs h hD hC hΓ
    have h4 : 1 + (mc hred hT a D β' s - mc hred hT a D δ s) ≤ ∑ j, (mc hred hT a D β' j - mc hred hT a D δ j) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), add_comm]
      refine add_le_add_right ?_ _
      by_contra hlt
      have h5 : ∀ j ∈ Finset.univ.erase s, 0 ≤ mc hred hT a D β' j - mc hred hT a D δ j := fun j _ => sub_nonneg.2 (f1 j)
      have h6 := (Finset.sum_eq_zero_iff_of_nonneg h5).1 (le_antisymm (by omega) (Finset.sum_nonneg h5))
      have h7 : ∀ j, j ≠ s → mc hred hT a D δ j = mc hred hT a D β' j := fun j hj => by have := h6 j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩); omega
      rw [Finset.sum_eq_single s (fun j _ hj => by rw [h7 j hj, sub_self, zero_mul]) (by simp)] at f4
      have h8 := hone δ β' hδ (h2.1.trans hδ) h7
      have h9 := f1 s
      have hm' : (0 : ℤ) < m := by exact_mod_cast hm
      rcases h9.eq_or_lt with h10 | h10
      · rw [h10, sub_self, zero_mul] at f4; omega
      · rw [show mc hred hT a D β' s - mc hred hT a D δ s = 1 by omega, one_mul] at f4; exact hs f4
    rw [Finset.sum_sub_distrib] at h4
    push_cast
    linarith

/-- **The fundamental coweight.** -/
theorem limit_of_fundamental (h : IsLabelled b a D) (hD : D.Valid r) {c ω : Cocharacter k (Spec[k] A)} (hc : CocharFactorsThrough I c) (hω : CocharFactorsThrough I ω) {j : Fin r}
    (hj : 0 < cocharLatticeOf I c hc (a j).1) (hj' : ∀ s, s ≠ j → cocharLatticeOf I c hc (a s).1 = 0) (hωj : cocharLatticeOf I ω hω = cw hred hT a D j)
    {x y : WithConv (A →ₐ[k] k)} (hx : x ∈ parSubgroup k k c) (hy : y = limitMapPoints c ⟨x, hx⟩) : ∃ hx' : x ∈ parSubgroup k k ω, y = limitMapPoints ω ⟨x, hx'⟩ := by
  have hd : (0 : ℤ) < D.d := by exact_mod_cast hD.dpos
  have hC : ∀ β : rootSet I hT.isTorus, cocharLatticeOf I c hc β.1 = mc hred hT a D β j * cocharLatticeOf I c hc (a j).1 := fun β => by
    rw [apply_eq_mc h hD _ β, Finset.sum_eq_single j (fun s _ hs => by rw [hj' s hs, mul_zero]) (by simp)]
  have hW : ∀ β : rootSet I hT.isTorus, cocharLatticeOf I ω hω β.1 = D.d * mc hred hT a D β j := fun β => by
    rw [hωj, mc, Int.mul_ediv_cancel' (d_dvd_cw h hD j β)]
  have hiff : ∀ β ∈ rootSet I hT.isTorus, (0 ≤ cocharLatticeOf I c hc β ↔ 0 ≤ cocharLatticeOf I ω hω β) := fun β hβ => by
    rw [hC ⟨β, hβ⟩, hW ⟨β, hβ⟩, mul_nonneg_iff_of_pos_right hj, mul_nonneg_iff_of_pos_left hd]
  have hiff0 : ∀ β ∈ rootSet I hT.isTorus, (cocharLatticeOf I c hc β = 0 ↔ cocharLatticeOf I ω hω β = 0) := fun β hβ => by
    rw [hC ⟨β, hβ⟩, hW ⟨β, hβ⟩, mul_eq_zero, mul_eq_zero, or_iff_left hj.ne', or_iff_right hd.ne']
  have hPI : dynamicParabolicIdeal k A c = dynamicParabolicIdeal k A ω := le_antisymm
    ((dynamicParabolicIdeal_le_dynamicParabolicIdeal_iff I hT.isTorus c ω hc hω).2 fun β hβ h0 => (hiff β hβ).2 h0)
    ((dynamicParabolicIdeal_le_dynamicParabolicIdeal_iff I hT.isTorus ω c hω hc).2 fun β hβ h0 => (hiff β hβ).1 h0)
  have hLI : dynamicLeviIdeal k A c = dynamicLeviIdeal k A ω := le_antisymm
    ((dynamicLeviIdeal_le_dynamicLeviIdeal_iff I hT.isTorus c ω hc hω).2 fun β hβ h0 => (hiff0 β hβ).2 h0)
    ((dynamicLeviIdeal_le_dynamicLeviIdeal_iff I hT.isTorus ω c hω hc).2 fun β hβ h0 => (hiff0 β hβ).1 h0)
  have hx' : x ∈ parSubgroup k k ω := by rwa [← killsIdeal_parabolic_iff, ← hPI, killsIdeal_parabolic_iff]
  have hyL : y ∈ leviSubgroup k k ω := by
    rw [← killsIdeal_levi_iff, ← hLI, killsIdeal_levi_iff, hy]; exact limitMapPoints_mem_leviSubgroup c _
  have hU := uniSubgroup_eq_of_parSubgroup_eq hred hPI
  refine ⟨hx', ?_⟩
  have h1 := limitMapPoints_inv_mul_mem_uniSubgroup c hx
  rw [← hy, hU] at h1
  have h3 : (⟨x, hx'⟩ : parSubgroup k k ω) = ⟨_, leviSubgroup_le_parSubgroup ω k hyL⟩ * ⟨_, mem_parSubgroup_of_mem_uniSubgroup h1⟩ := Subtype.ext (mul_inv_cancel_left _ _).symm
  rw [h3, map_mul, limitMapPoints_uni ω h1, mul_one, limitMapPoints_eq_self ω hyL]

end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
