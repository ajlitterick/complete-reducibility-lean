/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.Weights.FourWeights
import ReductiveReps.Weights.Splitting
import AlgGroups.Structure.Cited.CitedGaribaldi
-- Preserve the previous tactics here without requiring them for FourWeights alone.
import Mathlib.Tactic

/-!
# Modules of dimension three and eight

Let `G` be a semisimple group with irreducible root system of rank at least two.

* `hasNeighbours`: every root has a root which is neither proportional nor orthogonal to it.
* `false_of_finrank_three`: there is no simple module of dimension three with a nondegenerate invariant form.
* `isSemisimple_of_eight`: if all modules of dimension less than eight are semisimple, then so is every module of dimension eight with a nondegenerate invariant
  form which is symmetric or alternating.
-/

universe u v

open CategoryTheory AlgebraicGeometry TensorProduct LatticeIntervals FourWeights

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)

/-- The coroots as a function on the character lattice. -/
noncomputable abbrev cor (β : CharLattice k I) : CharLattice k I →+ ℤ := (weylRootDatum I hred hT).coroot β

theorem cor_self {β : CharLattice k I} (hβ : β ∈ rootSet I hT.isTorus) : cor hred hT β β = 2 := (weylRootDatum I hred hT).coroot_self hβ

include hT in
omit [Algebra.FiniteType k A] [IsDomain A] [IsDomain (A ⧸ I)] in
theorem isAddTorsionFree_charLattice : IsAddTorsionFree (CharLattice k I) := by
  have : Module.Free ℤ (CharLattice k I) := free_charLattice I hT.isTorus
  have : Module.IsTorsionFree ℤ (CharLattice k I) := inferInstance
  refine ⟨fun n hn x y _ h => ?_⟩
  have h1 : (n : ℤ) • (x - y) = 0 := by rw [zsmul_sub, natCast_zsmul, natCast_zsmul]; exact sub_eq_zero.2 h
  exact sub_eq_zero.1 ((smul_eq_zero (R := ℤ).1 h1).resolve_left (by exact_mod_cast hn))

/-- Every root has a root which is neither proportional nor orthogonal to it. -/
theorem hasNeighbours (hss : IsSemisimpleGroup I hred hT) (hirr : RootsIrreducible I hred hT) (hrank : 2 ≤ Module.finrank ℤ (CharLattice k I)) :
    HasNeighbours (rootSet I hT.isTorus) (cor hred hT) := by
  have := isAddTorsionFree_charLattice (k := k) hT
  have : Module.Free ℤ (CharLattice k I) := free_charLattice I hT.isTorus
  have : Module.IsTorsionFree ℤ (CharLattice k I) := inferInstance
  have := isReduced_reductiveRootDatum I hred hT
  have := finite_rootSet_subtype I hT
  intro α hα
  by_contra! hno
  let V : Submodule ℚ (CharLattice k I →+ ℚ) := Submodule.span ℚ {cocharToRat (cor hred hT α)}
  have hself : cocharToRat (cor hred hT α) ∈ V := Submodule.mem_span_singleton_self _
  have h1 : V = ⊤ := by
    refine hirr.2 V (fun β hβ v hv => ?_) fun h0 => ?_
    · obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.1 hv
      by_cases h2 : cor hred hT α β = 0
      · have h3 : (q • cocharToRat (cor hred hT α)) β = 0 := by
          change q • ((cor hred hT α β : ℤ) : ℚ) = 0
          rw [h2, Int.cast_zero, smul_zero]
        convert hv using 1
        rw [h3]; ext x; simp
      · have h3 : cor hred hT β α ≠ 0 := fun h => h2 ((reductiveRootDatum I hred hT).pairing_eq_zero_iff.1 (show (reductiveRootDatum I hred hT).pairing ⟨α, hα⟩ ⟨β, hβ⟩ = 0 from h))
        obtain ⟨m, n, hmn, hm⟩ := hno β hβ h3
        have h4 : β = α ∨ β = -α := by
          by_contra! h5
          have h6 := RootPairing.IsReduced.linearIndependent (reductiveRootDatum I hred hT) (i := ⟨β, hβ⟩) (j := ⟨α, hα⟩) (fun h => h5.1 (congrArg Subtype.val h)) h5.2
          have h7 := LinearIndependent.pair_iff.1 h6 (-n) m (by
            change (-n) • β + m • α = 0
            rw [hmn, neg_smul, neg_add_cancel])
          exact hm h7.2
        rcases h4 with rfl | rfl
        · exact V.sub_mem hv (V.smul_mem _ hself)
        · have h5 : cor hred hT (-α) = -cor hred hT α := by
            have h7 : (⟨-α, hβ⟩ : rootSet I hT.isTorus) = (reductiveRootDatum I hred hT).reflectionPerm ⟨α, hα⟩ ⟨α, hα⟩ := (reductiveRootDatum I hred hT).root_eq_neg_iff.1 rfl
            have h8 := (reductiveRootDatum I hred hT).coroot_reflectionPerm ⟨α, hα⟩ ⟨α, hα⟩
            rw [← h7, RootPairing.coreflection_apply_self] at h8
            exact h8
          have h6 : cocharToRat (cor hred hT (-α)) = -cocharToRat (cor hred hT α) := by
            rw [h5]; ext x; exact Int.cast_neg _
          refine V.sub_mem hv (V.smul_mem _ ?_)
          change cocharToRat (cor hred hT (-α)) ∈ V
          rw [h6]; exact V.neg_mem hself
    · have h2 : cocharToRat (cor hred hT α) = 0 := (Submodule.mem_bot ℚ).1 (h0 ▸ hself)
      have h3 := DFunLike.congr_fun h2 α
      change ((cor hred hT α α : ℤ) : ℚ) = 0 at h3
      rw [cor_self hred hT hα] at h3
      norm_num at h3
  have hinj : Function.Injective (cor hred hT α).toIntLinearMap := (injective_iff_map_eq_zero _).2 fun x hx => hss x fun β => by
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.1 (show cocharToRat (cor hred hT β.1) ∈ V by rw [h1]; trivial)
    have h2 := DFunLike.congr_fun hq x
    change q • ((cor hred hT α x : ℤ) : ℚ) = ((cor hred hT β.1 x : ℤ) : ℚ) at h2
    rw [show cor hred hT α x = 0 from hx, Int.cast_zero, smul_zero] at h2
    exact_mod_cast h2.symm
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_self] at this
  omega

variable {V : Type v} [AddCommGroup V] [Module k V] [FiniteDimensional k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V}

open scoped Classical in
include hT in
/-- The weights with multiplicities, as a family. -/
theorem exists_weight_family (hρ : IsRational ρ) {n : ℕ} (hn : Module.finrank k V = n) :
    ∃ ω : Fin n → CharLattice k I, ∀ μ, Module.finrank k (wt I ρ μ) = Fintype.card {i // ω i = μ} := by
  classical
  have hint := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_wt hT.isTorus (ρ := ρ)) (iSup_wt_eq_top hT.isTorus hρ)
  let e := hint.collectedBasis fun μ => Module.finBasis k (wt I ρ μ)
  have : Finite (Σ μ : CharLattice k I, Fin (Module.finrank k (wt I ρ μ))) := Module.Finite.finite_basis e
  have := Fintype.ofFinite (Σ μ : CharLattice k I, Fin (Module.finrank k (wt I ρ μ)))
  have hc : Fintype.card (Σ μ : CharLattice k I, Fin (Module.finrank k (wt I ρ μ))) = n := by rw [← Module.finrank_eq_card_basis e, hn]
  let E := Fintype.equivFinOfCardEq hc
  refine ⟨fun i => (E.symm i).1, fun μ => ?_⟩
  rw [← Fintype.card_fin (Module.finrank k (wt I ρ μ))]
  exact Fintype.card_congr ((Equiv.sigmaSubtype μ).symm.trans (E.subtypeEquiv fun s => by
    change s.1 = μ ↔ (E.symm (E s)).1 = μ
    rw [E.symm_apply_apply]))

/-- Two families with the same multiplicities differ by a permutation. -/
theorem exists_perm_of_card {X : Type*} [DecidableEq X] {n : ℕ} {ω ω' : Fin n → X} (h : ∀ μ, Fintype.card {i // ω i = μ} = Fintype.card {i // ω' i = μ}) :
    ∃ π : Equiv.Perm (Fin n), ∀ i, ω' (π i) = ω i :=
  ⟨Equiv.ofFiberEquiv (f := ω) (g := ω') fun μ => Fintype.equivOfCardEq (h μ), fun i => Equiv.ofFiberEquiv_map _ i⟩

open scoped Classical in
theorem stable_family {n : ℕ} {ω : Fin n → CharLattice k I} (hω : ∀ μ, Module.finrank k (wt I ρ μ) = Fintype.card {i // ω i = μ}) :
    Stable (rootSet I hT.isTorus) (cor hred hT) ω := fun β hβ => by
  classical
  obtain ⟨w, hw⟩ := exists_weyl_refl hred hT ⟨β, hβ⟩
  have hw' : ∀ x, w • x = x - cor hred hT β x • β := hw
  have hww : ∀ x, w • w • x = x := fun x => by
    rw [hw', hw', map_sub, map_zsmul, cor_self hred hT hβ, smul_eq_mul, sub_smul, mul_comm, mul_smul, two_zsmul]; abel
  obtain ⟨π, hπ⟩ := exists_perm_of_card (ω := fun i => w • ω i) (ω' := ω) fun μ => by
    rw [← hω μ, ← finrank_wt_smul w μ, hω]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => ⟨fun h => by rw [← h, hww], fun h => by rw [h, hww]⟩)
  exact ⟨π, fun i => (hπ i).trans (hw' _)⟩

section Form

variable {f : LinearMap.BilinForm k V} (hinv : ∀ g v w, f (ρ g v) (ρ g w) = f v w) (hnd : f.Nondegenerate)

include hT hinv hnd in
theorem finrank_wt_neg_of_form (hρ : IsRational ρ) (μ : CharLattice k I) : Module.finrank k (wt I ρ (-μ)) = Module.finrank k (wt I ρ μ) := by
  have h1 := mult_orth_neg hT hinv hnd hρ μ ⊤
  have h2 : ∀ ν : CharLattice k I, mult ν (⊤ : Subrepresentation ρ) = Module.finrank k (wt I ρ ν) := fun ν => by
    have h9 : (⊤ : Subrepresentation ρ).toSubmodule ⊓ wt I ρ ν = wt I ρ ν := top_inf_eq _
    rw [mult, h9]
  have h3 : mult μ (orth hinv (⊤ : Subrepresentation ρ)) = 0 := by
    have h4 := top_inf_orth hinv hnd
    rw [top_inf_eq] at h4
    have h7 : (⊥ : Subrepresentation ρ).toSubmodule ⊓ wt I ρ μ = ⊥ := bot_inf_eq _
    rw [h4, mult, h7, finrank_bot]
  rw [h2, h2, h3, zero_add] at h1
  exact h1

include hinv hnd in
/-- **There is no simple self-dual module of dimension three.** -/
theorem false_of_finrank_three (hss : IsSemisimpleGroup I hred hT) (hR : HasNeighbours (rootSet I hT.isTorus) (cor hred hT)) (hρ : IsRational ρ) (hs : NoSub ρ)
    (hd : Module.finrank k V = 3) : False := by
  classical
  have := isAddTorsionFree_charLattice (k := k) hT
  obtain ⟨ω, hω⟩ := exists_weight_family hT hρ hd
  have h0 := eq_zero_of_three (fun β hβ => cor_self hred hT hβ) hR (fun x hx => hss x fun β => hx β.1 β.2) (stable_family hred hT hω)
    (exists_perm_of_card (ω := fun i => -ω i) (ω' := ω) fun μ => by
      rw [← hω μ, ← finrank_wt_neg_of_form hT hinv hnd hρ μ, hω]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => neg_eq_iff_eq_neg))
  have h1 : Module.finrank k (wt I ρ 0) = 3 := by
    rw [hω, Fintype.card_congr (Equiv.subtypeUnivEquiv h0), Fintype.card_fin]
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨y, hy⟩ := exists_separates hT ρ
  obtain ⟨μ, hμ⟩ := exists_isTop hT hρ hy
  have h2 := finrank_wt_eq_one_of_isTop hred hT hρ hs hy.1 hμ
  have h3 : μ = 0 := by
    have h4 : 0 < Fintype.card {i // ω i = μ} := by rw [← hω, h2]; norm_num
    obtain ⟨i, hi⟩ := Fintype.card_pos_iff.1 h4
    rw [← hi, h0]
  rw [h3, h1] at h2
  omega

-- The proof uses nondegeneracy. Keep the named reflexivity argument hrefl for existing callers.
set_option linter.unusedVariables false in
include hinv hnd in
/-- **Modules of dimension eight.** -/
theorem isSemisimple_of_eight (hss : IsSemisimpleGroup I hred hT) (hR : HasNeighbours (rootSet I hT.isTorus) (cor hred hT))
    (hne : (rootSet I hT.isTorus).Nonempty) (hrefl : f.IsRefl) (hρ : IsRational ρ)
    (hb : AllSS.{u, v} k A 8) (hd : Module.finrank k V = 8) : ρ.IsSemisimpleRepresentation := by
  classical
  have := isAddTorsionFree_charLattice (k := k) hT
  refine isSemisimple_of_compl ?_
  by_contra hc
  obtain ⟨X, Y, Z, -, hXY, hYZ, -, hXZ⟩ := exists_covBy_covBy bot_le hc
  have hdt : Module.finrank k (⊤ : Subrepresentation ρ).toSubmodule = Module.finrank k V := finrank_top k V
  have hd0 : Module.finrank k (⊥ : Subrepresentation ρ).toSubmodule = 0 := finrank_bot k V
  have h8 := hb.subquot hρ X Z (hXY.le.trans hYZ.le) fun h => hXZ (compl_of_isSemisimple h)
  have h9 := finrank_subquot (hXY.le.trans hYZ.le)
  have hle : ∀ {S T : Subrepresentation ρ}, S < T → Module.finrank k S.toSubmodule < Module.finrank k T.toSubmodule := fun hST => finrank_strictMono hST
  obtain rfl : X = ⊥ := by
    by_contra h
    have h1 := hle (bot_lt_iff_ne_bot.2 h)
    have h2 : Module.finrank k Z.toSubmodule ≤ Module.finrank k (⊤ : Subrepresentation ρ).toSubmodule := Submodule.finrank_mono (le_top (a := Z))
    omega
  obtain rfl : Z = ⊤ := by
    by_contra h
    have h1 := hle (lt_top_iff_ne_top.2 h)
    omega
  have hoY : Module.finrank k (orth hinv Y).toSubmodule + Module.finrank k Y.toSubmodule = Module.finrank k V := by
    have h1 := LinearMap.BilinForm.finrank_orthogonal hnd Y.toSubmodule
    have h2 := Submodule.finrank_le Y.toSubmodule
    change Module.finrank k (f.orthogonal Y.toSubmodule) + _ = _
    omega
  have hYY : orth hinv Y = Y := by
    rcases hXY.eq_or_eq bot_le (inf_le_left : Y ⊓ orth hinv Y ≤ Y) with h1 | h1
    · refine absurd (compl_of_inf_sup hXY hYZ h1 ?_) hXZ
      have h2 := finrank_sup_add_finrank_inf Y (orth hinv Y)
      rw [h1, hd0] at h2
      exact Subrepresentation.toSubmodule_injective (Submodule.eq_top_of_finrank_eq (by omega))
    · rcases hYZ.eq_or_eq (inf_eq_left.1 h1) le_top with h3 | h3
      · exact h3
      · rw [h3, hdt] at hoY
        have := hle hXY.lt
        omega
  rw [hYY] at hoY
  have hmult : ∀ μ : CharLattice k I, mult μ Y + mult (-μ) Y = mult μ (⊤ : Subrepresentation ρ) := fun μ => by
    have h1 := mult_orth_neg hT hinv hnd hρ μ Y
    rwa [hYY] at h1
  have hbot : ∀ μ : CharLattice k I, mult μ (⊥ : Subrepresentation ρ) = 0 := fun μ => by
    have h7 : (⊥ : Subrepresentation ρ).toSubmodule ⊓ wt I ρ μ = ⊥ := bot_inf_eq _
    rw [mult, h7, finrank_bot]
  -- the weights of `Y`
  have hτ := isRational_subquot hρ ⊥ Y
  have hdY : Module.finrank k (Subquot ⊥ Y) = 4 := by have := finrank_subquot hXY.le; omega
  obtain ⟨ω, hω⟩ := exists_weight_family hT hτ hdY
  have hω' : ∀ μ : CharLattice k I, mult μ Y = Fintype.card {i // ω i = μ} := fun μ => by
    have h1 := finrank_wt_subquot hT hρ hXY.le μ
    rw [hbot, add_zero] at h1
    rw [← h1, hω]
  have hpos : ∀ μ : CharLattice k I, 0 < mult μ Y ↔ ∃ i, ω i = μ := fun μ => by
    rw [hω', Fintype.card_pos_iff, nonempty_subtype]
  have hst := stable_family hred hT hω
  have h0 := sum_eq_zero (fun β hβ => cor_self hred hT hβ) (fun x hx => hss x fun β => hx β.1 β.2) hst
  -- weights of `Y` are not all symmetric
  have hnosym : ¬ ∃ π : Equiv.Perm (Fin 4), ∀ i, ω (π i) = -ω i := by
    rintro ⟨π, hπ⟩
    refine hXZ (compl_of_mult hred hT hρ hXY hYZ fun μ => ?_)
    have h1 : mult (-μ) Y = mult μ Y := by
      rw [hω', hω']
      exact Fintype.card_congr (π.subtypeEquiv fun i => by rw [hπ, neg_eq_iff_eq_neg])
    rw [← hmult, h1, hbot]; ring
  have hsum : ∀ {i j : Fin 4} {β : CharLattice k I}, β ∈ rootSet I hT.isTorus → ∀ n : ℤ, ω i + ω j ≠ n • β := fun {i j β} hβ n h => by
    refine hnosym (neg_of_pair_sum (fun β hβ => cor_self hred hT hβ) hR hst h0 (fun i hi => ?_) hβ h)
    by_contra! hno
    obtain ⟨⟨j, hj⟩, hno⟩ := hno
    -- zero is not linked to the other weights
    have hwt : ∀ i, wt I (subquotRep ⊥ Y) (ω i) ≠ ⊥ := fun i h => by
      have h1 := hω (ω i)
      rw [h, finrank_bot] at h1
      exact (Fintype.card_pos_iff.2 ⟨(⟨i, rfl⟩ : {j // ω j = ω i})⟩).ne h1
    have h1 := forall_wt_mem hred hT hτ (simple_subquot hXY) {0} (fun μ hμ _ β hβ n hch => by
      rw [Set.mem_singleton_iff] at hμ ⊢
      subst hμ
      have h2 := hch n le_rfl (by rw [Nat.choose_self, Nat.cast_one]; exact one_ne_zero)
      have h3 : 0 < Fintype.card {i // ω i = 0 + n • β} := by
        rw [← hω, Module.finrank_pos_iff, Submodule.nontrivial_iff_ne_bot]; exact h2
      obtain ⟨l, hl⟩ := Fintype.card_pos_iff.1 h3
      by_contra h4
      exact h4 (hl.symm.trans (hno β hβ n l (by rw [hl, zero_add, natCast_zsmul])))) (Set.mem_singleton_iff.2 hi) (hwt i) (hwt j)
    exact hj h1
  obtain ⟨α, hα⟩ := hne
  have hor : ∀ μ, wt I ρ μ ≠ ⊥ → (∃ i, ω i = μ) ∨ ∃ i, ω i = -μ := fun μ hμ => by
    rw [← hpos, ← hpos]
    have h1 := hmult μ
    have h2 : 0 < mult μ (⊤ : Subrepresentation ρ) := by
      have h9 : (⊤ : Subrepresentation ρ).toSubmodule ⊓ wt I ρ μ = wt I ρ μ := top_inf_eq _
      rw [mult, h9, Module.finrank_pos_iff, Submodule.nontrivial_iff_ne_bot]; exact hμ
    omega
  obtain ⟨μ, hμ⟩ := exists_mult_lt hT hρ hXY.lt
  obtain ⟨ν, hν⟩ := exists_mult_lt hT hρ hYZ.lt
  rw [hbot] at hμ
  refine hXZ (compl_of_separated hred hT hρ hXY hYZ {μ | ∃ i, ω i = μ} (fun μ β hβ n h1 h2 => ⟨?_, ?_⟩) (μ := μ) (ν := ν) (by rwa [hbot]) ((hpos μ).1 hμ) hν ?_)
  · rintro ⟨i, hi⟩
    refine (hor _ h2).resolve_right ?_
    rintro ⟨j, hj⟩
    exact hsum (i := i) (j := j) hβ (-n) (by rw [hi, hj, neg_smul, natCast_zsmul]; abel)
  · rintro ⟨i, hi⟩
    refine (hor _ h1).resolve_right ?_
    rintro ⟨j, hj⟩
    exact hsum (i := i) (j := j) hβ n (by rw [hi, hj, natCast_zsmul]; abel)
  · rintro ⟨i, hi⟩
    have h1 : 0 < mult (-ν) Y := by have := hmult ν; omega
    obtain ⟨j, hj⟩ := (hpos _).1 h1
    exact hsum (i := i) (j := j) hα 0 (by rw [hi, hj, zero_zsmul, add_neg_cancel])

end Form

end GroupScheme
end AlgebraicGeometry
