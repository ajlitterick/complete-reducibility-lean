/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.HighestWeight.AdjointRep
import CompleteReducibility.SerreRankBound.Support.Grading

/-!
# Elements `t₀ + x` with `x` of positive degree in the Lie algebra

Let `ω` be a cocharacter of a maximal torus `T` of a connected reductive group `H`, and let `t₀ = dω(1)`. The sum of the root spaces on which `ω` has at least the value `n` is a
subspace `Wge n` of the Lie algebra.

* `ParabolicLie.Ad_Q_sub_mem`, `ParabolicLie.exists_leading`: the action of the unipotent radical of `P_ω` on these subspaces, and its leading term.
* `ParabolicLie.levi_of_fixes`, `ParabolicLie.levi_fixes`: the elements of the parabolic subgroup which fix `t₀`.
* `ParabolicLie.exists_conj_t0`: the elements of `t₀ + 𝔥₂` are conjugate to `t₀`, if `ω` has at most the value `2` on the roots.
* `ParabolicLie.lie_mem_pdWeightSpace'`: `[𝔤_α, 𝔤_β] ⊆ 𝔤_{α+β}`.
-/

universe u

open CategoryTheory AlgebraicGeometry

set_option linter.unusedSectionVars false

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace ParabolicLie

section Bracket
attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}

/-- `[𝔤_α, 𝔤_β] ⊆ 𝔤_{α+β}`. -/
lemma lie_mem_pdWeightSpace' {hT : IsTorus k (Spec[k] (A ⧸ I))}
    {α β : CharLattice k I} {D E : PointDerivation k A} (hD : D ∈ pdWeightSpace I hT α)
    (hE : E ∈ pdWeightSpace I hT β) : ⁅D, E⁆ ∈ pdWeightSpace I hT (α + β) := by
  rw [pdWeightSpace_eq_iInf_dynWeightSpace]
  simp only [Submodule.mem_iInf]
  intro γ hγ
  refine mem_dynWeightSpace_of_Ad γ fun s => ?_
  rw [PointDerivation.Ad_lie, Ad_cocharEval_of_mem_pdWeightSpace I hT hγ s hD,
    Ad_cocharEval_of_mem_pdWeightSpace I hT hγ s hE, smul_lie, lie_smul, smul_smul, map_add,
    zpow_add₀ s.ne_zero]

end Bracket

open _root_.AlgebraicGeometry.GroupScheme.SerreRankBound.Graded
attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)
  {ω : Cocharacter k (Spec[k] A)} (hω : CocharFactorsThrough I ω)

/-- The sum of the weight spaces of level at least `n`. -/
noncomputable def Wge (hT : IsMaxTorusIdeal k A I) (hω : CocharFactorsThrough I ω) (n : ℤ) : Submodule k (PointDerivation k A) :=
  ⨆ δ, ⨆ (_ : n ≤ cocharLatticeOf I ω hω δ), pdWeightSpace I hT.isTorus δ

/-- The sum of the weight spaces of level `n`. -/
noncomputable def Geq (hT : IsMaxTorusIdeal k A I) (hω : CocharFactorsThrough I ω) (n : ℤ) : Submodule k (PointDerivation k A) :=
  ⨆ δ, ⨆ (_ : cocharLatticeOf I ω hω δ = n), pdWeightSpace I hT.isTorus δ

variable {hω}

theorem mem_Wge {n : ℤ} {δ : CharLattice k I} (h : n ≤ cocharLatticeOf I ω hω δ) {x : PointDerivation k A} (hx : x ∈ pdWeightSpace I hT.isTorus δ) : x ∈ Wge hT hω n :=
  Submodule.mem_iSup_of_mem δ (Submodule.mem_iSup_of_mem h hx)

theorem Wge_mono {n m : ℤ} (h : m ≤ n) : Wge hT hω n ≤ Wge hT hω m := iSup₂_le fun δ hδ _ hx => mem_Wge hT (h.trans hδ) hx

theorem Geq_le (n : ℤ) : Geq hT hω n ≤ Wge hT hω n := iSup₂_le fun _ hδ _ hx => mem_Wge hT hδ.ge hx

theorem eq_zero_of_mem {n : ℤ} {x : PointDerivation k A} (h1 : x ∈ Geq hT hω n) (h2 : x ∈ Wge hT hω (n + 1)) : x = 0 := by
  have h4 := (iSupIndep_pdWeightSpace I hT.isTorus).disjoint_biSup_biSup (s := {μ | cocharLatticeOf I ω hω μ = n}) (t := {μ | n + 1 ≤ cocharLatticeOf I ω hω μ})
    (Set.disjoint_left.2 fun μ (h5 : _ = n) (h6 : n + 1 ≤ _) => by omega)
  exact Submodule.disjoint_def.1 h4 _ h1 h2

/-- `Wge 3 = 0` if all roots have level at most `2`. -/
theorem Wge_three (hlev : ∀ α ∈ rootSet I hT.isTorus, cocharLatticeOf I ω hω α ≤ 2) {x : PointDerivation k A} (h : x ∈ Wge hT hω 3) : x = 0 := by
  have h1 : Wge hT hω 3 ≤ ⊥ := iSup₂_le fun δ hδ => by
    by_contra hne
    have hδ0 : δ ≠ 0 := by rintro rfl; rw [map_zero] at hδ; omega
    have := hlev δ ⟨hδ0, fun h => hne h.le⟩
    omega
  exact (Submodule.mem_bot k).1 (h1 h)

theorem t0_mem (hω : CocharFactorsThrough I ω) : cocharDer k ω ∈ pdWeightSpace I hT.isTorus 0 := by
  have h1 : cocharDer k ω ∈ ⨆ δ, ⨆ (_ : δ = 0), pdWeightSpace I hT.isTorus δ := by
    rw [mem_iSup_pdWeightSpace_iff]
    exact fun α hα => torusWeightProj_eq_zero_of_mem_kill I hT.isTorus (fun u hu => cocharDer_mem_pointDerivationKill I hω u (centraliserIdeal_le_self_of_isTorus I hT.isTorus hu)) hα
  rwa [iSup_iSup_eq_left] at h1

/-- The action of a root element on a weight vector of the adjoint module. -/
theorem exists_expansion {β : CharLattice k I} (hβ : β ∈ rootSet I hT.isTorus) {μ : CharLattice k I} {x : PointDerivation k A} (hx : x ∈ pdWeightSpace I hT.isTorus μ) (r : k) :
    ∃ y ∈ ⨆ n : ℕ, ⨆ (_ : 2 ≤ n), pdWeightSpace I hT.isTorus (μ + n • β), Ad (rootPt I hred hT hβ r) x = x + r • ⁅rootDer I hred hT hβ, x⁆ + y := by
  have hrat : IsRational (AdRep k A) := isRational_AdRep
  obtain ⟨N, X, hX⟩ := exists_rootOps hred hT hrat hβ
  have hX' := hX.mono (Nat.le_add_right N 2)
  have h1 := hX'.rep_apply r x
  rw [Finset.sum_range_succ', Finset.sum_range_succ', hX.zero, zero_add, pow_one, hX.one_eq_lie hrat, lie_AdRep, pow_zero, one_smul] at h1
  refine ⟨∑ n ∈ Finset.range N, r ^ (n + 1 + 1) • X (n + 1 + 1) x, ?_, h1.trans ?_⟩
  · refine Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (n + 1 + 1) (Submodule.mem_iSup_of_mem (by omega) ?_))
    exact (mem_wt_AdRep_iff hT).1 (hX.mem_wt ((mem_wt_AdRep_iff hT).2 hx) _)
  · change _ + _ + x = _; abel

theorem Ad_rootPt_sub_mem {β : CharLattice k I} (hβ : β ∈ rootSet I hT.isTorus) (hpos : 0 < cocharLatticeOf I ω hω β) (r : k) {n : ℤ} {x : PointDerivation k A}
    (hx : x ∈ Wge hT hω n) : Ad (rootPt I hred hT hβ r) x - x ∈ Wge hT hω (n + cocharLatticeOf I ω hω β) := by
  let φ : PointDerivation k A →ₗ[k] PointDerivation k A := (Ad (rootPt I hred hT hβ r)).toLinearMap - LinearMap.id
  have h1 : Wge hT hω n ≤ (Wge hT hω (n + cocharLatticeOf I ω hω β)).comap φ := by
    refine iSup₂_le fun δ hδ => ?_
    intro x hx
    obtain ⟨y, hy, h2⟩ := exists_expansion hred hT hβ hx r
    change Ad (rootPt I hred hT hβ r) x - x ∈ Wge hT hω (n + cocharLatticeOf I ω hω β)
    rw [h2, add_assoc, add_sub_cancel_left]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (mem_Wge hT ?_ (lie_mem_pdWeightSpace' (hT := hT.isTorus) (rootDer_mem_pdWeightSpace I hred hT hβ) hx))) ?_
    · rw [map_add]; omega
    · have h3 : (⨆ n : ℕ, ⨆ (_ : 2 ≤ n), pdWeightSpace I hT.isTorus (δ + n • β)) ≤ Wge hT hω (n + cocharLatticeOf I ω hω β) :=
        iSup₂_le fun m hm z hz => mem_Wge hT (by rw [map_add, map_nsmul, nsmul_eq_mul]; nlinarith [(show (2 : ℤ) ≤ m by exact_mod_cast hm)]) hz
      exact h3 hy
  exact h1 hx

theorem Ad_rootPt_t0 {β : CharLattice k I} (hβ : β ∈ rootSet I hT.isTorus) (hpos : 0 < cocharLatticeOf I ω hω β) (r : k) :
    Ad (rootPt I hred hT hβ r) (cocharDer k ω) - cocharDer k ω + ((cocharLatticeOf I ω hω β : ℤ) : k) • r • rootDer I hred hT hβ ∈ Wge hT hω (cocharLatticeOf I ω hω β + 1) := by
  obtain ⟨y, hy, h2⟩ := exists_expansion hred hT hβ (t0_mem hT hω) r
  have h3 : ⁅rootDer I hred hT hβ, cocharDer k ω⁆ = -(((cocharLatticeOf I ω hω β : ℤ) : k) • rootDer I hred hT hβ) := by
    rw [← lie_skew, lie_cocharDer_of_mem_pdWeightSpace I hT.isTorus hω (rootDer_mem_pdWeightSpace I hred hT hβ)]
  have h4 : Ad (rootPt I hred hT hβ r) (cocharDer k ω) - cocharDer k ω + ((cocharLatticeOf I ω hω β : ℤ) : k) • r • rootDer I hred hT hβ = y := by
    rw [h2, h3]; module
  rw [h4]
  have h5 : (⨆ n : ℕ, ⨆ (_ : 2 ≤ n), pdWeightSpace I hT.isTorus (0 + n • β)) ≤ Wge hT hω (cocharLatticeOf I ω hω β + 1) :=
    iSup₂_le fun m hm z hz => mem_Wge hT (by rw [zero_add, map_nsmul, nsmul_eq_mul]; nlinarith [(show (2 : ℤ) ≤ m by exact_mod_cast hm)]) hz
  exact h5 hy

/-! ### The groups `Q_n` -/

/-- The level, with rational values. -/
noncomputable def levQ (hω : CocharFactorsThrough I ω) : CharLattice k I →+ ℚ := (Int.castAddHom ℚ).comp (cocharLatticeOf I ω hω)

variable (hω) in
theorem Ad_Q_sub_mem {n : ℕ} (hn : 1 ≤ n) {q : WithConv (A →ₐ[k] k)} (hq : q ∈ QPts I hred hT (levQ hω) n k) :
    ∀ m : ℤ, ∀ x ∈ Wge hT hω m, Ad q x - x ∈ Wge hT hω (m + n) := by
  induction hq using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨β, hβ, r, hle, rfl⟩ := hg
    have h1 : (n : ℤ) ≤ cocharLatticeOf I ω hω β := by exact_mod_cast (show (n : ℚ) ≤ ((cocharLatticeOf I ω hω β : ℤ) : ℚ) from hle)
    intro m x hx
    exact Wge_mono hT (by omega) (Ad_rootPt_sub_mem hred hT hβ (by omega) r hx)
  | one => intro m x _; rw [map_one]; change x - x ∈ _; rw [sub_self]; exact Submodule.zero_mem _
  | mul g h _ _ hg hh =>
    intro m x hx
    have h1 := hh m x hx
    have h2 := hg _ _ h1
    have h3 := hg m x hx
    have e : Ad (g * h) x - x = (Ad g (Ad h x - x) - (Ad h x - x)) + (Ad h x - x) + (Ad g x - x) := by
      rw [map_mul, map_sub]; change Ad g (Ad h x) - x = _; abel
    rw [e]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Wge_mono hT (by omega) h2) h1) h3
  | inv g _ hg =>
    -- by descending induction
    intro m x hx
    have hfin : ∃ M : ℤ, ∀ m, M ≤ m → Wge hT hω m = ⊥ := by
      have hf := (finite_rootSet_subtype I hT)
      obtain ⟨M, hM⟩ := (Set.finite_range fun α : rootSet I hT.isTorus => cocharLatticeOf I ω hω α.1).bddAbove
      refine ⟨max M 0 + 1, fun m hm => eq_bot_iff.2 (iSup₂_le fun δ hδ => ?_)⟩
      by_contra hne
      have hδ0 : δ ≠ 0 := by rintro rfl; rw [map_zero] at hδ; omega
      have : cocharLatticeOf I ω hω δ ≤ M := hM ⟨⟨δ, hδ0, fun h => hne h.le⟩, rfl⟩
      omega
    obtain ⟨M, hM⟩ := hfin
    have key : ∀ d : ℕ, ∀ m : ℤ, M ≤ m + d → ∀ x ∈ Wge hT hω m, Ad g⁻¹ x - x ∈ Wge hT hω (m + n) := by
      intro d
      induction d with
      | zero =>
        intro m hm x hx
        rw [hM m (by simpa using hm), Submodule.mem_bot] at hx
        rw [hx, map_zero, sub_zero]; exact Submodule.zero_mem _
      | succ d ih =>
        intro m hm x hx
        have h1 := hg m x hx
        have h2 := ih (m + n) (by push_cast at hm; omega) _ h1
        have e : Ad g⁻¹ x - x = -((Ad g⁻¹ (Ad g x - x) - (Ad g x - x)) + (Ad g x - x)) := by
          rw [map_sub, show Ad g⁻¹ (Ad g x) = x by rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl]; abel
        rw [e]
        exact Submodule.neg_mem _ (Submodule.add_mem _ (Wge_mono hT (by omega) h2) h1)
    exact key (M - m).toNat m (by omega) x hx

section Q
variable (hω)

theorem levQ_int : ∀ x, (cocharLatticeOf I ω hω x : ℚ) = (1 : ℤ) * levQ hω x := fun x => by rw [Int.cast_one, one_mul]; rfl

/-- **The leading term.** -/
theorem exists_leading {n : ℕ} (hn : 1 ≤ n) {q : WithConv (A →ₐ[k] k)} (hq : q ∈ QPts I hred hT (levQ hω) n k) : ∃ D ∈ Geq hT hω n, (∀ a, (Graded.cf ω q n).ofConv a = D a) ∧
    Ad q (cocharDer k ω) - cocharDer k ω + (n : k) • D ∈ Wge hT hω (n + 1) := by
  have hDy : ∀ {q : WithConv (A →ₐ[k] k)}, q ∈ QPts I hred hT (levQ hω) n k → Dy ω n q := fun hq => by
    have := QPts_Dy I hred hT ω hω (levQ hω) 1 one_pos (levQ_int hω) hn hq
    rwa [one_mul] at this
  have hpos : (0 : ℤ) < n := by omega
  have h00 : cocharDer k ω ∈ Wge hT hω 0 := mem_Wge hT (by rw [map_zero]) (t0_mem hT hω)
  induction hq using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨β, hβ, r, hle, rfl⟩ := hg
    have h1 : (n : ℤ) ≤ cocharLatticeOf I ω hω β := by exact_mod_cast (show (n : ℚ) ≤ ((cocharLatticeOf I ω hω β : ℤ) : ℚ) from hle)
    have h2 := rootPt_cf I hred hT ω hω hβ (by omega) r
    have h3 := Ad_rootPt_t0 hred hT hβ (show 0 < cocharLatticeOf I ω hω β by omega) r
    have h4 := rootDer_mem_pdWeightSpace I hred hT hβ
    rcases h1.eq_or_lt with h | h
    · refine ⟨r • rootDer I hred hT hβ, Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem β (Submodule.mem_iSup_of_mem h.symm h4)), fun a => ?_, ?_⟩
      · rw [h, h2.2 a]; rfl
      · rw [← h] at h3; push_cast at h3; exact h3
    · refine ⟨0, Submodule.zero_mem _, fun a => ?_, ?_⟩
      · rw [h2.1 n h, ite_eq_right hpos.ne']; rfl
      · rw [smul_zero, add_zero]
        have h5 := Submodule.sub_mem _ (Wge_mono hT (show (n : ℤ) + 1 ≤ cocharLatticeOf I ω hω β + 1 by omega) h3)
          (Submodule.smul_mem _ ((cocharLatticeOf I ω hω β : ℤ) : k) (Submodule.smul_mem _ r (mem_Wge hT (show (n : ℤ) + 1 ≤ cocharLatticeOf I ω hω β by omega) h4)))
        rwa [add_sub_cancel_right] at h5
  | one =>
    refine ⟨0, Submodule.zero_mem _, fun a => ?_, ?_⟩
    · rw [cf_one, ite_eq_right hpos.ne']; rfl
    · rw [map_one, smul_zero, add_zero]; change cocharDer k ω - cocharDer k ω ∈ _; rw [sub_self]; exact Submodule.zero_mem _
  | mul g h hg hh ihg ihh =>
    obtain ⟨D, hD, h1, h2⟩ := ihg
    obtain ⟨E, hE, h3, h4⟩ := ihh
    refine ⟨D + E, Submodule.add_mem _ hD hE, fun a => ?_, ?_⟩
    · rw [cf_mul_top ω hpos (hDy hg) (hDy hh)]; exact congrArg₂ (· + ·) (h1 a) (h3 a)
    · have h5 := Ad_Q_sub_mem hred hT hω hn hh 0 _ h00
      have h6 := Ad_Q_sub_mem hred hT hω hn hg _ _ h5
      have e : Ad (g * h) (cocharDer k ω) - cocharDer k ω + (n : k) • (D + E) = (Ad g (Ad h (cocharDer k ω) - cocharDer k ω) - (Ad h (cocharDer k ω) - cocharDer k ω)) +
          (Ad h (cocharDer k ω) - cocharDer k ω + (n : k) • E) + (Ad g (cocharDer k ω) - cocharDer k ω + (n : k) • D) := by
        rw [map_mul, map_sub, smul_add]; change Ad g (Ad h _) - _ + _ = _; abel
      rw [e]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Wge_mono hT (by omega) h6) h4) h2
  | inv g hg ihg =>
    obtain ⟨D, hD, h1, h2⟩ := ihg
    refine ⟨-D, Submodule.neg_mem _ hD, fun a => ?_, ?_⟩
    · rw [cf_inv_top ω hpos (hDy hg)]; exact congrArg Neg.neg (h1 a)
    · have h5 := Ad_Q_sub_mem hred hT hω hn hg 0 _ h00
      have h6 := Ad_Q_sub_mem hred hT hω hn (inv_mem hg) _ _ h5
      have e : Ad g⁻¹ (cocharDer k ω) - cocharDer k ω + (n : k) • (-D) = -((Ad g⁻¹ (Ad g (cocharDer k ω) - cocharDer k ω) - (Ad g (cocharDer k ω) - cocharDer k ω)) +
          (Ad g (cocharDer k ω) - cocharDer k ω + (n : k) • D)) := by
        rw [map_sub, show Ad g⁻¹ (Ad g (cocharDer k ω)) = cocharDer k ω by rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl, smul_neg]; abel
      rw [e]
      exact Submodule.neg_mem _ (Submodule.add_mem _ (Wge_mono hT (by omega) h6) h2)

/-- The elements of `Q_n` which fix `t₀` lie in `Q_{n+1}`, if `n` is not zero in `k`. -/
theorem mem_succ_of_fixes {n : ℕ} (hn : 1 ≤ n) (hnk : (n : k) ≠ 0) {q : WithConv (A →ₐ[k] k)} (hq : q ∈ QPts I hred hT (levQ hω) n k)
    (h : Ad q (cocharDer k ω) = cocharDer k ω) : q ∈ QPts I hred hT (levQ hω) (n + 1) k := by
  obtain ⟨D, hD, h1, h2⟩ := exists_leading hred hT hω hn hq
  rw [h, sub_self, zero_add] at h2
  have h3 := (Submodule.smul_mem_iff _ hnk).1 h2
  have h4 := eq_zero_of_mem hT hD h3
  have h5 := QPts_Dy I hred hT ω hω (levQ hω) 1 one_pos (levQ_int hω) hn hq
  refine QPts_succ I hred hT ω hω (levQ hω) 1 one_pos (levQ_int hω) (fun β _ => ⟨_, rfl⟩) hn h5 (WithConv.ofConv_injective (LinearMap.ext fun a => ?_))
  rw [one_mul, h1 a, h4]; rfl

/-- An element of the Levi subgroup fixes `t₀`. -/
theorem levi_fixes {l : WithConv (A →ₐ[k] k)} (hl : KillsIdeal k A (dynamicLeviIdeal k A ω) l) : Ad l (cocharDer k ω) = cocharDer k ω := by
  ext a
  change cocharDer k ω (conjAlgEquiv l a) = cocharDer k ω a
  rw [cocharDer_apply, cocharDer_apply]
  congr 1
  refine sub_eq_zero.1 (eq_zero_of_forall_laurentEvalT_eq_zero _ fun s => ?_)
  rw [map_sub, sub_eq_zero, ← cocharEval_apply, ← cocharEval_apply]
  have h1 := AlgHom.congr_fun (comp_conjAlgEquiv (cocharEval (k := k) ω s) l) a
  refine h1.trans ?_
  have h2 : Commute l (cocharEval (k := k) ω s) := ((killsIdeal_dynamicLeviIdeal_iff_commute ω l).1 hl s).symm
  rw [h2.eq, mul_inv_cancel_right]

include hred in
/-- **The centraliser of `t₀` in `P` is `L`.** -/
theorem levi_of_fixes (hlev : ∀ α ∈ rootSet I hT.isTorus, cocharLatticeOf I ω hω α ≤ 2) (h2 : (2 : k) ≠ 0) {x : WithConv (A →ₐ[k] k)}
    (hx : KillsIdeal k A (dynamicParabolicIdeal k A ω) x) (hfix : Ad x (cocharDer k ω) = cocharDer k ω) : KillsIdeal k A (dynamicLeviIdeal k A ω) x := by
  obtain ⟨q, hq, l, hl, rfl⟩ := inLQ_one I hred hT ω hω (levQ hω) 1 one_pos (levQ_int hω) (fun β _ => ⟨_, rfl⟩) hx
  have h3 : Ad q (cocharDer k ω) = cocharDer k ω := by
    rw [map_mul] at hfix; change Ad q (Ad l _) = _ at hfix; rwa [levi_fixes hl] at hfix
  have h4 := mem_succ_of_fixes hred hT hω le_rfl (by rw [Nat.cast_one]; exact one_ne_zero) hq h3
  have h5 := mem_succ_of_fixes hred hT hω (by omega) (by exact_mod_cast h2) h4 h3
  have h6 : ∀ {q : WithConv (A →ₐ[k] k)}, q ∈ QPts I hred hT (levQ hω) (1 + 1 + 1) k → q = 1 := by
    intro q hq
    induction hq using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨β, hβ, r, hle, -⟩ := hx
      have h1 : (3 : ℤ) ≤ cocharLatticeOf I ω hω β := by exact_mod_cast (show ((1 + 1 + 1 : ℕ) : ℚ) ≤ ((cocharLatticeOf I ω hω β : ℤ) : ℚ) from hle)
      have := hlev β hβ
      omega
    | one => rfl
    | mul x y _ _ hx hy => rw [hx, hy, one_mul]
    | inv x _ hx => rw [hx, inv_one]
  rw [h6 h5, one_mul]; exact hl

/-- **The elements of `t₀ + 𝔥₂` are conjugate to `t₀` under `Q(k)`.** -/
theorem exists_conj_t0 (hlev : ∀ α ∈ rootSet I hT.isTorus, cocharLatticeOf I ω hω α ≤ 2) (h2 : (2 : k) ≠ 0) {d : PointDerivation k A} (hd : d ∈ Geq hT hω 2) :
    ∃ u ∈ QPts I hred hT (levQ hω) 2 k, Ad u (cocharDer k ω) = cocharDer k ω + d := by
  have hadd : ∀ x y, x ∈ Geq hT hω 2 → y ∈ Geq hT hω 2 → (∃ u ∈ QPts I hred hT (levQ hω) 2 k, Ad u (cocharDer k ω) = cocharDer k ω + x) →
      (∃ u ∈ QPts I hred hT (levQ hω) 2 k, Ad u (cocharDer k ω) = cocharDer k ω + y) → ∃ u ∈ QPts I hred hT (levQ hω) 2 k, Ad u (cocharDer k ω) = cocharDer k ω + (x + y) := by
    rintro x y hx hy ⟨u, hu, hux⟩ ⟨v, hv, hvy⟩
    refine ⟨u * v, mul_mem hu hv, ?_⟩
    have h3 := Wge_three hT hlev (Wge_mono hT (by norm_num) (Ad_Q_sub_mem hred hT hω (by norm_num) hu 2 y (Geq_le hT 2 hy)))
    rw [map_mul]; change Ad u (Ad v _) = _
    rw [hvy, map_add, hux, sub_eq_zero.1 h3, add_assoc]
  have hzero : ∃ u ∈ QPts I hred hT (levQ hω) 2 k, Ad u (cocharDer k ω) = cocharDer k ω + 0 := ⟨1, one_mem _, by rw [map_one, add_zero]; rfl⟩
  have hsub : ∀ δ, (⨆ (_ : cocharLatticeOf I ω hω δ = 2), pdWeightSpace I hT.isTorus δ) ≤ Geq hT hω 2 := fun δ => le_iSup (fun δ => ⨆ (_ : cocharLatticeOf I ω hω δ = 2), pdWeightSpace I hT.isTorus δ) δ
  unfold Geq at hd
  induction hd using Submodule.iSup_induction' with
  | zero => exact hzero
  | add x y hx hy ihx ihy => exact hadd x y hx hy ihx ihy
  | mem δ x hx =>
    by_cases hδ : cocharLatticeOf I ω hω δ = 2
    · rw [iSup_pos hδ] at hx
      by_cases hx0 : x = 0
      · rw [hx0]; exact hzero
      have hδr : δ ∈ rootSet I hT.isTorus := ⟨by rintro rfl; rw [map_zero] at hδ; omega, (Submodule.ne_bot_iff _).2 ⟨x, hx, hx0⟩⟩
      rw [pdWeightSpace_eq_span_rootDer I hred hT hδr] at hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      refine ⟨rootPt I hred hT hδr (-(c / 2)), Subgroup.subset_closure ⟨δ, hδr, -(c / 2), ?_, rfl⟩, ?_⟩
      · change ((2 : ℕ) : ℚ) ≤ ((cocharLatticeOf I ω hω δ : ℤ) : ℚ); rw [hδ]; norm_num
      · have h3 := Ad_rootPt_t0 (hω := hω) hred hT hδr (by omega) (-(c / 2))
        rw [hδ] at h3
        have h4 := Wge_three hT hlev h3
        have h5 : ((2 : ℤ) : k) • (-(c / 2)) • rootDer I hred hT hδr = -(c • rootDer I hred hT hδr) := by
          rw [smul_smul, ← neg_smul]; congr 1; push_cast; field_simp
        rw [h5, ← sub_eq_add_neg, sub_sub, sub_eq_zero] at h4
        exact h4
    · rw [iSup_neg hδ, Submodule.mem_bot] at hx
      rw [hx]; exact hzero

end Q

end ParabolicLie
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
