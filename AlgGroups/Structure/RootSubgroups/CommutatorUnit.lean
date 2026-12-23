/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.RootSubgroups.WeylAction
import AlgGroups.Structure.RootSubgroups.WeylElements
import AlgGroups.Structure.RootSubgroups.Commutator
import AlgGroups.RootData.ChainPairing

/-!
# The commutator of two root subgroups with a single sum root

`k = k̄`, `G = Spec A` connected reductive, `T = Spec (A ⧸ I)` a maximal torus.

## Main results

* `exists_conj_rootPt_of_smul_eq`: for `n ∈ N_G(T)(k)` with class `w` and `w α = β`:
  `n x_α(u) n⁻¹ = x_β(c u)` with `c ≠ 0`.
* `exists_commutator_rootPt_add`: if `α, ρ, α + ρ` are roots, `⟨ρ, α^∨⟩ = -1` and no `iα + jρ`
  with `i, j > 0`, `(i, j) ≠ (1, 1)` is a root (type `A₂` configuration), then
  `[x_α(a), x_ρ(b)] = x_{α+ρ}(ε a b)` with `ε ∈ kˣ` independent of `a, b`.
-/

open CategoryTheory AlgebraicGeometry WithConv

universe u

namespace AlgebraicGeometry

namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

section CommutatorUnit

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)

omit [IsDomain (A ⧸ I)] in
/-- `x_α` only depends on the root `α`. -/
lemma rootPt_congr_root {β β' : CharLattice k I} (e : β = β') (h1 : β ∈ rootSet I hT.isTorus)
    (h2 : β' ∈ rootSet I hT.isTorus) (x : k) :
    rootPt I hred hT h1 x = rootPt I hred hT h2 x := by
  subst e; rfl

/-- The product of a list indexed by `Fin N` with all but one entry `1`. -/
lemma ofFn_prod_eq_of_forall_ne {M : Type*} [Monoid M] {N : ℕ} (g : Fin N → M) (i₀ : Fin N)
    (h : ∀ i, i ≠ i₀ → g i = 1) : (List.ofFn g).prod = g i₀ := by
  induction N with
  | zero => exact i₀.elim0
  | succ N ih =>
    rw [List.ofFn_succ, List.prod_cons]
    induction i₀ using Fin.cases with
    | zero =>
      have : (List.ofFn fun i : Fin N => g i.succ).prod = 1 := by
        apply List.prod_eq_one
        intro x hx
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
        exact h _ (Fin.succ_ne_zero i)
      rw [this, mul_one]
    | succ j =>
      rw [h 0 (Fin.succ_ne_zero j).symm, one_mul]
      exact ih (fun i => g i.succ) j (fun i hi => h _ (fun e => hi (Fin.succ_injective _ e)))

/-- Transport of `exists_conj_rootPt_smul` along `w α = β`. -/
theorem exists_conj_rootPt_of_smul_eq {α β : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
    (hβ : β ∈ rootSet I hT.isTorus) (n : normaliserPoints k I)
    (h : (QuotientGroup.mk n : WeylGroup k I) • α = β) :
    ∃ c : k, c ≠ 0 ∧ ∀ u : k, n.1 * rootPt I hred hT hα u * n.1⁻¹ =
      rootPt I hred hT hβ (c * u) := by
  subst h
  exact exists_conj_rootPt_smul I hred hT hα n

variable {α ρ : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) (hρ : ρ ∈ rootSet I hT.isTorus)
  (hsum : α + ρ ∈ rootSet I hT.isTorus)

include hsum in
/-- **Single-term commutator, polynomial form.** In the `A₂` configuration
(`⟨ρ, α^∨⟩ = -1`, `α + ρ` a root, no other `iα + jρ` with `i, j > 0` a root),
`[x_α(a), x_ρ(b)] = x_{α+ρ}(ε a b)` for some `ε ∈ k`. -/
theorem exists_commutator_rootPt_add_aux
    (hpair : (weylRootDatum I hred hT).coroot α ρ = -1)
    (hno : ∀ i j : ℕ, 0 < i → 0 < j → (i, j) ≠ (1, 1) →
      (i : ℤ) • α + (j : ℤ) • ρ ∉ rootSet I hT.isTorus) :
    ∃ ε : k, ∀ a b : k, rootPt I hred hT hα a * rootPt I hred hT hρ b *
      (rootPt I hred hT hα a)⁻¹ * (rootPt I hred hT hρ b)⁻¹ =
        rootPt I hred hT hsum (ε * a * b) := by
  have hne : ρ ≠ α := by
    rintro rfl
    have h2 := (weylRootDatum I hred hT).coroot_self hρ
    rw [hpair] at h2
    omega
  have hne' : ρ ≠ -α := by
    rintro rfl
    exact hsum.1 (add_neg_cancel _)
  obtain ⟨c, hc, hcα, hcρ⟩ := exists_cochar_pos_pos I hred hT hα hρ hne hne'
  obtain ⟨N, αs, hfam, hinj, hall⟩ := exists_posRootFamily I hT c hc
  obtain ⟨f, hf1, hf2⟩ :=
    commutator_rootPt_of_family I hred hT hα hρ c hc hcα hcρ αs hfam hinj hall
  obtain ⟨i₀, hi₀⟩ := hall (α + ρ) hsum (by rw [map_add]; exact add_pos hcα hcρ)
  -- every monomial of every `f i` is `X₀ X₁`, and then `αs i = α + ρ`
  have key : ∀ i, ∀ d ∈ (f i).support, d 0 = 1 ∧ d 1 = 1 ∧ αs i = α + ρ := by
    intro i d hd
    obtain ⟨h0, h1, hw⟩ := hf2 i d hd
    have hmem := (hfam i).1
    by_contra hcon
    have h11 : (d 0, d 1) ≠ (1, 1) := by
      intro he
      apply hcon
      have e0 : d 0 = 1 := congrArg Prod.fst he
      have e1 : d 1 = 1 := congrArg Prod.snd he
      refine ⟨e0, e1, ?_⟩
      rw [← hw, e0, e1]; simp
    exact hno _ _ h0 h1 h11 (hw ▸ hmem)
  have hzero : ∀ i, i ≠ i₀ → f i = 0 := by
    intro i hi
    by_contra hf
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hf
    obtain ⟨-, -, h⟩ := key i d (MvPolynomial.mem_support_iff.2 hd)
    exact hi (hinj (h.trans hi₀.symm))
  refine ⟨∑ d ∈ (f i₀).support, (f i₀).coeff d, fun a b => ?_⟩
  rw [hf1, ofFn_prod_eq_of_forall_ne _ i₀ (fun i hi => by
      rw [hzero i hi, map_zero, rootPt_zero])]
  have hα' : αs i₀ = α + ρ := hi₀
  have hev : MvPolynomial.eval ![a, b] (f i₀) = (∑ d ∈ (f i₀).support, (f i₀).coeff d) * a * b := by
    rw [MvPolynomial.eval_eq', Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨h0, h1, -⟩ := key i₀ d hd
    simp [Fin.prod_univ_two, h0, h1, mul_assoc]
  rw [hev]
  exact rootPt_congr_root I hred hT hα' _ _ _

include hsum in
/-- **Commutator with a single sum root.** In the `A₂` configuration (`α, ρ, α + ρ` roots,
`⟨ρ, α^∨⟩ = -1`, and no other `iα + jρ` with `i, j > 0` a root) there is `ε ∈ kˣ` with
`[x_α(a), x_ρ(b)] = x_{α+ρ}(ε a b)` for all `a, b ∈ k`.

The nonvanishing of `ε`: otherwise `U_α` and, after conjugating by a representative `n_α(1)` of `s_α`,
`U_{-α}` commute with `U_ρ`, hence so does `α^∨(r) = n_α(r) n_α(1)⁻¹`, contradicting that
`α^∨(r)` scales `x_ρ` by `r^{-1}`. -/
theorem exists_commutator_rootPt_add
    (hpair : (weylRootDatum I hred hT).coroot α ρ = -1)
    (hno : ∀ i j : ℕ, 0 < i → 0 < j → (i, j) ≠ (1, 1) →
      (i : ℤ) • α + (j : ℤ) • ρ ∉ rootSet I hT.isTorus) :
    ∃ ε : k, ε ≠ 0 ∧ ∀ a b : k, rootPt I hred hT hα a * rootPt I hred hT hρ b *
      (rootPt I hred hT hα a)⁻¹ * (rootPt I hred hT hρ b)⁻¹ =
        rootPt I hred hT hsum (ε * a * b) := by
  obtain ⟨ε, hε⟩ := exists_commutator_rootPt_add_aux I hred hT hα hρ hsum hpair hno
  refine ⟨ε, ?_, hε⟩
  intro hε0
  set D := weylRootDatum I hred hT with hD
  have hcomm : ∀ a b : k, Commute (rootPt I hred hT hα a) (rootPt I hred hT hρ b) := by
    intro a b
    have h := hε a b
    rw [hε0, zero_mul, zero_mul, rootPt_zero] at h
    exact (commutatorElement_eq_one_iff_commute (g₁ := rootPt I hred hT hα a)
      (g₂ := rootPt I hred hT hρ b)).1 h
  -- `U_α` commutes with `U_{α+ρ}`
  have hcomm2 : ∀ a b : k, Commute (rootPt I hred hT hα a) (rootPt I hred hT hsum b) := by
    intro a b
    have hne : α + ρ ≠ α := fun h => hρ.1 (add_eq_left.1 h)
    have hne' : α + ρ ≠ -α := by
      intro h
      have h1 := congrArg (D.coroot α) h
      rw [map_add, hpair, D.coroot_self hα, map_neg, D.coroot_self hα] at h1
      omega
    have hno' : ∀ i j : ℕ, 0 < i → 0 < j →
        (i : ℤ) • α + (j : ℤ) • (α + ρ) ∉ rootSet I hT.isTorus := by
      intro i j hi hj
      have h := hno (i + j) j (by omega) hj (by simp only [ne_eq, Prod.mk.injEq]; omega)
      have e : (((i + j : ℕ) : ℤ)) • α + (j : ℤ) • ρ = (i : ℤ) • α + (j : ℤ) • (α + ρ) := by
        push_cast; simp only [smul_add, add_smul]; abel
      rwa [e] at h
    exact (commutatorElement_eq_one_iff_commute (g₁ := rootPt I hred hT hα a)
      (g₂ := rootPt I hred hT hsum b)).1
      (commutator_rootPt_eq_one I hred hT hα hsum hne hne' hno' a b)
  -- the Weyl element
  obtain ⟨c, hc, hm, hms, hsx, hrest⟩ := exists_steinM_weyl I hred hT hα
  set n : normaliserPoints k I := ⟨steinM I hred hT hα c 1, hm⟩ with hn
  set w : WeylGroup k I := QuotientGroup.mk n with hw
  have hw1 : w • α = -α := by
    rw [hsx, D.coroot_self hα]; simp only [two_smul]; abel
  have hw2 : w • ρ = α + ρ := by
    rw [hsx, hpair]; simp only [neg_smul, one_smul, sub_neg_eq_add]; abel
  have hw3 : w • (α + ρ) = ρ := by
    rw [hsx, map_add, hpair, D.coroot_self hα]
    have e : (2 + -1 : ℤ) = 1 := by norm_num
    rw [e, one_smul]; abel
  obtain ⟨c0, hc0, h0⟩ := exists_conj_rootPt_of_smul_eq I hred hT hα (neg_mem_rootSet I hred hT hα)
    n hw1
  obtain ⟨c2, hc2, h2⟩ := exists_conj_rootPt_of_smul_eq I hred hT hsum hρ n hw3
  have hcn : ∀ s b : k, Commute (rootPt I hred hT (neg_mem_rootSet I hred hT hα) s)
      (rootPt I hred hT hρ b) := by
    intro s b
    have e1 : rootPt I hred hT (neg_mem_rootSet I hred hT hα) s =
        n.1 * rootPt I hred hT hα (s / c0) * n.1⁻¹ := by
      rw [h0, mul_div_cancel₀ _ hc0]
    have e2 : rootPt I hred hT hρ b =
        n.1 * rootPt I hred hT hsum (b / c2) * n.1⁻¹ := by
      rw [h2, mul_div_cancel₀ _ hc2]
    rw [e1, e2]
    have := (hcomm2 (s / c0) (b / c2)).map (MulAut.conj n.1)
    simpa only [MulAut.conj_apply] using this
  -- `α^∨(r)` commutes with `U_ρ`
  obtain ⟨γ, hγ, hγα⟩ := exists_cocharLatticeOf_eq I hT.isTorus (D.coroot α)
  have hcoroot : ∀ (r : kˣ) (b : k), Commute (cocharEval (k := k) γ r) (rootPt I hred hT hρ b) := by
    intro r b
    have hMt : ∀ t : kˣ, Commute (steinM I hred hT hα c t) (rootPt I hred hT hρ b) := by
      intro t
      unfold steinM steinY
      exact ((hcomm _ b).mul_left (hcn _ b)).mul_left (hcomm _ b)
    rw [← steinM_mul_inv_steinM_one I hred hT hα c hm hms hγ hγα r]
    exact (hMt r).mul_left (hMt 1).inv_left
  -- `α^∨(r)` scales `x_ρ` by `r⁻¹`
  classical
  have hinf : Infinite k := IsAlgClosed.instInfinite
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset k)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  set r : kˣ := Units.mk0 x hx.1 with hr
  have h1 := hcoroot r 1
  have h2 : cocharEval (k := k) γ r * rootPt I hred hT hρ 1 * (cocharEval (k := k) γ r)⁻¹ =
      rootPt I hred hT hρ ((r : k) ^ (cocharLatticeOf I γ hγ ρ) * 1) := by
    rw [torusPt_mul_rootPt_mul_inv I hred hT hρ _ (cocharEval_kills I γ hγ r),
      torusPtChar_cocharEval I γ hγ r ρ]
  rw [h1.eq, mul_inv_cancel_right] at h2
  have h3 := rootPt_injective I hred hT hρ h2
  rw [hγα, hpair, mul_one] at h3
  have h4 : (r : k) = 1 := by
    have : (r : k) ^ (-1 : ℤ) = 1 := h3.symm
    simpa using this
  exact hx.2 h4

include hsum in
/-- **Commutator with a single sum root, root-theoretic form.** If `α, ρ, α + ρ` are roots,
`ρ - α` is not a root and no `iα + jρ` with `i, j > 0`, `(i, j) ≠ (1, 1)` is a root, then
`⟨ρ, α^∨⟩ = -1` (the `α`-string through `ρ` is `ρ, ρ + α`), so the `A₂` commutator formula holds
with no pairing hypothesis. -/
theorem exists_commutator_rootPt_add'
    (hsub : ρ - α ∉ rootSet I hT.isTorus)
    (hno : ∀ i j : ℕ, 0 < i → 0 < j → (i, j) ≠ (1, 1) →
      (i : ℤ) • α + (j : ℤ) • ρ ∉ rootSet I hT.isTorus) :
    ∃ ε : k, ε ≠ 0 ∧ ∀ a b : k, rootPt I hred hT hα a * rootPt I hred hT hρ b *
      (rootPt I hred hT hα a)⁻¹ * (rootPt I hred hT hρ b)⁻¹ =
        rootPt I hred hT hsum (ε * a * b) := by
  refine exists_commutator_rootPt_add I hred hT hα hρ hsum ?_ hno
  let := finite_rootSet_subtype I hT
  have := isReduced_reductiveRootDatum I hred hT
  have hp := (reductiveRootDatum I hred hT).pairing_eq_neg_one_of_string
    (i := ⟨α, hα⟩) (j := ⟨ρ, hρ⟩) ?_ ?_ ?_
  · exact hp
  · exact ⟨⟨α + ρ, hsum⟩, show α + ρ = α + ρ from rfl⟩
  · rintro ⟨l, hl⟩
    exact hsub (by
      have h : (l : CharLattice k I) = ρ - α := hl
      exact h ▸ l.2)
  · rintro ⟨l, hl⟩
    refine hno 2 1 (by norm_num) (by norm_num) (by simp) ?_
    have h : (l : CharLattice k I) = ρ + (2 : ℕ) • α := hl
    have h2 : (2 : ℤ) • α + (1 : ℤ) • ρ = l := by
      rw [h]; simp only [one_smul]; abel
    exact h2 ▸ l.2

end CommutatorUnit

end GroupScheme

end AlgebraicGeometry
