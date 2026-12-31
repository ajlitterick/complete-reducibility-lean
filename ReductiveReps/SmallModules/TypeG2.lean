/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import ReductiveReps.Weights.MajorCount
import ReductiveReps.SmallModules.Linkage
import ReductiveReps.SmallModules.Reduction

/-!
# Linked weights in type `G₂`

Let `G` be semisimple of type `G₂` in characteristic `p`, with a base consisting of the short root `α = i` and the long root `β = j` (`IsG2`, `IsOfDynkinType.exists_isG2`).
The highest short root is `θ = 2 α + β`. The fundamental weights lie in the root lattice (`g2_hasFundamental`).

* `g2_natural`: for `p ≥ 5` the module `L(θ)`: its nonzero weights are the short roots, with multiplicity one, and its trace form is nondegenerate.
* `linkageG2`: for `p ≥ 5` the relation "`L(μ)` is a composition factor of a highest weight module of weight `lam`" has the properties `LinkageG2`.
* `IntVector.LinkageG2.two_mul_le`: let `p ≥ 5` and let `lam` and `μ ≠ lam` be linked weights. Two finite sets of weights which contain `lam` and `μ` and are closed under
  the strings for the short roots, a root system of type `A₂`, have together at least `2 p` elements. This uses `p ∣ ⟨μ, θ^∨⟩ + 6` or
  `2 p ≤ ⟨lam, θ^∨⟩ + ⟨μ, θ^∨⟩ + 10`, and the Casimir operator if `⟨lam, θ^∨⟩ ≤ 3`.
* `exists_hwTwoMul_G2`: `HwTwoMul b p` holds for some base `b`, `p ≠ 2`. For `p = 3` the only weight `lam ≠ 0` with `⟨lam, θ^∨⟩ < p` is `θ`, and `dim L(θ) ≥ 6`.
-/

namespace IntVector

/-- Type `G₂`: weights are integer vectors `u : Fin 3 → ℤ` with sum zero, the short roots are `e i - e j`. A finite set of weights which is closed under the strings for the
short roots and contains the weight with labels `a, c` has at least `C(x + 2, 2)` elements, `x = 2 a + 3 c`. -/
theorem card_ge_shortRoots {S : Finset (Fin 3 → ℤ)} (hS : StringClosed Finset.univ (S : Set (Fin 3 → ℤ))) {u : Fin 3 → ℤ} (hu : u ∈ S) {a c : ℕ}
    (h1 : u 0 - u 1 = 2 * a + 3 * c) (h2 : u 1 - u 2 = -a) : (2 * a + 3 * c + 1) * (2 * a + 3 * c + 2) ≤ 2 * S.card := by
  have := card_ge_of_stringClosed_three (by simp) hS hu (i := 0) (m := 2) (j := 1) (by decide) (by decide) (by decide) (s := a + 3 * c) (t := a)
    (by push_cast; omega) (by omega)
  nlinarith [Nat.zero_le (a * (a + 3 * c))]

/-- **Linked weights in type `G₂`.** Let `p ≥ 5` be a prime and `μ ≠ lam` linked weights; `m`, `l` are the values of `μ + ρ`, `lam + ρ` on the short coroots. Two finite sets
which contain `lam` and `μ` and are closed under the strings for the short roots have together at least `2 p` elements. -/
theorem LinkageG2.two_mul_le {p : ℕ} {R : (Fin 3 → ℤ) → (Fin 3 → ℤ) → Prop} (h : LinkageG2 p R) (hp : p.Prime) (h5 : 5 ≤ p) {m l : Fin 3 → ℤ} (hR : R m l)
    (hne : m ≠ l) {S T : Finset (Fin 3 → ℤ)} (hS : StringClosed Finset.univ (S : Set (Fin 3 → ℤ))) {u w : Fin 3 → ℤ} (hu : u ∈ S) (hw : w ∈ T)
    (hu1 : u 0 - u 1 = l 0 - 5) (hu2 : u 1 - u 2 = l 1 + 1) : 2 * p ≤ S.card + T.card := by
  have := Fact.mk hp
  have hm := h.sum_left hR
  have hl := h.sum_right hR
  have dm := h.dom_left hR
  have dl := h.dom_right hR
  have tm := h.three_dvd_left hR
  have tl := h.three_dvd_right hR
  have hle := h.first_le hR
  have hcas := h.casimir hR
  have hm' := hm
  have hl' := hl
  rw [Fin.sum_univ_three] at hm' hl'
  -- the labels `a, c` of `lam` and `a', c'` of `μ`
  obtain ⟨a, ha⟩ : ∃ a : ℕ, l 1 = -a - 1 := ⟨(-l 1 - 1).toNat, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, l 0 = 2 * a + 3 * c + 5 := ⟨((l 0 - 5 - 2 * a) / 3).toNat, by omega⟩
  obtain ⟨a', ha'⟩ : ∃ a : ℕ, m 1 = -a - 1 := ⟨(-m 1 - 1).toNat, by omega⟩
  obtain ⟨c', hc'⟩ : ∃ c : ℕ, m 0 = 2 * a' + 3 * c + 5 := ⟨((m 0 - 5 - 2 * a') / 3).toNat, by omega⟩
  have k1 := card_ge_shortRoots hS hu (a := a) (c := c) (by omega) (by omega)
  have hT1 : 1 ≤ T.card := Finset.card_pos.2 ⟨w, hw⟩
  have hn : ¬ (a' = a ∧ c' = c) := fun ⟨e1, e2⟩ => hne (funext fun i => by fin_cases i <;> simp <;> omega)
  have hlink : p ∣ 2 * a' + 3 * c' + 6 ∨ 2 * p ≤ (2 * a + 3 * c) + (2 * a' + 3 * c') + 10 := by
    rcases h.exists_perm h5 hR with hd | ⟨s, hs, σ, hσ⟩
    · left; zify; convert hd using 1; rw [hc']; ring
    · right; have := two_mul_le_of_perm hp h5 hm hl tm tl dm dl hne hs hσ; omega
  have h72 : ¬ (p : ℤ) ∣ 36 * 2 := fun hd => by
    have hd' : p ∣ 2 ^ 3 * 3 ^ 2 := by zify; convert hd using 1; norm_num
    rcases hp.dvd_mul.1 hd' with h6 | h6 <;> have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h6) <;> omega
  have hbound : 2 * p ≤ 2 * (2 * a + 3 * c) + 12 := by
    rcases hlink with hd | hd
    · have := Nat.le_of_dvd (by omega) hd; omega
    · omega
  rcases Nat.lt_or_ge (2 * a + 3 * c) 6 with hx | hx
  swap
  · obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le hx
    rw [hz] at k1 hbound
    nlinarith
  -- the weights with `x ≤ 5`
  rcases (show a = 0 ∧ c = 0 ∨ a = 1 ∧ c = 0 ∨ a = 0 ∧ c = 1 ∨ a = 2 ∧ c = 0 ∨ a = 1 ∧ c = 1 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · omega
  · -- `lam = θ` and `μ = 0`
    obtain ⟨rfl, rfl⟩ : a' = 0 ∧ c' = 0 := by omega
    refine absurd (Dvd.dvd.mul_right ?_ 2) h72
    convert hcas using 1
    rw [Fin.sum_univ_three, Fin.sum_univ_three, show l 2 = -5 by omega, show m 2 = -4 by omega, ha, hc, ha', hc']
    norm_num
  · -- `⟨lam, θ^∨⟩ = 3`, and `μ = 0` or `μ = θ`
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : a' = 0 ∧ c' = 0 ∨ a' = 1 ∧ c' = 0 := by omega
    · refine absurd ?_ h72
      convert hcas using 1
      rw [Fin.sum_univ_three, Fin.sum_univ_three, show l 2 = -7 by omega, show m 2 = -4 by omega, ha, hc, ha', hc']
      norm_num
    · refine absurd (Dvd.dvd.mul_right ?_ 2) h72
      convert hcas using 1
      rw [Fin.sum_univ_three, Fin.sum_univ_three, show l 2 = -7 by omega, show m 2 = -5 by omega, ha, hc, ha', hc']
      norm_num
  · -- `⟨lam, θ^∨⟩ = 4` and `⟨μ, θ^∨⟩ ≤ 3`
    have h6 : ¬ p ∣ 2 * a' + 3 * c' + 6 := fun hd => by
      have h7 : 2 * a' + 3 * c' + 6 = 6 ∨ 2 * a' + 3 * c' + 6 = 8 ∨ 2 * a' + 3 * c' + 6 = 9 := by omega
      have h8 : p ∣ 2 ^ 3 * 3 ^ 2 := by
        rcases h7 with h7 | h7 | h7 <;> rw [h7] at hd <;> exact hd.trans (by norm_num)
      rcases hp.dvd_mul.1 h8 with h9 | h9 <;> have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h9) <;> omega
    have h7 : 2 * a' + 3 * c' = 0 ∨ 2 * a' + 3 * c' = 2 ∨ 2 * a' + 3 * c' = 3 := by omega
    have := hlink.resolve_left h6
    omega
  · omega

end IntVector

universe u

open CategoryTheory AlgebraicGeometry TensorProduct ReflectionParabolic RootPairing.G2 IntVector

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {V : Type*} [AddCommGroup V] [Module k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V}

/-- The short roots `2 α + β`, `- α`, `- (α + β)` with sum zero, for the short simple root `α` and the long simple root `β` in type `G₂`. -/
noncomputable def g2E (α β : CharLattice k I) : Fin 3 → CharLattice k I := ![(2 : ℤ) • α + β, -α, -(α + β)]

variable {b : (reductiveRootDatum I hred hT).Base}

section

variable {i j : rootSet I hT.isTorus}

/-- `IsG2Base` for the root datum of `G`, without the instances. -/
def IsG2 (b : (reductiveRootDatum I hred hT).Base) (i j : rootSet I hT.isTorus) : Prop :=
  haveI := isReduced_reductiveRootDatum I hred hT
  haveI := finite_rootSet_subtype I hT
  IsG2Base b i j

/-- A group of type `G₂` has a base as in `IsG2`. -/
theorem IsOfDynkinType.exists_isG2 (hG : IsOfDynkinType I hred hT .G2) : ∃ (b : (reductiveRootDatum I hred hT).Base) (i j : rootSet I hT.isTorus), IsG2 b i j :=
  hG.exists_isG2Base

variable (h : IsG2 b i j)

include h

/-- The values of the simple coroots at the simple roots. -/
theorem g2_cor : cor hred hT i.1 i.1 = 2 ∧ cor hred hT j.1 j.1 = 2 ∧ cor hred hT i.1 j.1 = -3 ∧ cor hred hT j.1 i.1 = -1 :=
  ⟨cor_self hred hT i.2, cor_self hred hT j.2, h.3, h.4⟩

theorem g2_support (l : rootSet I hT.isTorus) : l ∈ b.support ↔ l = i ∨ l = j := h.1 l

theorem g2_ne : i ≠ j := h.2

theorem g2_sum {M : Type*} [AddCommMonoid M] (f : rootSet I hT.isTorus → M) : ∑ l ∈ b.support, f l = f i + f j := by
  classical
  have : b.support = {i, j} := by ext l; rw [g2_support h, Finset.mem_insert, Finset.mem_singleton]
  rw [this, Finset.sum_pair (g2_ne h)]

theorem g2_card : b.support.card = 2 := by rw [Finset.card_eq_sum_ones, g2_sum h]

/-- A weight is determined by its labels. -/
theorem g2_ext (hss : IsSemisimpleGroup I hred hT) {x y : CharLattice k I} (h1 : cor hred hT i.1 x = cor hred hT i.1 y) (h2 : cor hred hT j.1 x = cor hred hT j.1 y) :
    x = y := by
  rw [← sub_eq_zero]
  refine eq_zero_of_labels_of_isSemisimple (b := b) hss fun l hl => ?_
  change cor hred hT l.1 (x - y) = 0
  rw [map_sub]
  rcases (g2_support h l).1 hl with rfl | rfl <;> omega

/-- The short roots of `G₂` as a short family, with their coroots. -/
theorem g2_family (hss : IsSemisimpleGroup I hred hT) : IsShortFamily hred hT 3 (g2E i.1 j.1) ∧
    ∀ x, cor hred hT (g2E i.1 j.1 0) x = 2 * cor hred hT i.1 x + 3 * cor hred hT j.1 x ∧ cor hred hT (g2E i.1 j.1 1) x = -cor hred hT i.1 x ∧
      cor hred hT (g2E i.1 j.1 2) x = -(cor hred hT i.1 x + 3 * cor hred hT j.1 x) := by
  let := isReduced_reductiveRootDatum I hred hT
  let := finite_rootSet_subtype I hT
  have := free_charLattice I hT.isTorus
  have hB : IsG2Base b i j := h
  have hroots := RootPairing.G2.mem_range_root_iff hB
  have hmem : ∀ v : CharLattice k I, v ∈ rootSet I hT.isTorus ↔ v ∈ RootPairing.G2.positiveRoots i.1 j.1 ∨ -v ∈ RootPairing.G2.positiveRoots i.1 j.1 := fun v =>
    ⟨fun hv => (hroots v).1 ⟨⟨v, hv⟩, rfl⟩, fun hv => by obtain ⟨l, rfl⟩ := (hroots v).2 hv; exact l.2⟩
  have hij : cor hred hT i.1 j.1 = -3 := hB.pairing_long_short
  have hji : cor hred hT j.1 i.1 = -1 := hB.pairing_short_long
  have hii := cor_self hred hT i.2
  have hjj := cor_self hred hT j.2
  -- the coroots of the short roots
  have s1 : (weylRootDatum I hred hT).s j.1 • i.1 = i.1 + j.1 := by
    rw [(weylRootDatum I hred hT).s_smul j.2]; change _ - cor hred hT j.1 i.1 • _ = _; rw [hji]; module
  have m1 : i.1 + j.1 ∈ rootSet I hT.isTorus := by rw [← s1]; exact smul_mem_rootSet I hT.isTorus _ i.2
  have c1 : ∀ x, cor hred hT (i.1 + j.1) x = cor hred hT i.1 x + 3 * cor hred hT j.1 x := fun x => by
    rw [← s1, cor_smul _ i.2, (weylRootDatum I hred hT).s_inv_smul j.2, (weylRootDatum I hred hT).s_smul j.2, map_sub, map_zsmul, hij, smul_eq_mul]; ring
  have s2 : (weylRootDatum I hred hT).s i.1 • (i.1 + j.1) = (2 : ℤ) • i.1 + j.1 := by
    rw [(weylRootDatum I hred hT).s_smul i.2]; change _ - cor hred hT i.1 _ • _ = _; rw [map_add, hij, hii]; module
  have m2 : (2 : ℤ) • i.1 + j.1 ∈ rootSet I hT.isTorus := by rw [← s2]; exact smul_mem_rootSet I hT.isTorus _ m1
  have c2 : ∀ x, cor hred hT ((2 : ℤ) • i.1 + j.1) x = 2 * cor hred hT i.1 x + 3 * cor hred hT j.1 x := fun x => by
    rw [← s2, cor_smul _ m1, (weylRootDatum I hred hT).s_inv_smul i.2, (weylRootDatum I hred hT).s_smul i.2, map_sub, map_zsmul, c1, c1, hii, hji, smul_eq_mul]
    ring
  have c3 : ∀ x, cor hred hT (-i.1) x = -cor hred hT i.1 x := IsShortFamily.cor_neg i.2
  have c4 : ∀ x, cor hred hT (-(i.1 + j.1)) x = -(cor hred hT i.1 x + 3 * cor hred hT j.1 x) := fun x => by rw [IsShortFamily.cor_neg m1, c1]
  set e : Fin 3 → CharLattice k I := g2E i.1 j.1
  have e0 : e 0 = (2 : ℤ) • i.1 + j.1 := rfl
  have e1 : e 1 = -i.1 := rfl
  have e2 : e 2 = -(i.1 + j.1) := rfl
  have hpos : ∀ v, v ∈ RootPairing.G2.positiveRoots i.1 j.1 ↔ v = i.1 ∨ v = j.1 ∨ v = i.1 + j.1 ∨ v = (2 : ℤ) • i.1 + j.1 ∨ v = (3 : ℤ) • i.1 + j.1 ∨
      v = (3 : ℤ) • i.1 + (2 : ℤ) • j.1 := fun v => by
    simp only [RootPairing.G2.positiveRoots, Set.mem_insert_iff, Set.mem_singleton_iff, ← natCast_zsmul]
    norm_num
  have hin : ∀ v, (v = i.1 ∨ v = j.1 ∨ v = i.1 + j.1 ∨ v = (2 : ℤ) • i.1 + j.1 ∨ v = (3 : ℤ) • i.1 + j.1 ∨ v = (3 : ℤ) • i.1 + (2 : ℤ) • j.1) →
      v ∈ rootSet I hT.isTorus ∧ -v ∈ rootSet I hT.isTorus := fun v hv => by
    have := (hmem v).2 (.inl ((hpos v).2 hv))
    exact ⟨this, neg_mem_rootSet I hred hT this⟩
  refine ⟨⟨.inr rfl, fun a => ?_, fun a c => ?_, fun a c hac => ?_, fun a c hac => ?_, fun g hg => ?_, fun x hx => ?_⟩, fun x => ⟨c2 x, by rw [e1, c3], by rw [e2, c4]⟩⟩
  · fin_cases a
    · exact m2
    · exact neg_mem_rootSet I hred hT i.2
    · exact neg_mem_rootSet I hred hT m1
  · fin_cases a <;> fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, e0, e1, e2, c2, c3, c4, map_add, map_neg, map_zsmul, hij, hji, hii, hjj] <;> simp
  · fin_cases a <;> fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, e0, e1, e2, ne_eq, not_true_eq_false] at hac ⊢
    · convert (hin ((3 : ℤ) • i.1 + j.1) (by simp)).1 using 1; module
    · convert (hin ((3 : ℤ) • i.1 + (2 : ℤ) • j.1) (by simp)).1 using 1; module
    · convert (hin ((3 : ℤ) • i.1 + j.1) (by simp)).2 using 1; module
    · convert (hin j.1 (by simp)).1 using 1; module
    · convert (hin ((3 : ℤ) • i.1 + (2 : ℤ) • j.1) (by simp)).2 using 1; module
    · convert (hin j.1 (by simp)).2 using 1; module
  · fin_cases a <;> fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, e0, e1, e2, ne_eq, not_true_eq_false] at hac ⊢
    · convert (hin (i.1 + j.1) (by simp)).1 using 1; module
    · convert (hin i.1 (by simp)).1 using 1; module
    · convert (hin (i.1 + j.1) (by simp)).1 using 1; module
    · convert (hin ((2 : ℤ) • i.1 + j.1) (by simp)).2 using 1; module
    · convert (hin i.1 (by simp)).1 using 1; module
    · convert (hin ((2 : ℤ) • i.1 + j.1) (by simp)).2 using 1; module
  · have key : ∀ v, v ∈ RootPairing.G2.positiveRoots i.1 j.1 → (∃ i, v = e i ∨ v = -e i) ∨ ∃ i j, i ≠ j ∧ v = e i - e j := fun v hv => by
      rcases (hpos v).1 hv with rfl | rfl | rfl | rfl | rfl | rfl
      · exact .inl ⟨1, .inr (by rw [e1]; module)⟩
      · exact .inr ⟨1, 2, by decide, by rw [e1, e2]; module⟩
      · exact .inl ⟨2, .inr (by rw [e2]; module)⟩
      · exact .inl ⟨0, .inl rfl⟩
      · exact .inr ⟨0, 1, by decide, by rw [e0, e1]; module⟩
      · exact .inr ⟨0, 2, by decide, by rw [e0, e2]; module⟩
    rcases (hmem g).1 hg with h1 | h1
    · exact (key g h1).imp id .inl
    · rcases key _ h1 with ⟨a, h2 | h2⟩ | ⟨a, c, hac, h2⟩
      · exact .inl ⟨a, .inr (by rw [← h2, neg_neg])⟩
      · exact .inl ⟨a, .inl (neg_injective h2)⟩
      · exact .inr (.inl ⟨c, a, hac.symm, neg_injective (by rw [h2]; abel)⟩)
  · have a1 := hx 1
    have a2 := hx 2
    rw [e1, c3] at a1
    rw [e2, c4] at a2
    exact g2_ext h hss (by rw [map_zero]; omega) (by rw [map_zero]; omega)

/-- The first short root is dominant. -/
theorem g2_nonneg : ∀ l ∈ b.support, 0 ≤ cor hred hT l.1 (g2E i.1 j.1 0) := fun l hl => by
  obtain ⟨h1, h2, h3, h4⟩ := g2_cor h
  change 0 ≤ cor hred hT l.1 ((2 : ℤ) • i.1 + j.1)
  rw [map_add, map_zsmul, smul_eq_mul]
  rcases (g2_support h l).1 hl with rfl | rfl <;> omega

/-- In type `G₂` the fundamental weights are roots. -/
theorem g2_hasFundamental : HasFundamental b := fun c => by
  obtain ⟨h1, h2, h3, h4⟩ := g2_cor h
  refine ⟨c ⟨i, (g2_support h _).2 (.inl rfl)⟩ • ((2 : ℤ) • i.1 + j.1) + c ⟨j, (g2_support h _).2 (.inr rfl)⟩ • ((3 : ℤ) • i.1 + (2 : ℤ) • j.1), fun ⟨l, hl⟩ => ?_⟩
  change cor hred hT l.1 _ = _
  simp only [map_add, map_zsmul, smul_eq_mul]
  rcases (g2_support h l).1 hl with rfl | rfl
  · rw [h1, h3]; ring
  · rw [h2, h4]; ring

/-- Sums of simple roots and their labels. -/
theorem g2_posCone {x : CharLattice k I} (hx : x ∈ posCone b) :
    ∃ m n : ℤ, 0 ≤ m ∧ 0 ≤ n ∧ x = m • i.1 + n • j.1 ∧ cor hred hT i.1 x = 2 * m - 3 * n ∧ cor hred hT j.1 x = 2 * n - m := by
  obtain ⟨h1, h2, h3, h4⟩ := g2_cor h
  suffices h0 : ∃ m n : ℤ, 0 ≤ m ∧ 0 ≤ n ∧ x = m • i.1 + n • j.1 by
    obtain ⟨m, n, hm, hn, rfl⟩ := h0
    refine ⟨m, n, hm, hn, rfl, ?_, ?_⟩
    · rw [map_add, map_zsmul, map_zsmul, h1, h3, smul_eq_mul, smul_eq_mul]; ring
    · rw [map_add, map_zsmul, map_zsmul, h2, h4, smul_eq_mul, smul_eq_mul]; ring
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    rcases (g2_support h l).1 hl with rfl | rfl
    · exact ⟨1, 0, by norm_num, le_rfl, by module⟩
    · exact ⟨0, 1, le_rfl, by norm_num, by module⟩
  | zero => exact ⟨0, 0, le_rfl, le_rfl, by module⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, n, hm, hn, rfl⟩ := hx
    obtain ⟨m', n', hm', hn', rfl⟩ := hy
    exact ⟨m + m', n + n', by omega, by omega, by module⟩

/-- Dominant weights in terms of the labels. -/
theorem g2_dominant {x : CharLattice k I} : Dominant b x ↔ 0 ≤ cor hred hT i.1 x ∧ 0 ≤ cor hred hT j.1 x := by
  constructor
  · exact fun hx => ⟨hx _ ((g2_support h _).2 (.inl rfl)), hx _ ((g2_support h _).2 (.inr rfl))⟩
  · rintro ⟨h1, h2⟩ l hl
    rcases (g2_support h l).1 hl with rfl | rfl
    exacts [h1, h2]

variable (hred hT) in
omit h in
/-- The weight with labels `a`, `c` as an integer vector `(a + 2 c, - a - c, - c)` with sum zero. The short roots are the differences of two unit vectors. -/
noncomputable def g2U (α β x : CharLattice k I) : Fin 3 → ℤ :=
  ![cor hred hT α x + 2 * cor hred hT β x, -cor hred hT α x - cor hred hT β x, -cor hred hT β x]

/-- A saturated set of weights in coordinates. -/
theorem g2_stringClosed (hss : IsSemisimpleGroup I hred hT) {S : Set (CharLattice k I)} (hS : (reductiveRootDatum I hred hT).IsSaturatedSet S) :
    StringClosed Finset.univ (g2U hred hT i.1 j.1 '' S) := by
  obtain ⟨he, hc⟩ := g2_family h hss
  obtain ⟨h1, h2, h3, h4⟩ := g2_cor h
  have key : ∀ g ∈ rootSet I hT.isTorus, ∀ x ∈ S, ∀ n : ℤ, 0 ≤ n → n ≤ cor hred hT g x → ∀ z : Fin 3 → ℤ,
      (z = g2U hred hT i.1 j.1 x - n • g2U hred hT i.1 j.1 g) → z ∈ g2U hred hT i.1 j.1 '' S := by
    rintro g hg x hx n hn hle z rfl
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    refine ⟨x - n • g, hS x hx ⟨g, hg⟩ n hle, ?_⟩
    funext s
    fin_cases s <;> simp [g2U] <;> ring
  have u0 : g2U hred hT i.1 j.1 (g2E i.1 j.1 0) = ![1, -1, 0] := by
    funext s; fin_cases s <;> simp [g2U, g2E, h1, h2, h3, h4]
  have u1 : g2U hred hT i.1 j.1 (g2E i.1 j.1 1) = ![0, 1, -1] := by
    funext s; fin_cases s <;> simp [g2U, g2E, h1, h4]
  have u2 : g2U hred hT i.1 j.1 (g2E i.1 j.1 2) = ![-1, 0, 1] := by
    funext s; fin_cases s <;> simp [g2U, g2E, h1, h2, h3, h4]
  have un : ∀ x, g2U hred hT i.1 j.1 (-x) = -g2U hred hT i.1 j.1 x := fun x => by funext s; fin_cases s <;> simp [g2U] <;> ring
  rintro _ ⟨x, hx, rfl⟩ s - t - hst n hn hle
  obtain ⟨c0, c1, c2⟩ := hc x
  have n0 := (IsShortFamily.cor_neg (hred := hred) (he.mem 0) x).trans (congrArg _ c0)
  have n1 := (IsShortFamily.cor_neg (hred := hred) (he.mem 1) x).trans (congrArg _ c1)
  have n2 := (IsShortFamily.cor_neg (hred := hred) (he.mem 2) x).trans (congrArg _ c2)
  have m0 := neg_mem_rootSet I hred hT (he.mem 0)
  have m1 := neg_mem_rootSet I hred hT (he.mem 1)
  have m2 := neg_mem_rootSet I hred hT (he.mem 2)
  fin_cases s <;> fin_cases t <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ne_eq, not_true_eq_false] at hst hle ⊢ <;>
    simp [g2U] at hle
  · exact key _ (he.mem 0) x hx n hn (by rw [c0]; omega) _ (by rw [u0]; funext l; fin_cases l <;> simp [move])
  · exact key _ m2 x hx n hn (by rw [n2]; omega) _ (by rw [un, u2]; funext l; fin_cases l <;> simp [move])
  · exact key _ m0 x hx n hn (by rw [n0]; omega) _ (by rw [un, u0]; funext l; fin_cases l <;> simp [move])
  · exact key _ (he.mem 1) x hx n hn (by rw [c1]; omega) _ (by rw [u1]; funext l; fin_cases l <;> simp [move])
  · exact key _ (he.mem 2) x hx n hn (by rw [c2]; omega) _ (by rw [u2]; funext l; fin_cases l <;> simp [move])
  · exact key _ m1 x hx n hn (by rw [n1]; omega) _ (by rw [un, u1]; funext l; fin_cases l <;> simp [move])

/-- The set of weights is stable under `-1`. -/
theorem g2_neg [FiniteDimensional k V] (hss : IsSemisimpleGroup I hred hT) {x : CharLattice k I} (hx : wt I ρ x ≠ ⊥) : wt I ρ (-x) ≠ ⊥ := by
  obtain ⟨he, hc⟩ := g2_family h hss
  obtain ⟨h1, h2, h3, h4⟩ := g2_cor h
  have := wt_refl_ne_bot hred hT j.2 (wt_refl_ne_bot hred hT (he.mem 0) hx)
  convert this using 2
  refine g2_ext h hss ?_ ?_ <;> rw [(hc x).1] <;>
    simp only [g2E, Matrix.cons_val_zero, map_sub, map_neg, map_zsmul, map_add, smul_eq_mul, h1, h2, h3, h4] <;> ring

/-- The weights of a module in coordinates, if they are saturated. -/
theorem g2_exists_finset [FiniteDimensional k V] (hss : IsSemisimpleGroup I hred hT) (hS : (reductiveRootDatum I hred hT).IsSaturatedSet {μ | wt I ρ μ ≠ ⊥}) :
    ∃ S : Finset (Fin 3 → ℤ), StringClosed Finset.univ (S : Set (Fin 3 → ℤ)) ∧ (∀ z ∈ S, -z ∈ S) ∧ S.card ≤ Module.finrank k V ∧
      ∀ μ, wt I ρ μ ≠ ⊥ → g2U hred hT i.1 j.1 μ ∈ S := by
  classical
  have hfin : {μ | wt I ρ μ ≠ ⊥}.Finite := finite_weights hT ρ
  refine ⟨hfin.toFinset.image (g2U hred hT i.1 j.1), ?_, fun z hz => ?_, ?_, fun μ hμ => ?_⟩
  · rw [Finset.coe_image, hfin.coe_toFinset]; exact g2_stringClosed h hss hS
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    refine Finset.mem_image.2 ⟨-x, hfin.mem_toFinset.2 (g2_neg h hss (hfin.mem_toFinset.1 hx)), ?_⟩
    funext s; fin_cases s <;> simp [g2U] <;> ring
  · exact Finset.card_image_le.trans (card_le_finrank hT _ fun μ hμ => hfin.mem_toFinset.1 hμ)
  · exact Finset.mem_image_of_mem _ (hfin.mem_toFinset.2 hμ)

/-- **The module of dimension six or seven for `G₂`.** Its nonzero weights are the short roots, with multiplicity one, and its trace form is nondegenerate for
`p ≥ 5`. -/
theorem g2_natural (hss : IsSemisimpleGroup I hred hT) (p : ℕ) [hp : Fact p.Prime] [CharP k p] (h5 : 5 ≤ p) :
    ∃ (m : ℕ) (σ : Representation k (WithConv (A →ₐ[k] k)) (Fin m → k)) (hσ : IsRational σ), IsHighest b σ (g2E i.1 j.1 0) ∧
      (∀ ν, wt I σ ν ≠ ⊥ → ν = 0 ∨ ∃ s, ν = g2E i.1 j.1 s ∨ ν = -g2E i.1 j.1 s) ∧ hσ.traceForm.Nondegenerate ∧
      wtGram σ I (cor hred hT i.1) (cor hred hT i.1) = 12 ∧ wtGram σ I (cor hred hT j.1) (cor hred hT j.1) = 4 := by
  classical
  obtain ⟨he, hc⟩ := g2_family h hss
  obtain ⟨h1, h2, h3, h4⟩ := g2_cor h
  have hd := g2_nonneg h
  -- the labels of the short roots
  have l0 : cor hred hT i.1 (g2E i.1 j.1 0) = 1 ∧ cor hred hT j.1 (g2E i.1 j.1 0) = 0 := by
    simp only [g2E, Matrix.cons_val_zero, map_zsmul, map_add, smul_eq_mul, h1, h2, h3, h4]; norm_num
  have l1 : cor hred hT i.1 (g2E i.1 j.1 1) = -2 ∧ cor hred hT j.1 (g2E i.1 j.1 1) = 1 := by
    change cor hred hT i.1 (-i.1) = _ ∧ cor hred hT j.1 (-i.1) = _
    rw [map_neg, map_neg, h1, h4]; norm_num
  have l2 : cor hred hT i.1 (g2E i.1 j.1 2) = 1 ∧ cor hred hT j.1 (g2E i.1 j.1 2) = -1 := by
    simp [g2E, h1, h2, h3, h4]
  obtain ⟨m, σ, hσ, hs, hl⟩ := (hasSimple_iff_dominant (b := b)).2 ((g2_dominant h).2 ⟨by omega, by omega⟩ : Dominant b (g2E i.1 j.1 0))
  have hx : cor hred hT (g2E i.1 j.1 0) (g2E i.1 j.1 0) = 2 := cor_self hred hT (he.mem 0)
  have hW' : ∀ ν, wt I σ ν ≠ ⊥ → (cor hred hT i.1 ν = 0 ∧ cor hred hT j.1 ν = 0) ∨ (cor hred hT i.1 ν = 1 ∧ cor hred hT j.1 ν = 0) ∨
      (cor hred hT i.1 ν = -1 ∧ cor hred hT j.1 ν = 0) ∨ (cor hred hT i.1 ν = -2 ∧ cor hred hT j.1 ν = 1) ∨ (cor hred hT i.1 ν = 2 ∧ cor hred hT j.1 ν = -1) ∨
      (cor hred hT i.1 ν = 1 ∧ cor hred hT j.1 ν = -1) ∨ (cor hred hT i.1 ν = -1 ∧ cor hred hT j.1 ν = 1) := fun ν hν => by
    have k1 : ∀ s, cor hred hT (g2E i.1 j.1 s) ν ≤ 2 := fun s => (he.cor_le hl hd hν (he.mem s)).trans hx.le
    have k2 : ∀ s, -cor hred hT (g2E i.1 j.1 s) ν ≤ 2 := fun s => by
      rw [← IsShortFamily.cor_neg (he.mem s)]; exact (he.cor_le hl hd hν (neg_mem_rootSet I hred hT (he.mem s))).trans hx.le
    obtain ⟨c0, c1, c2⟩ := hc ν
    have a0 := k1 0; have a1 := k1 1; have a2 := k1 2; have b0 := k2 0; have b1 := k2 1; have b2 := k2 2
    omega
  have hW : ∀ ν, wt I σ ν ≠ ⊥ → ν = 0 ∨ ∃ s, ν = g2E i.1 j.1 s ∨ ν = -g2E i.1 j.1 s := fun ν hν => by
    rcases hW' ν hν with r | r | r | r | r | r | r
    · exact .inl (g2_ext h hss (by rw [map_zero]; omega) (by rw [map_zero]; omega))
    · exact .inr ⟨0, .inl (g2_ext h hss (by omega) (by omega))⟩
    · exact .inr ⟨0, .inr (g2_ext h hss (by rw [map_neg]; omega) (by rw [map_neg]; omega))⟩
    · exact .inr ⟨1, .inl (g2_ext h hss (by omega) (by omega))⟩
    · exact .inr ⟨1, .inr (g2_ext h hss (by rw [map_neg]; omega) (by rw [map_neg]; omega))⟩
    · exact .inr ⟨2, .inl (g2_ext h hss (by omega) (by omega))⟩
    · exact .inr ⟨2, .inr (g2_ext h hss (by rw [map_neg]; omega) (by rw [map_neg]; omega))⟩
  have hone : ∀ ν, wt I σ ν ≠ ⊥ → ν ≠ 0 → Module.finrank k (wt I σ ν) = 1 := fun ν hν h0 => by
    obtain ⟨w, hw⟩ := exists_dominant_smul b ν
    have r1 := hW' _ (wt_smul_ne_bot w hν)
    have r2 := (g2_dominant h).1 hw
    have r3 : ¬ (cor hred hT i.1 (w • ν) = 0 ∧ cor hred hT j.1 (w • ν) = 0) := fun ⟨q1, q2⟩ => h0 (by
      have : w • ν = 0 := g2_ext h hss (by rw [q1, map_zero]) (by rw [q2, map_zero])
      rw [← inv_smul_smul w ν, this]; exact smul_zero (A := CharLattice k I) w⁻¹)
    exact finrank_wt_eq_one hσ hs hl w (g2_ext h hss (by omega) (by omega))
  -- all short roots are weights
  have hall : ∀ s, wt I σ (g2E i.1 j.1 s) ≠ ⊥ := by
    have n0 := hl.ne_bot
    have n0' := g2_neg h hss n0
    have n2 : wt I σ (g2E i.1 j.1 2) ≠ ⊥ := by
      have := wt_refl_ne_bot hred hT i.2 n0'
      rw [map_neg, l0.1] at this
      have := g2_neg h hss this
      have := wt_refl_ne_bot hred hT i.2 n0
      have := g2_neg h hss this
      convert this using 2
      refine g2_ext h hss ?_ ?_ <;> simp only [map_neg, map_sub, map_zsmul, l0, l2, smul_eq_mul, h1, h4] <;> norm_num
    have n1 : wt I σ (g2E i.1 j.1 1) ≠ ⊥ := by
      have := g2_neg h hss (wt_refl_ne_bot hred hT j.2 (g2_neg h hss n2))
      convert this using 2
      refine g2_ext h hss ?_ ?_ <;> simp only [map_neg, map_sub, map_zsmul, l1, l2, smul_eq_mul, h2, h3] <;> norm_num
    intro s; fin_cases s
    exacts [n0, n1, n2]
  have hG : ∀ y z : CocharLattice k I, wtGram σ I y z = 2 * (y (g2E i.1 j.1 0) * z (g2E i.1 j.1 0) + y (g2E i.1 j.1 1) * z (g2E i.1 j.1 1) + y (g2E i.1 j.1 2) * z (g2E i.1 j.1 2)) := by
    intro y z
    have hne : ∀ {x y : CharLattice k I}, (cor hred hT i.1 x ≠ cor hred hT i.1 y ∨ cor hred hT j.1 x ≠ cor hred hT j.1 y) → x ≠ y := by
      rintro x y h1 rfl; simp at h1
    have hz : ∀ s, g2E i.1 j.1 s ≠ 0 := fun s hs => by
      have := cor_self hred hT (he.mem s); rw [hs, map_zero] at this; omega
    have hzn : ∀ s, -g2E i.1 j.1 s ≠ 0 := fun s hs => hz s (neg_eq_zero.1 hs)
    have l0' : cor hred hT i.1 (-g2E i.1 j.1 0) = -1 ∧ cor hred hT j.1 (-g2E i.1 j.1 0) = 0 := by rw [map_neg, map_neg]; omega
    have l1' : cor hred hT i.1 (-g2E i.1 j.1 1) = 2 ∧ cor hred hT j.1 (-g2E i.1 j.1 1) = -1 := by rw [map_neg, map_neg]; omega
    have l2' : cor hred hT i.1 (-g2E i.1 j.1 2) = -1 ∧ cor hred hT j.1 (-g2E i.1 j.1 2) = 1 := by rw [map_neg, map_neg]; omega
    rw [wtGram_eq_sum ({0, g2E i.1 j.1 0, g2E i.1 j.1 1, g2E i.1 j.1 2, -g2E i.1 j.1 0, -g2E i.1 j.1 1, -g2E i.1 j.1 2} : Finset (CharLattice k I)) fun ν hν => ?_]
    · rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton,
        hone _ (hall 0) (hz 0), hone _ (hall 1) (hz 1), hone _ (hall 2) (hz 2), hone _ (g2_neg h hss (hall 0)) (hzn 0), hone _ (g2_neg h hss (hall 1)) (hzn 1),
        hone _ (g2_neg h hss (hall 2)) (hzn 2)]
      · simp only [map_zero, map_neg]; push_cast; ring
      all_goals
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        and_intros
        all_goals first | exact (hz _).symm | exact (hzn _).symm | exact hne (by omega)
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hW ν hν with r | ⟨s, r⟩
      · exact .inl r
      · fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at r <;> tauto
  have Gii : wtGram σ I (cor hred hT i.1) (cor hred hT i.1) = 12 := by rw [hG]; simp only [l0, l1, l2]; norm_num
  have Gjj : wtGram σ I (cor hred hT j.1) (cor hred hT j.1) = 4 := by rw [hG]; simp only [l0, l1, l2]; norm_num
  have Gij : wtGram σ I (cor hred hT i.1) (cor hred hT j.1) = -6 := by rw [hG]; simp only [l0, l1, l2]; norm_num
  have Gji : wtGram σ I (cor hred hT j.1) (cor hred hT i.1) = -6 := by rw [hG]; simp only [l0, l1, l2]; norm_num
  have k2 : (2 : k) ≠ 0 := by exact_mod_cast natCast_ne_zero_of_lt (k := k) p (n := 2) (by norm_num) (by omega)
  have k3 : (3 : k) ≠ 0 := by exact_mod_cast natCast_ne_zero_of_lt (k := k) p (n := 3) (by norm_num) (by omega)
  have k4 : (4 : k) ≠ 0 := by rw [show (4 : k) = 2 * 2 by norm_num]; exact mul_ne_zero k2 k2
  have k12 : (12 : k) ≠ 0 := by rw [show (12 : k) = 4 * 3 by norm_num]; exact mul_ne_zero k4 k3
  refine ⟨m, σ, hσ, hl, hW, ?_, Gii, Gjj⟩
  refine nondegenerate_of_gram b hσ ![cor hred hT i.1, cor hred hT j.1] ?_ ?_ fun l hl => ?_
  · rw [finrank_charLattice_of_hasFundamental (g2_hasFundamental h) hss, g2_card h, Fintype.card_fin]
  · rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Gii, Gij, Gji, Gjj]
    push_cast
    rw [show (12 : k) * 4 - -6 * -6 = 12 by norm_num]
    exact k12
  · rcases (g2_support h l).1 hl with rfl | rfl
    · change ((wtGram σ I (cor hred hT _) (cor hred hT _) : ℤ) : k) ≠ 0
      rw [Gii]; exact_mod_cast k12
    · change ((wtGram σ I (cor hred hT _) (cor hred hT _) : ℤ) : k) ≠ 0
      rw [Gjj]; exact_mod_cast k4

variable (hred hT) in
omit h in
/-- The values of `x + ρ` on the three short coroots with sum zero. -/
noncomputable def g2T (α β x : CharLattice k I) : Fin 3 → ℤ :=
  ![2 * cor hred hT α x + 3 * cor hred hT β x + 5, -cor hred hT α x - 1, -(cor hred hT α x + 3 * cor hred hT β x) - 4]

variable (hred hT b) in
omit h in
/-- The relation "`L(μ)` is a composition factor of a highest weight module of weight `lam`" in terms of the values of `μ + ρ` and `lam + ρ` on the short coroots. -/
def LinkedG2 (α β : CharLattice k I) (m l : Fin 3 → ℤ) : Prop := ∃ mu lam, Linked b mu lam ∧ m = g2T hred hT α β mu ∧ l = g2T hred hT α β lam

/-- **Linked weights in type `G₂`.** -/
theorem linkageG2 (hss : IsSemisimpleGroup I hred hT) (p : ℕ) [hp : Fact p.Prime] [CharP k p] (h5 : 5 ≤ p) : LinkageG2 p (LinkedG2 hred hT b i.1 j.1) := by
  classical
  obtain ⟨m, σ, hσ, hl, hW, hnd, Gi, Gj⟩ := g2_natural h hss p h5
  obtain ⟨h1, h2, h3, h4⟩ := g2_cor h
  have g0 : ∀ x : CharLattice k I, g2T hred hT i.1 j.1 x 0 = 2 * cor hred hT i.1 x + 3 * cor hred hT j.1 x + 5 := fun x => rfl
  have g1 : ∀ x : CharLattice k I, g2T hred hT i.1 j.1 x 1 = -cor hred hT i.1 x - 1 := fun x => rfl
  have g2 : ∀ x : CharLattice k I, g2T hred hT i.1 j.1 x 2 = -(cor hred hT i.1 x + 3 * cor hred hT j.1 x) - 4 := fun x => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ _ ⟨mu, lam, hL, rfl, rfl⟩
    rw [Fin.sum_univ_three, g0, g1, g2]; ring
  · rintro _ _ ⟨mu, lam, hL, rfl, rfl⟩
    rw [Fin.sum_univ_three, g0, g1, g2]; ring
  · rintro _ _ ⟨mu, lam, hL, rfl, rfl⟩
    rw [g0, g1]; omega
  · rintro _ _ ⟨mu, lam, hL, rfl, rfl⟩
    rw [g0, g1]; omega
  · rintro _ _ ⟨mu, lam, hL, rfl, rfl⟩
    have := (g2_dominant h).1 hL.dominant_left; rw [g1, g2]; omega
  · rintro _ _ ⟨mu, lam, hL, rfl, rfl⟩
    have := (g2_dominant h).1 hL.dominant_right; rw [g1, g2]; omega
  · rintro _ _ ⟨mu, lam, hL, rfl, rfl⟩
    obtain ⟨m, n, hm, hn, -, r1, r2⟩ := g2_posCone h hL.sub_mem
    rw [map_sub] at r1 r2; rw [g0, g0]; omega
  · rintro _ _ ⟨mu, lam, hL, rfl, rfl⟩
    obtain ⟨m, n, hm, hn, r0, r1, r2⟩ := g2_posCone h hL.sub_mem
    have r3 := hL.dvd_sum p (by omega) hσ hnd (q := fun l => if l = i then 1 else 3) (N := 12) (fun l hl => ?_) (fun hd => ?_)
      (n := fun l => if l = i then m else n) ?_
    · rw [g2_sum h, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (g2_ne h).symm, ite_eq_right (g2_ne h).symm] at r3
      change (p : ℤ) ∣ m * 1 * (cor hred hT i.1 (lam + mu) + 2) + n * 3 * (cor hred hT j.1 (lam + mu) + 2) at r3
      rw [map_add, map_add] at r3
      rw [map_sub] at r1 r2
      rw [Fin.sum_univ_three, Fin.sum_univ_three, g0, g1, g2, g0, g1, g2]
      convert r3.mul_left 3 using 1
      rw [eq_add_of_sub_eq r1, eq_add_of_sub_eq r2]; ring
    · rcases (g2_support h l).1 hl with rfl | rfl
      · rw [ite_eq_left rfl]; change 1 * wtGram σ I (cor hred hT _) (cor hred hT _) = 12; rw [Gi]; norm_num
      · rw [ite_eq_right (g2_ne h).symm]; change 3 * wtGram σ I (cor hred hT _) (cor hred hT _) = 12; rw [Gj]; norm_num
    · have h6 : p ∣ 12 := by exact_mod_cast hd
      have h7 : p ∣ 2 * 2 * 3 := h6
      rcases (hp.out.dvd_mul).1 h7 with h8 | h8
      · rcases (hp.out.dvd_mul).1 h8 with h9 | h9 <;> exact absurd (Nat.le_of_dvd (by norm_num) h9) (by omega)
      · exact absurd (Nat.le_of_dvd (by norm_num) h8) (by omega)
    · rw [g2_sum h, ite_eq_left rfl, ite_eq_right (g2_ne h).symm]; exact r0
  · rintro _ _ ⟨mu, lam, hL, rfl, rfl⟩
    obtain ⟨ν, hν, -, hL'⟩ := hL.translate hσ hl
    have t : ∀ x : CharLattice k I, ∀ s, g2T hred hT i.1 j.1 (x + g2E i.1 j.1 s) = g2T hred hT i.1 j.1 x + g2Weight s := fun x s => by
      funext l
      fin_cases s <;> fin_cases l <;> simp [g2T, g2E, g2Weight, h1, h2, h3, h4] <;> ring
    have t' : ∀ x : CharLattice k I, ∀ s, g2T hred hT i.1 j.1 (x + -g2E i.1 j.1 s) = g2T hred hT i.1 j.1 x - g2Weight s := fun x s => by
      rw [eq_sub_iff_add_eq, ← t, neg_add_cancel_right]
    have key : LinkedG2 hred hT b i.1 j.1 (g2T hred hT i.1 j.1 mu + g2Weight 0) (g2T hred hT i.1 j.1 (lam + ν)) := ⟨_, _, hL', (t mu 0).symm, rfl⟩
    rcases hW ν hν with rfl | ⟨s, rfl | rfl⟩
    · rw [add_zero] at key; exact .inl key
    · rw [t] at key; exact .inr ⟨s, .inl key⟩
    · rw [t'] at key; exact .inr ⟨s, .inr key⟩

end

/-- Type `G₂`. -/
theorem IsG2.hwTwoMul {i j : rootSet I hT.isTorus} (h : IsG2 b i j) (hss : IsSemisimpleGroup I hred hT) (hsub : Subsingleton (GroupRootComponent I hred hT))
    (p : ℕ) [hp : Fact p.Prime] [CharP k p] (hp2 : p ≠ 2) :
    HwTwoMul b p := by
  refine hwTwoMul_of_saturated p hsub ⟨i.1, i.2⟩ fun V W _ _ _ _ _ _ ρ σ lam mu hl hm hL hne hlt hS hS' => ?_
  obtain ⟨S, h1, -, h3, h4⟩ := g2_exists_finset h hss hS
  obtain ⟨T, -, -, h3', h4'⟩ := g2_exists_finset h hss hS'
  have hu := h4 _ hl.ne_bot
  have hw := h4' _ hm.ne_bot
  refine le_trans ?_ (add_le_add h3 h3')
  obtain ⟨d1, d2⟩ := (g2_dominant h).1 hL.dominant_right
  obtain ⟨d3, d4⟩ := (g2_dominant h).1 hL.dominant_left
  have g0 : ∀ x : CharLattice k I, g2T hred hT i.1 j.1 x 0 = 2 * cor hred hT i.1 x + 3 * cor hred hT j.1 x + 5 := fun x => rfl
  have g1 : ∀ x : CharLattice k I, g2T hred hT i.1 j.1 x 1 = -cor hred hT i.1 x - 1 := fun x => rfl
  have u0 : ∀ x : CharLattice k I, g2U hred hT i.1 j.1 x 0 = cor hred hT i.1 x + 2 * cor hred hT j.1 x := fun x => rfl
  have u1 : ∀ x : CharLattice k I, g2U hred hT i.1 j.1 x 1 = -cor hred hT i.1 x - cor hred hT j.1 x := fun x => rfl
  have u2 : ∀ x : CharLattice k I, g2U hred hT i.1 j.1 x 2 = -cor hred hT j.1 x := fun x => rfl
  rcases Nat.lt_or_ge p 5 with h5 | h5
  · -- `p = 3`
    obtain rfl : p = 3 := by have := hp.out.two_le; have : p ≠ 4 := (by rintro rfl; exact absurd hp.out (by norm_num)); omega
    obtain ⟨he, hc⟩ := g2_family h hss
    have h6 := hlt _ (he.mem 0)
    rw [(hc lam).1] at h6
    obtain ⟨m, n, hm0, hn0, -, r1, r2⟩ := g2_posCone h hL.sub_mem
    rw [map_sub] at r1 r2
    have h7 : cor hred hT i.1 lam ≠ 0 := fun h7 => hne (g2_ext h hss (by push_cast at h6; omega) (by push_cast at h6; omega))
    push_cast at h6
    have := card_ge_shortRoots h1 hu (a := 1) (c := 0) (by rw [u0, u1]; omega) (by rw [u1, u2]; omega)
    omega
  · refine (linkageG2 h hss p h5).two_mul_le hp.out h5 ⟨mu, lam, hL, rfl, rfl⟩ (fun h0 => hne ?_) h1 hu hw (by rw [u0, u1, g0]; ring) (by rw [u1, u2, g1]; ring)
    have e0 := congrFun h0 0; have e1 := congrFun h0 1
    rw [g0, g0] at e0; rw [g1, g1] at e1
    exact g2_ext h hss (by omega) (by omega)

/-- **Type `G₂`.** -/
theorem exists_hwTwoMul_G2 (p : ℕ) [Fact p.Prime] [CharP k p] (hp2 : p ≠ 2) (hsc : IsSimplyConnected I hred hT) (ht : IsOfDynkinType I hred hT .G2) :
    ∃ b : (reductiveRootDatum I hred hT).Base, HwTwoMul b p := by
  obtain ⟨b, i, j, h⟩ := ht.exists_isG2
  exact ⟨b, h.hwTwoMul hsc.isSemisimpleGroup (IsOfDynkinType.subsingleton_groupRootComponent ht trivial) p hp2⟩

end GroupScheme
end AlgebraicGeometry
