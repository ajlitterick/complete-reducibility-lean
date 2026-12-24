/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.HighestWeight.Casimir
import ReductiveReps.HighestWeight.PAdic
import ReductiveReps.HighestWeight.Premet
import ReductiveReps.Weights.ShortRootModule
import ReductiveReps.SmallModules.Linkage
import ReductiveReps.SmallModules.Reduction

/-!
# Linked weights in type `B₂`

Let `G` be semisimple of type `B₂` in odd characteristic `p`, with a base consisting of the long root `α 0` and the short root `α 1` (`RootPairing.TypeB.IsTypeB`,
`exists_c2Base`). We use the coordinates of `C₂`: `α 1 = e₁ - e₂` and `α 0 = 2 e₂`, so a weight `x` is `(c2A x, c2B x)` and the highest short root is
`θ = α 0 + α 1 = e₁ + e₂`.

* `C2Closed`: saturated sets of integer vectors.
* `c2_natural`: if `X(T)` contains the fundamental weights, there is a simple module with the weights `± e₁`, `± e₂`, with multiplicity one, and its trace form is
  nondegenerate.
* `linkageC2`: the relation "`L(μ)` is a composition factor of a highest weight module of weight `lam`" has the properties `LinkageC2`.
* `hwTwoMul_B2`, `exists_hwTwoMul_B2`: `HwTwoMul b p` in type `B₂`, `p ≠ 2`. Let `x = ⟨lam, θ^∨⟩` and `y = ⟨mu, θ^∨⟩`. By linkage `p ≤ x + 2` and `x - y` is even, and the
  dimension is at least `(2 x + 1) + (2 y + 1)`.
-/

namespace IntVector

/-! ### Saturated sets of type `C₂` -/

/-- A set of integer vectors `(z₁, z₂)` is saturated for the root system `C₂` with roots `± e₁ ± e₂`, `± 2 e₁`, `± 2 e₂`: it contains with `z` also `z - n β` for
`0 ≤ n ≤ ⟨z, β^∨⟩`. Only the positive roots `β` are needed, so the condition is stated for these. -/
structure C2Closed (S : Set (ℤ × ℤ)) : Prop where
  long₁ : ∀ {a b : ℤ}, (a, b) ∈ S → ∀ n, 0 ≤ n → n ≤ a → (a - 2 * n, b) ∈ S
  long₂ : ∀ {a b : ℤ}, (a, b) ∈ S → ∀ n, 0 ≤ n → n ≤ b → (a, b - 2 * n) ∈ S
  add : ∀ {a b : ℤ}, (a, b) ∈ S → ∀ n, 0 ≤ n → n ≤ a + b → (a - n, b - n) ∈ S
  sub : ∀ {a b : ℤ}, (a, b) ∈ S → ∀ n, 0 ≤ n → n ≤ a - b → (a - n, b + n) ∈ S

end IntVector

universe u

open CategoryTheory AlgebraicGeometry TensorProduct ReflectionParabolic RootPairing.TypeB IntVector

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {V : Type*} [AddCommGroup V] [Module k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V}

/-! ### Type `B₂ = C₂` -/

section C2

/-- A simply connected group of type `B₂` satisfies the hypotheses of this section. -/
theorem exists_c2Base (hsc : IsSimplyConnected I hred hT) (hB : IsOfDynkinType I hred hT (.B 2)) :
    ∃ (b : (reductiveRootDatum I hred hT).Base) (α : Fin 2 → rootSet I hT.isTorus), IsTypeB (n := 1) (WeylGroup k I) (reductiveRootDatum I hred hT) b α ∧
      HasFundamental b := by
  obtain ⟨b, α, h⟩ := exists_isTypeB hred hT (fun x hx => eq_zero_of_coroot_eq_zero_of_isSimplyConnected I hred hT hsc x hx) (n := 1) hB
  exact ⟨b, α, h, .of_isSimplyConnected hsc⟩

variable {b : (reductiveRootDatum I hred hT).Base} {α : Fin 2 → rootSet I hT.isTorus} (h : IsTypeB (n := 1) (WeylGroup k I) (reductiveRootDatum I hred hT) b α)

variable (hred hT α) in
/-- The first coordinate of a weight for the root system `C₂` with simple roots `α 1 = e₁ - e₂` and `α 0 = 2 e₂`. -/
noncomputable def c2A : CharLattice k I →+ ℤ := cor hred hT (α 0).1 + cor hred hT (α 1).1

variable (hred hT α) in
/-- The second coordinate of a weight for the root system `C₂` with simple roots `α 1 = e₁ - e₂` and `α 0 = 2 e₂`. -/
noncomputable def c2B : CharLattice k I →+ ℤ := cor hred hT (α 0).1

include h

/-- The values of the simple coroots at the simple roots. -/
theorem c2_cor : cor hred hT (α 0).1 (α 0).1 = 2 ∧ cor hred hT (α 1).1 (α 1).1 = 2 ∧ cor hred hT (α 1).1 (α 0).1 = -2 ∧ cor hred hT (α 0).1 (α 1).1 = -1 :=
  ⟨cor_self hred hT (α 0).2, cor_self hred hT (α 1).2, h.cartan 0 1, h.cartan 1 0⟩

theorem c2_ne : α 0 ≠ α 1 := fun h0 => by
  obtain ⟨h1, -, h3, -⟩ := c2_cor h
  rw [← h0] at h3; omega

theorem c2_support (i : rootSet I hT.isTorus) : i ∈ b.support ↔ i = α 0 ∨ i = α 1 := by
  rw [h.supp]
  constructor
  · rintro ⟨j, rfl⟩; fin_cases j; exacts [.inl rfl, .inr rfl]
  · rintro (rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩]

theorem c2_sum {M : Type*} [AddCommMonoid M] (f : rootSet I hT.isTorus → M) : ∑ i ∈ b.support, f i = f (α 0) + f (α 1) := by
  classical
  have : b.support = {α 0, α 1} := by ext i; rw [c2_support h, Finset.mem_insert, Finset.mem_singleton]
  rw [this, Finset.sum_pair (c2_ne h)]

theorem c2_card : b.support.card = 2 := by rw [Finset.card_eq_sum_ones, c2_sum h]

theorem c2_hss : IsSemisimpleGroup I hred hT := h.ss

/-- The values of the coordinates at the simple roots. -/
theorem c2_simple : c2A hred hT α (α 0).1 = 0 ∧ c2B hred hT α (α 0).1 = 2 ∧ c2A hred hT α (α 1).1 = 1 ∧ c2B hred hT α (α 1).1 = -1 := by
  obtain ⟨h1, h2, h3, h4⟩ := c2_cor h
  simp only [c2A, c2B, AddMonoidHom.add_apply, h1, h2, h3, h4]
  norm_num

/-- A weight is determined by its coordinates. -/
theorem c2_ext {x y : CharLattice k I} (h1 : c2A hred hT α x = c2A hred hT α y) (h2 : c2B hred hT α x = c2B hred hT α y) : x = y := by
  rw [← sub_eq_zero]
  refine eq_zero_of_labels_of_isSemisimple (b := b) (c2_hss h) fun i hi => ?_
  rw [c2_support h] at hi
  simp only [c2A, c2B, AddMonoidHom.add_apply] at h1 h2
  change cor hred hT i.1 (x - y) = 0
  rw [map_sub]
  rcases hi with rfl | rfl <;> omega

/-- The four positive roots, their coordinates and their coroots, and the short family. -/
theorem c2_family : ∃ e : Fin 2 → CharLattice k I, IsShortFamily hred hT 2 e ∧
    (∀ x, cor hred hT (e 0) x = c2A hred hT α x + c2B hred hT α x) ∧ (∀ x, cor hred hT (e 1) x = c2A hred hT α x - c2B hred hT α x) ∧
    (∀ x, cor hred hT (e 0 + e 1) x = c2A hred hT α x) ∧ (∀ x, cor hred hT (e 0 - e 1) x = c2B hred hT α x) ∧
    (c2A hred hT α (e 0) = 1 ∧ c2B hred hT α (e 0) = 1 ∧ c2A hred hT α (e 1) = 1 ∧ c2B hred hT α (e 1) = -1) ∧
    ∀ i ∈ b.support, 0 ≤ cor hred hT i.1 (e 0) := by
  let := isReduced_reductiveRootDatum I hred hT
  let := finite_rootSet_subtype I hT
  obtain ⟨e, he, hc⟩ := exists_isShortFamily_B h
  have c0 : ∀ x, cor hred hT (e 0) x = c2A hred hT α x + c2B hred hT α x := fun x => by
    rw [hc, coord_apply, Fin.sum_univ_two]
    simp only [c2A, c2B, AddMonoidHom.add_apply]
    simp
    change 2 * cor hred hT (α 0).1 x + cor hred hT (α 1).1 x = _
    ring
  have c1 : ∀ x, cor hred hT (e 1) x = c2A hred hT α x - c2B hred hT α x := fun x => by
    rw [hc, coord_apply, Fin.sum_univ_two]
    simp only [c2A, c2B, AddMonoidHom.add_apply]
    simp
    rfl
  have h00 := (c0 (e 0)).symm.trans (he.pair 0 0)
  have h01 := (c0 (e 1)).symm.trans (he.pair 0 1)
  have h10 := (c1 (e 0)).symm.trans (he.pair 1 0)
  have h11 := (c1 (e 1)).symm.trans (he.pair 1 1)
  simp at h00 h01 h10 h11
  refine ⟨e, he, c0, c1, fun x => ?_, fun x => ?_, ⟨by omega, by omega, by omega, by omega⟩, fun i hi => ?_⟩
  · have := he.cor_add rfl (show (0 : Fin 2) ≠ 1 by decide) x
    rw [c0, c1] at this; omega
  · have := he.cor_sub (show (0 : Fin 2) ≠ 1 by decide) x
    rw [c0, c1] at this; omega
  · rw [c2_support h] at hi
    simp only [c2A, c2B, AddMonoidHom.add_apply] at h00 h10
    rcases hi with rfl | rfl <;> omega

/-- Sums of simple roots in coordinates. -/
theorem c2_posCone {x : CharLattice k I} (hx : x ∈ posCone b) :
    ∃ m n : ℤ, 0 ≤ m ∧ 0 ≤ n ∧ x = m • (α 0).1 + n • (α 1).1 ∧ c2A hred hT α x = n ∧ c2B hred hT α x = 2 * m - n := by
  obtain ⟨h1, h2, h3, h4⟩ := c2_simple h
  suffices h0 : ∃ m n : ℤ, 0 ≤ m ∧ 0 ≤ n ∧ x = m • (α 0).1 + n • (α 1).1 by
    obtain ⟨m, n, hm, hn, rfl⟩ := h0
    refine ⟨m, n, hm, hn, rfl, ?_, ?_⟩
    · rw [map_add, map_zsmul, map_zsmul, h1, h3, smul_eq_mul, smul_eq_mul]; ring
    · rw [map_add, map_zsmul, map_zsmul, h2, h4, smul_eq_mul, smul_eq_mul]; ring
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    rcases (c2_support h i).1 hi with rfl | rfl
    · exact ⟨1, 0, by norm_num, le_rfl, by module⟩
    · exact ⟨0, 1, le_rfl, by norm_num, by module⟩
  | zero => exact ⟨0, 0, le_rfl, le_rfl, by module⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, n, hm, hn, rfl⟩ := hx
    obtain ⟨m', n', hm', hn', rfl⟩ := hy
    exact ⟨m + m', n + n', by omega, by omega, by module⟩

/-- Dominant weights in coordinates. -/
theorem c2_dominant {x : CharLattice k I} : Dominant b x ↔ 0 ≤ c2B hred hT α x ∧ c2B hred hT α x ≤ c2A hred hT α x := by
  have : Dominant b x ↔ 0 ≤ cor hred hT (α 0).1 x ∧ 0 ≤ cor hred hT (α 1).1 x := by
    constructor
    · exact fun hx => ⟨hx _ ((c2_support h _).2 (.inl rfl)), hx _ ((c2_support h _).2 (.inr rfl))⟩
    · rintro ⟨h1, h2⟩ i hi
      rcases (c2_support h i).1 hi with rfl | rfl
      exacts [h1, h2]
  rw [this]
  simp only [c2A, c2B, AddMonoidHom.add_apply]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega

/-- A saturated set of weights in coordinates. -/
theorem c2Closed_of_isSaturatedSet {S : Set (CharLattice k I)} (hS : (reductiveRootDatum I hred hT).IsSaturatedSet S) :
    C2Closed ((fun x => (c2A hred hT α x, c2B hred hT α x)) '' S) := by
  obtain ⟨e, he, c0, c1, c2, c3, ⟨a0, b0, a1, b1⟩, -⟩ := c2_family h
  have key : ∀ g ∈ rootSet I hT.isTorus, ∀ a b : ℤ, (a, b) ∈ (fun x => (c2A hred hT α x, c2B hred hT α x)) '' S → ∀ n : ℤ, 0 ≤ n →
      (∀ x, c2A hred hT α x = a → c2B hred hT α x = b → n ≤ cor hred hT g x) →
      (a - n * c2A hred hT α g, b - n * c2B hred hT α g) ∈ (fun x => (c2A hred hT α x, c2B hred hT α x)) '' S := by
    rintro g hg a b ⟨x, hx, hxe⟩ n hn hle
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxe
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    refine ⟨x - n • g, hS x hx ⟨g, hg⟩ n (hle x rfl rfl), ?_⟩
    simp only [map_sub, map_nsmul, nsmul_eq_mul]
  refine ⟨fun hab n hn hle => ?_, fun hab n hn hle => ?_, fun hab n hn hle => ?_, fun hab n hn hle => ?_⟩
  · have := key _ (he.add_mem 0 1 (by decide)) _ _ hab n hn fun x h1 h2 => by rw [c2, h1]; exact hle
    rw [map_add, map_add, a0, a1, b0, b1] at this
    convert this using 2 <;> ring
  · have := key _ (he.sub_mem 0 1 (by decide)) _ _ hab n hn fun x h1 h2 => by rw [c3, h2]; exact hle
    rw [map_sub, map_sub, a0, a1, b0, b1] at this
    convert this using 2 <;> ring
  · have := key _ (he.mem 0) _ _ hab n hn fun x h1 h2 => by rw [c0, h1, h2]; exact hle
    rw [a0, b0] at this
    convert this using 2 <;> ring
  · have := key _ (he.mem 1) _ _ hab n hn fun x h1 h2 => by rw [c1, h1, h2]; exact hle
    rw [a1, b1] at this
    convert this using 2 <;> ring

/-- The weights of a module in coordinates, if they are saturated. -/
theorem c2_exists_finset [FiniteDimensional k V] (hS : (reductiveRootDatum I hred hT).IsSaturatedSet {μ | wt I ρ μ ≠ ⊥}) :
    ∃ S : Finset (ℤ × ℤ), C2Closed (S : Set (ℤ × ℤ)) ∧ S.card ≤ Module.finrank k V ∧
      ∀ z, z ∈ S ↔ ∃ μ, wt I ρ μ ≠ ⊥ ∧ (c2A hred hT α μ, c2B hred hT α μ) = z := by
  classical
  have hfin : {μ | wt I ρ μ ≠ ⊥}.Finite := finite_weights hT ρ
  refine ⟨hfin.toFinset.image fun x => (c2A hred hT α x, c2B hred hT α x), ?_, ?_, fun z => ?_⟩
  · rw [Finset.coe_image, hfin.coe_toFinset]; exact c2Closed_of_isSaturatedSet h hS
  · exact Finset.card_image_le.trans (card_le_finrank hT _ fun μ hμ => hfin.mem_toFinset.1 hμ)
  · simp only [Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

/-- **The natural module of dimension four.** Its weights are `± e₁`, `± e₂`, with multiplicity one, and its trace form is nondegenerate. -/
theorem c2_natural (hf : HasFundamental b) (p : ℕ) [Fact p.Prime] [CharP k p] (hp : p ≠ 2) :
    ∃ (m : ℕ) (σ : Representation k (WithConv (A →ₐ[k] k)) (Fin m → k)) (ω : CharLattice k I) (hσ : IsRational σ), IsHighest b σ ω ∧
      c2A hred hT α ω = 1 ∧ c2B hred hT α ω = 0 ∧
      (∀ ν, wt I σ ν ≠ ⊥ → (c2A hred hT α ν = 1 ∨ c2A hred hT α ν = -1) ∧ c2B hred hT α ν = 0 ∨
        c2A hred hT α ν = 0 ∧ (c2B hred hT α ν = 1 ∨ c2B hred hT α ν = -1)) ∧ hσ.traceForm.Nondegenerate ∧
      wtGram σ I (cor hred hT (α 0).1) (cor hred hT (α 0).1) = 2 ∧ wtGram σ I (cor hred hT (α 1).1) (cor hred hT (α 1).1) = 4 := by
  classical
  have hp2 : 2 < p := lt_of_le_of_ne (Fact.out : p.Prime).two_le (Ne.symm hp)
  obtain ⟨e, he, c0, c1, c2, c3, ⟨a0, b0, a1, b1⟩, hd⟩ := c2_family h
  obtain ⟨ω, hω⟩ := hf fun i => if i.1 = α 1 then 1 else 0
  have w0 : cor hred hT (α 0).1 ω = 0 := by
    have := hω ⟨α 0, (c2_support h _).2 (.inl rfl)⟩
    rwa [ite_eq_right (c2_ne h)] at this
  have w1 : cor hred hT (α 1).1 ω = 1 := by
    have := hω ⟨α 1, (c2_support h _).2 (.inr rfl)⟩
    rwa [ite_eq_left rfl] at this
  have wA : c2A hred hT α ω = 1 := by simp only [c2A, AddMonoidHom.add_apply, w0, w1]; norm_num
  have wB : c2B hred hT α ω = 0 := w0
  obtain ⟨m, σ, hσ, hs, hl⟩ := (hasSimple_iff_dominant (b := b)).2 ((c2_dominant h).2 ⟨wB.ge, by omega⟩ : Dominant b ω)
  have hx : cor hred hT (e 0) ω = 1 := by rw [c0, wA, wB]; norm_num
  have hW : ∀ ν, wt I σ ν ≠ ⊥ → (c2A hred hT α ν = 1 ∨ c2A hred hT α ν = -1) ∧ c2B hred hT α ν = 0 ∨
      c2A hred hT α ν = 0 ∧ (c2B hred hT α ν = 1 ∨ c2B hred hT α ν = -1) := fun ν hν => by
    have h1 := he.cor_le hl hd hν (he.mem 0)
    have h2 := he.cor_le hl hd hν (neg_mem_rootSet I hred hT (he.mem 0))
    have h3 := he.cor_le hl hd hν (he.mem 1)
    have h4 := he.cor_le hl hd hν (neg_mem_rootSet I hred hT (he.mem 1))
    rw [IsShortFamily.cor_neg (he.mem _)] at h2 h4
    rw [hx, c0] at h1 h2
    rw [hx, c1] at h3 h4
    obtain ⟨m, n, -, -, -, h5, h6⟩ := c2_posCone h (hl.sub_mem ν hν)
    rw [map_sub] at h5 h6
    omega
  have hone : ∀ ν, wt I σ ν ≠ ⊥ → Module.finrank k (wt I σ ν) = 1 := fun ν hν => by
    obtain ⟨w, hw⟩ := exists_dominant_smul b ν
    refine finrank_wt_eq_one hσ hs hl w (c2_ext h ?_ ?_)
    all_goals
      have h1 := hW _ (wt_smul_ne_bot w hν)
      have h2 := (c2_dominant h).1 hw
      omega
  obtain ⟨S, hS, -, hmem⟩ := c2_exists_finset h (he.isSaturatedSet p hσ hl hd (by rw [hx]; omega))
  have m1 : ((1, 0) : ℤ × ℤ) ∈ S := (hmem _).2 ⟨ω, hl.ne_bot, by rw [wA, wB]⟩
  have m2 : ((-1, 0) : ℤ × ℤ) ∈ S := hS.long₁ m1 1 (by norm_num) le_rfl
  have m3 : ((0, 1) : ℤ × ℤ) ∈ S := hS.sub m1 1 (by norm_num) le_rfl
  have m4 : ((0, -1) : ℤ × ℤ) ∈ S := hS.add m1 1 (by norm_num) le_rfl
  obtain ⟨ν1, n1, k1⟩ := (hmem _).1 m1
  obtain ⟨ν2, n2, k2⟩ := (hmem _).1 m2
  obtain ⟨ν3, n3, k3⟩ := (hmem _).1 m3
  obtain ⟨ν4, n4, k4⟩ := (hmem _).1 m4
  rw [Prod.mk.injEq] at k1 k2 k3 k4
  have hne : ∀ {x y : CharLattice k I}, (c2A hred hT α x ≠ c2A hred hT α y ∨ c2B hred hT α x ≠ c2B hred hT α y) → x ≠ y := by
    rintro x y h1 rfl; simp at h1
  have hG : ∀ y z : CocharLattice k I, wtGram σ I y z = y ν1 * z ν1 + (y ν2 * z ν2 + (y ν3 * z ν3 + y ν4 * z ν4)) := fun y z => by
    rw [wtGram_eq_sum ({ν1, ν2, ν3, ν4} : Finset (CharLattice k I)) fun ν hν => ?_]
    · rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, hone _ n1, hone _ n2, hone _ n3, hone _ n4]
      · push_cast; ring
      · rw [Finset.mem_singleton]; exact hne (by omega)
      · rw [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne (by omega), hne (by omega)⟩
      · rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton, not_or, not_or]; exact ⟨hne (by omega), hne (by omega), hne (by omega)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hW ν hν with ⟨h1 | h1, h2⟩ | ⟨h1, h2 | h2⟩
      · exact .inl (c2_ext h (by omega) (by omega))
      · exact .inr (.inl (c2_ext h (by omega) (by omega)))
      · exact .inr (.inr (.inl (c2_ext h (by omega) (by omega))))
      · exact .inr (.inr (.inr (c2_ext h (by omega) (by omega))))
  have d0 : ∀ x, cor hred hT (α 0).1 x = c2B hred hT α x := fun x => rfl
  have d1 : ∀ x, cor hred hT (α 1).1 x = c2A hred hT α x - c2B hred hT α x := fun x => by simp only [c2A, c2B, AddMonoidHom.add_apply]; ring
  have G00 : wtGram σ I (cor hred hT (α 0).1) (cor hred hT (α 0).1) = 2 := by
    rw [hG]; simp only [d0, k1, k2, k3, k4]; norm_num
  have G11 : wtGram σ I (cor hred hT (α 1).1) (cor hred hT (α 1).1) = 4 := by
    rw [hG]; simp only [d1, k1, k2, k3, k4]; norm_num
  have G01 : wtGram σ I (cor hred hT (α 0).1) (cor hred hT (α 1).1) = -2 := by
    rw [hG]; simp only [d0, d1, k1, k2, k3, k4]; norm_num
  have G10 : wtGram σ I (cor hred hT (α 1).1) (cor hred hT (α 0).1) = -2 := by
    rw [hG]; simp only [d0, d1, k1, k2, k3, k4]; norm_num
  have k2 : (2 : k) ≠ 0 := by exact_mod_cast natCast_ne_zero_of_lt (k := k) p (n := 2) (by norm_num) hp2
  have k4 : (4 : k) ≠ 0 := by rw [show (4 : k) = 2 * 2 by norm_num]; exact mul_ne_zero k2 k2
  refine ⟨m, σ, ω, hσ, hl, wA, wB, hW, ?_, G00, G11⟩
  refine nondegenerate_of_gram b hσ ![cor hred hT (α 0).1, cor hred hT (α 1).1] ?_ ?_ fun i hi => ?_
  · rw [finrank_charLattice_of_hasFundamental hf (c2_hss h), c2_card h, Fintype.card_fin]
  · rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, G00, G01, G10, G11]
    push_cast
    rw [show (2 : k) * 4 - -2 * -2 = 4 by norm_num]
    exact k4
  · rcases (c2_support h i).1 hi with rfl | rfl
    · change ((wtGram σ I (cor hred hT (α 0).1) (cor hred hT (α 0).1) : ℤ) : k) ≠ 0
      rw [G00]; exact_mod_cast k2
    · change ((wtGram σ I (cor hred hT (α 1).1) (cor hred hT (α 1).1) : ℤ) : k) ≠ 0
      rw [G11]; exact_mod_cast k4

variable (hred hT b α) in
omit h in
/-- The relation "`L(μ)` is a composition factor of a highest weight module of weight `lam`" in terms of the coordinates of `μ + ρ` and `lam + ρ`, `ρ = (2, 1)`. -/
def LinkedC2 (m₁ m₂ l₁ l₂ : ℤ) : Prop :=
  ∃ mu lam, Linked b mu lam ∧ (m₁ = c2A hred hT α mu + 2 ∧ m₂ = c2B hred hT α mu + 1) ∧ l₁ = c2A hred hT α lam + 2 ∧ l₂ = c2B hred hT α lam + 1

/-- **Linked weights in type `C₂`.** -/
theorem linkageC2 (hf : HasFundamental b) (p : ℕ) [Fact p.Prime] [CharP k p] (hp : p ≠ 2) : LinkageC2 p (LinkedC2 hred hT b α) := by
  classical
  have hp2 : 2 < p := lt_of_le_of_ne (Fact.out : p.Prime).two_le (Ne.symm hp)
  obtain ⟨m, σ, ω, hσ, hl, wA, wB, hW, hnd, G0, G1⟩ := c2_natural h hf p hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ _ _ _ ⟨mu, lam, hL, ⟨rfl, rfl⟩, rfl, rfl⟩
    have := (c2_dominant h).1 hL.dominant_left; omega
  · rintro _ _ _ _ ⟨mu, lam, hL, ⟨rfl, rfl⟩, rfl, rfl⟩
    have := (c2_dominant h).1 hL.dominant_right; omega
  · rintro _ _ _ _ ⟨mu, lam, hL, ⟨rfl, rfl⟩, rfl, rfl⟩
    obtain ⟨m, n, hm, hn, -, h1, h2⟩ := c2_posCone h hL.sub_mem
    rw [map_sub] at h1 h2; omega
  · rintro _ _ _ _ ⟨mu, lam, hL, ⟨rfl, rfl⟩, rfl, rfl⟩
    obtain ⟨m, n, hm, hn, -, h1, h2⟩ := c2_posCone h hL.sub_mem
    rw [map_sub] at h1 h2; omega
  · rintro _ _ _ _ ⟨mu, lam, hL, ⟨rfl, rfl⟩, rfl, rfl⟩
    obtain ⟨m, n, hm, hn, -, h1, h2⟩ := c2_posCone h hL.sub_mem
    rw [map_sub] at h1 h2; omega
  · rintro _ _ _ _ ⟨mu, lam, hL, ⟨rfl, rfl⟩, rfl, rfl⟩
    obtain ⟨m, n, hm, hn, h0, h1, h2⟩ := c2_posCone h hL.sub_mem
    have h3 := hL.dvd_sum p hp hσ hnd (q := fun i => if i = α 0 then 2 else 1) (N := 4) (fun i hi => ?_)
      (fun hd => absurd (Int.le_of_dvd (by norm_num) hd) (by
        have h5 : p ≠ 4 := by rintro rfl; exact absurd (Fact.out : Nat.Prime 4) (by norm_num)
        have h6 : p ≠ 3 ∨ ¬ ((3 : ℤ) ∣ 4) := .inr (by norm_num)
        rcases h6 with h6 | h6
        · omega
        · intro h7
          have h8 : p = 3 := by omega
          subst h8; exact h6 (by exact_mod_cast hd))) (n := fun i => if i = α 0 then m else n) ?_
    · rw [c2_sum h, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (c2_ne h).symm, ite_eq_right (c2_ne h).symm] at h3
      have d0 : ∀ x, cor hred hT (α 0).1 x = c2B hred hT α x := fun x => rfl
      have d1 : ∀ x, cor hred hT (α 1).1 x = c2A hred hT α x - c2B hred hT α x := fun x => by simp only [c2A, c2B, AddMonoidHom.add_apply]; ring
      change (p : ℤ) ∣ m * 2 * (cor hred hT (α 0).1 (lam + mu) + 2) + n * 1 * (cor hred hT (α 1).1 (lam + mu) + 2) at h3
      rw [d0, d1, map_add, map_add] at h3
      rw [map_sub] at h1 h2
      convert h3 using 1
      rw [eq_add_of_sub_eq h1, eq_add_of_sub_eq h2]; ring
    · rcases (c2_support h i).1 hi with rfl | rfl
      · rw [ite_eq_left rfl]; change 2 * wtGram σ I (cor hred hT (α 0).1) (cor hred hT (α 0).1) = 4; rw [G0]; norm_num
      · rw [ite_eq_right (c2_ne h).symm]; change 1 * wtGram σ I (cor hred hT (α 1).1) (cor hred hT (α 1).1) = 4; rw [G1]; norm_num
    · rw [c2_sum h, ite_eq_left rfl, ite_eq_right (c2_ne h).symm]; exact h0
  · rintro _ _ _ _ ⟨mu, lam, hL, ⟨rfl, rfl⟩, rfl, rfl⟩
    obtain ⟨ν, hν, -, hL'⟩ := hL.translate hσ hl
    have key : ∀ l₁ l₂, l₁ = c2A hred hT α (lam + ν) + 2 → l₂ = c2B hred hT α (lam + ν) + 1 →
        LinkedC2 hred hT b α (c2A hred hT α mu + 2 + 1) (c2B hred hT α mu + 1) l₁ l₂ := fun l₁ l₂ h1 h2 =>
      ⟨mu + ω, lam + ν, hL', ⟨by rw [map_add, wA]; ring, by rw [map_add, wB]; ring⟩, h1, h2⟩
    simp only [map_add] at key
    rcases hW ν hν with ⟨h1 | h1, h2⟩ | ⟨h1, h2 | h2⟩
    · exact ⟨1, .inl rfl, .inl (key _ _ (by omega) (by omega))⟩
    · exact ⟨-1, .inr rfl, .inl (key _ _ (by omega) (by omega))⟩
    · exact ⟨1, .inl rfl, .inr (key _ _ (by omega) (by omega))⟩
    · exact ⟨-1, .inr rfl, .inr (key _ _ (by omega) (by omega))⟩

end C2
variable {b : (reductiveRootDatum I hred hT).Base}

/-- **Type `B₂`.** The bound `2 p` for highest weight modules with two restricted composition factors. -/
theorem hwTwoMul_B2 {α : Fin 2 → rootSet I hT.isTorus} (h : IsTypeB (n := 1) (WeylGroup k I) (reductiveRootDatum I hred hT) b α) (hf : HasFundamental b)
    (hirr : ∀ i j, rootComp (reductiveRootDatum I hred hT) i = rootComp (reductiveRootDatum I hred hT) j) (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    (hp2 : p ≠ 2) : HwTwoMul b p := by
  intro n ε S lam mu v hε hv hN hQ hm hl hr hr' hne hL
  have h2 := S.toSubmodule.finrank_quotient_add_finrank
  rw [Module.finrank_fin_fun] at h2
  by_contra hn
  obtain ⟨x, -, hx, hD⟩ := hl.exists_labelBound_of_lt_two_mul p hirr (c2_card h).ge (hε.quot _ _) hr (by omega)
  obtain ⟨y, -, hy, hD'⟩ := hm.exists_labelBound_of_lt_two_mul p hirr (c2_card h).ge (isRational_subRepOf hε S) hr' (by omega)
  obtain ⟨e, he, c0, -⟩ := c2_family h
  have hx' := hx lam hl.ne_bot _ (he.mem 0)
  have hy' := hy mu hm.ne_bot _ (he.mem 0)
  change cor hred hT (e 0) lam ≤ x at hx'
  change cor hred hT (e 0) mu ≤ y at hy'
  rw [c0] at hx' hy'
  -- linkage
  have h3 := (linkageC2 h hf p hp2).lt_of_ne hp.out hp2 ⟨mu, lam, hL, ⟨rfl, rfl⟩, rfl, rfl⟩ fun h0 => hne (c2_ext h (by omega) (by omega))
  obtain ⟨m, l, -, -, -, h4, h5⟩ := c2_posCone h hL.sub_mem
  rw [map_sub] at h4 h5
  obtain ⟨d1, d2⟩ := (c2_dominant h).1 hr'.dominant
  obtain ⟨q, hq⟩ := hp.out.odd_of_ne_two hp2
  omega

theorem exists_hwTwoMul_B2 (p : ℕ) [Fact p.Prime] [CharP k p] (hp2 : p ≠ 2) (hsc : IsSimplyConnected I hred hT) (ht : IsOfDynkinType I hred hT (.B 2)) :
    ∃ b : (reductiveRootDatum I hred hT).Base, HwTwoMul b p := by
  obtain ⟨b, α, hb, hf⟩ := exists_c2Base hsc ht
  exact ⟨b, hwTwoMul_B2 hb hf (rootComp_eq_of_isOfDynkinType ht (show 2 ≤ 2 from le_rfl)) p hp2⟩

end GroupScheme
end AlgebraicGeometry
