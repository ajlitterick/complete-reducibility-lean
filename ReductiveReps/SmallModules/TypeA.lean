/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import AlgGroups.Structure.RootDatum.SimplyConnected
import ReductiveReps.HighestWeight.Casimir
import ReductiveReps.HighestWeight.LinkedLevi
import ReductiveReps.HighestWeight.PAdic
import ReductiveReps.Weights.MajorCount
import ReductiveReps.Weights.ShortRootModule
import ReductiveReps.SmallModules.Linkage
import ReductiveReps.SmallModules.Reduction

/-!
# Linked weights in type `A`

Let `G = Spec A` be connected reductive over an algebraically closed field of characteristic `p`, with maximal torus `T = Spec (A ⧸ I)`, and let `b` be a base of its roots of
type `A_r`. Let `θ` be the highest root.

* `IsChainA b a`: the base `b` consists of the roots `a 0, …, a (r - 1)`, which form a chain of type `A_r`; `exists_isChainA`: this holds for some base of a group
  of type `A_r`.
* `IsCoord a ν z`: the integer vector `z` of length `r + 1` gives coordinates of the weight `ν`: `⟨ν, a_t^∨⟩ = z t - z (t + 1)`. It is unique up to a constant.
* `IsChainA.root_ne`, `IsChainA.exists_eq`, `IsChainA.isTypeAFamily`: the roots are `E i - E j` for `i ≠ j`, where `E j = -(a 0 + … + a (j - 1))`, and the coroot
  of `E i - E j` takes the value `z i - z j`.
* `IsNatural`, `IsChainA.exists_isNatural`: the natural module, for `p` not dividing `r + 1`. Its trace form is then not degenerate on the torus.
* `LinkA`, `linkageA`: the relation `Linked`, in coordinates and for all Levi subgroups in the chain `A_r ⊃ A_{r - 1} ⊃ …`, satisfies the axioms `LinkageA`.
* `Linked.lt_of_typeA`: if `mu ≠ lam` is linked to `lam`, `p ≠ 2` and `p ∤ r + 1`, then `⟨lam + ρ, θ^∨⟩ > p`. This assumes that the fundamental weights exist in `X(T)`
  (`HasFundamental b`), for instance that `G` is simply connected.
* `Linked.two_mul_le_finrank_of_typeA`: if `mu ≠ lam` is linked to `lam`, `lam` is restricted, `p ≠ 2` and `r ≥ 2`, then `dim L(lam) ≥ 2 p`. If `p` divides `r + 1`
  this follows from `⟨lam, θ^∨⟩ ≥ 2` and `r + 1 ≥ p`.
* `exists_hwTwoMul_A`: so `HwTwoMul b p` holds in type `A_r`, `r ≥ 2`, `p ≠ 2`.
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct ReflectionParabolic

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

/-! ### Coordinates for a base of type `A` -/

section Coordinates

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}

/-- The base `b` consists of the roots `a 0, …, a (r - 1)`, which form a chain of type `A_r`. -/
structure IsChainA (b : (reductiveRootDatum I hred hT).Base) {r : ℕ} (a : Fin r → rootSet I hT.isTorus) : Prop where
  mem_support : ∀ i, i ∈ b.support ↔ ∃ t, a t = i
  pairing : ∀ s t, (weylRootDatum I hred hT).coroot (a s).1 (a t).1 = CartanMatrix.A r s t

/-- A base with the Cartan matrix of type `A_r` is a chain. -/
theorem exists_isChainA {r : ℕ} (h : IsOfDynkinType I hred hT (.A r)) :
    ∃ (b : (reductiveRootDatum I hred hT).Base) (a : Fin r → rootSet I hT.isTorus), IsChainA b a := by
  have := finite_rootSet_subtype I hT
  obtain ⟨b, e, he⟩ := h
  refine ⟨b, fun t => (e t).1, fun i => ⟨fun hi => ⟨e.symm ⟨i, hi⟩, by simp⟩, ?_⟩, fun s t => ?_⟩
  · rintro ⟨t, rfl⟩; exact (e t).2
  · have h1 : b.cartanMatrix (e t) (e s) = CartanMatrix.A r t s := congrFun (congrFun he t) s
    rw [RootPairing.Base.cartanMatrix_eq_pairing] at h1
    refine Eq.trans h1 ?_
    simp only [CartanMatrix.A, Matrix.of_apply, eq_comm (a := t), or_comm]

/-- The vector `z` gives coordinates of `ν`: `⟨ν, a_t^∨⟩ = z t - z (t + 1)`. The vector is unique up to a constant vector. -/
def IsCoord {r : ℕ} (a : Fin r → rootSet I hT.isTorus) (ν : CharLattice k I) (z : Fin (r + 1) → ℤ) : Prop :=
  ∀ t : Fin r, z t.castSucc - z t.succ = (weylRootDatum I hred hT).coroot (a t).1 ν

section Coord

variable {r : ℕ} {a : Fin r → rootSet I hT.isTorus}

local notation "Crd" => IsCoord (hred := hred) (hT := hT) a

theorem IsCoord.add {ν ν' : CharLattice k I} {z z' : Fin (r + 1) → ℤ} (h : Crd ν z) (h' : Crd ν' z') : Crd (ν + ν') (z + z') := fun t => by
  rw [map_add, ← h, ← h']; simp only [Pi.add_apply]; ring

theorem IsCoord.sub {ν ν' : CharLattice k I} {z z' : Fin (r + 1) → ℤ} (h : Crd ν z) (h' : Crd ν' z') : Crd (ν - ν') (z - z') := fun t => by
  rw [map_sub, ← h, ← h']; simp only [Pi.sub_apply]; ring

theorem IsCoord.zsmul {ν : CharLattice k I} {z : Fin (r + 1) → ℤ} (h : Crd ν z) (n : ℤ) : Crd (n • ν) (n • z) := fun t => by
  rw [map_zsmul, ← h]; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem IsCoord.zero : Crd 0 0 := fun t => by simp

variable (hred) in
/-- Every weight has coordinates. -/
theorem exists_isCoord (a : Fin r → rootSet I hT.isTorus) (ν : CharLattice k I) : ∃ z, IsCoord (hred := hred) (hT := hT) a ν z :=
  ⟨fun j => -∑ t : Fin r with t.val < j.val, (weylRootDatum I hred hT).coroot (a t).1 ν, fun t => by
    have : (Finset.univ.filter fun s : Fin r => s.val < t.succ.val) = insert t (Finset.univ.filter fun s : Fin r => s.val < t.castSucc.val) := by
      ext s; simp [Fin.ext_iff]; omega
    beta_reduce
    rw [this, Finset.sum_insert (by simp)]; ring⟩

/-- Coordinates with the same sum agree. -/
theorem IsCoord.unique {ν : CharLattice k I} {z z' : Fin (r + 1) → ℤ} (h : Crd ν z) (h' : Crd ν z') (hs : ∑ i, z i = ∑ i, z' i) : z = z' := by
  have h1 : ∀ j, z j - z' j = z 0 - z' 0 := fun j => by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih => have := h j; have := h' j; omega
  have h2 : ∑ j : Fin (r + 1), (z j - z' j) = (r + 1) * (z 0 - z' 0) := by
    rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  rw [Finset.sum_sub_distrib, hs, sub_self] at h2
  have h3 : z 0 - z' 0 = 0 := (mul_eq_zero.1 h2.symm).resolve_left (by positivity)
  funext j
  have := h1 j
  omega

/-- Coordinates of a dominant weight are decreasing. -/
theorem IsCoord.antitone {b : (reductiveRootDatum I hred hT).Base} (h : IsChainA b a) {ν : CharLattice k I} {z : Fin (r + 1) → ℤ} (hz : Crd ν z)
    (hν : Dominant b ν) : Antitone z := Fin.antitone_iff_succ_le.2 fun t => by
  have h1 := hν (a t) ((h.mem_support _).2 ⟨t, rfl⟩)
  have := hz t
  omega

/-- The differences `E i - E j` are the roots; `E j = -(a 0 + … + a (j - 1))`. -/
def chainE {X : Type*} [AddCommGroup X] {r : ℕ} (a : Fin r → X) (j : Fin (r + 1)) : X := -∑ t : Fin r with t.val < j.val, a t

theorem chainE_zero {X : Type*} [AddCommGroup X] {r : ℕ} (a : Fin r → X) : chainE a 0 = 0 := by simp [chainE]

theorem chainE_succ {X : Type*} [AddCommGroup X] {r : ℕ} (a : Fin r → X) (t : Fin r) : chainE a t.succ = chainE a t.castSucc - a t := by
  have : (Finset.univ.filter fun s : Fin r => s.val < t.succ.val) = insert t (Finset.univ.filter fun s : Fin r => s.val < t.castSucc.val) := by
    ext s; simp [Fin.ext_iff]; omega
  rw [chainE, chainE, this, Finset.sum_insert (by simp)]; abel

theorem IsChainA.isCoord_simple {b : (reductiveRootDatum I hred hT).Base} (h : IsChainA b a) (t : Fin r) :
    Crd (a t).1 (Pi.single t.castSucc 1 - Pi.single t.succ 1) := fun s => by
  rw [h.pairing]
  simp only [CartanMatrix.A, Matrix.of_apply, Pi.sub_apply, Pi.single_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> omega

theorem IsChainA.isCoord_chainE {b : (reductiveRootDatum I hred hT).Base} (h : IsChainA b a) (j : Fin (r + 1)) :
    Crd (chainE (Subtype.val ∘ a) j) (Pi.single j 1 - Pi.single 0 1) := by
  induction j using Fin.induction with
  | zero => rw [chainE_zero, sub_self]; exact IsCoord.zero
  | succ j ih =>
    rw [chainE_succ]
    have h1 : (Pi.single j.succ 1 - Pi.single 0 1 : Fin (r + 1) → ℤ) = Pi.single j.castSucc 1 - Pi.single 0 1 - (Pi.single j.castSucc 1 - Pi.single j.succ 1) := by
      funext i; simp only [Pi.sub_apply]; ring
    rw [h1]
    exact ih.sub (h.isCoord_simple j)

theorem IsChainA.isCoord_root {b : (reductiveRootDatum I hred hT).Base} (h : IsChainA b a) (i j : Fin (r + 1)) :
    Crd (chainE (Subtype.val ∘ a) i - chainE (Subtype.val ∘ a) j) (Pi.single i 1 - Pi.single j 1) := by
  convert (h.isCoord_chainE i).sub (h.isCoord_chainE j) using 1
  funext l; simp only [Pi.sub_apply]; ring

/-- `E i - E j` is a root for `i < j`, and its coroot is the difference of the coordinates `i` and `j`. -/
theorem IsChainA.root_lt {b : (reductiveRootDatum I hred hT).Base} (h : IsChainA b a) {i j : Fin (r + 1)} (hij : i < j) :
    chainE (Subtype.val ∘ a) i - chainE (Subtype.val ∘ a) j ∈ rootSet I hT.isTorus ∧
      ∀ {ν z}, Crd ν z → (weylRootDatum I hred hT).coroot (chainE (Subtype.val ∘ a) i - chainE (Subtype.val ∘ a) j) ν = z i - z j := by
  induction j using Fin.induction with
  | zero => exact absurd hij (Fin.not_lt_zero _)
  | succ j ih =>
    rcases (Fin.le_castSucc_iff.2 hij).eq_or_lt with rfl | hlt
    · have h1 : chainE (Subtype.val ∘ a) j.castSucc - chainE (Subtype.val ∘ a) j.succ = (a j).1 := by rw [chainE_succ, Function.comp_apply]; abel
      rw [h1]
      exact ⟨(a j).2, fun hz => (hz j).symm⟩
    · obtain ⟨h1, h2⟩ := ih hlt
      have h3 : (weylRootDatum I hred hT).coroot (a j).1 (chainE (Subtype.val ∘ a) i - chainE (Subtype.val ∘ a) j.castSucc) = -1 := by
        rw [← h.isCoord_root i j.castSucc j]
        have h4 : i ≠ j.castSucc := hlt.ne
        have h5 : i ≠ j.succ := hij.ne
        simp [h4.symm, h5.symm, (Fin.castSucc_lt_succ (i := j)).ne']
      have h4 : (weylRootDatum I hred hT).s (a j).1 • (chainE (Subtype.val ∘ a) i - chainE (Subtype.val ∘ a) j.castSucc) = chainE (Subtype.val ∘ a) i - chainE (Subtype.val ∘ a) j.succ := by
        rw [(weylRootDatum I hred hT).s_smul (a j).2, h3, chainE_succ, Function.comp_apply]; abel
      have : Finite (WeylGroup k I) := finite_weylGroup I hT.isTorus
      have := Fintype.ofFinite (WeylGroup k I)
      have := free_charLattice I hT.isTorus
      have := moduleFinite_charLattice I hT.isTorus
      refine ⟨h4 ▸ (weylRootDatum I hred hT).smul_mem _ h1, fun {ν z} hz => ?_⟩
      rw [← h4, (weylRootDatum I hred hT).coroot_smul_eq _ h1, (weylRootDatum I hred hT).s_inv_smul (a j).2,
        (weylRootDatum I hred hT).s_smul (a j).2, map_sub, map_zsmul, h2 hz, h2 (h.isCoord_simple j), ← hz j]
      have h5 : i ≠ j.castSucc := hlt.ne
      have h6 : i ≠ j.succ := hij.ne
      simp [h5, h6, (Fin.castSucc_lt_succ (i := j)).ne]

theorem IsChainA.root_ne {b : (reductiveRootDatum I hred hT).Base} (h : IsChainA b a) {i j : Fin (r + 1)} (hij : i ≠ j) :
    chainE (Subtype.val ∘ a) i - chainE (Subtype.val ∘ a) j ∈ rootSet I hT.isTorus ∧
      ∀ {ν z}, Crd ν z → (weylRootDatum I hred hT).coroot (chainE (Subtype.val ∘ a) i - chainE (Subtype.val ∘ a) j) ν = z i - z j := by
  rcases lt_or_gt_of_ne hij with h1 | h1
  · exact h.root_lt h1
  · obtain ⟨h2, h3⟩ := h.root_lt h1
    have h4 : chainE (Subtype.val ∘ a) i - chainE (Subtype.val ∘ a) j = -(chainE (Subtype.val ∘ a) j - chainE (Subtype.val ∘ a) i) := by abel
    rw [h4]
    exact ⟨neg_mem_rootSet I hred hT h2, fun hz => by rw [coroot_neg_apply h2, h3 hz]; ring⟩

/-- A simple reflection exchanges two of the `E j`. -/
theorem IsChainA.smul_chainE {b : (reductiveRootDatum I hred hT).Base} (h : IsChainA b a) (t : Fin r) (i j : Fin (r + 1)) :
    (weylRootDatum I hred hT).s (a t).1 • (chainE (Subtype.val ∘ a) i - chainE (Subtype.val ∘ a) j) =
      chainE (Subtype.val ∘ a) (Equiv.swap t.castSucc t.succ i) - chainE (Subtype.val ∘ a) (Equiv.swap t.castSucc t.succ j) := by
  rw [(weylRootDatum I hred hT).s_smul (a t).2, ← h.isCoord_root i j t]
  have h1 : ∀ l : Fin (r + 1), chainE (Subtype.val ∘ a) (Equiv.swap t.castSucc t.succ l) = chainE (Subtype.val ∘ a) l -
      ((Pi.single l 1 : Fin (r + 1) → ℤ) t.castSucc - (Pi.single l 1 : Fin (r + 1) → ℤ) t.succ) • (a t).1 := fun l => by
    have h0 : t.castSucc ≠ t.succ := Fin.castSucc_lt_succ.ne
    rcases eq_or_ne l t.castSucc with rfl | h2
    · rw [Equiv.swap_apply_left, chainE_succ]; simp [h0.symm]
    · rcases eq_or_ne l t.succ with rfl | h3
      · rw [Equiv.swap_apply_right, chainE_succ]; simp [h0]
      · rw [Equiv.swap_apply_of_ne_of_ne h2 h3]; simp [h2.symm, h3.symm]
  rw [h1 i, h1 j]
  simp only [Pi.sub_apply, sub_smul]
  abel

/-- All roots are of the form `E i - E j`. -/
theorem IsChainA.exists_eq {b : (reductiveRootDatum I hred hT).Base} (h : IsChainA b a) (g : rootSet I hT.isTorus) :
    ∃ i j, i ≠ j ∧ g.1 = chainE (Subtype.val ∘ a) i - chainE (Subtype.val ∘ a) j := by
  have := finite_rootSet_subtype I hT
  have := isReduced_reductiveRootDatum I hred hT
  have hs : ∀ i j : rootSet I hT.isTorus, ((reductiveRootDatum I hred hT).reflectionPerm j i).1 = (weylRootDatum I hred hT).s j.1 • i.1 := fun i j => rfl
  refine b.induction_reflect g (p := fun g => ∃ i j, i ≠ j ∧ g.1 = chainE (Subtype.val ∘ a) i - chainE (Subtype.val ∘ a) j) ?_ ?_ ?_
  · rintro g ⟨i, j, hij, hg⟩
    refine ⟨j, i, hij.symm, ?_⟩
    rw [hs, (weylRootDatum I hred hT).s_smul g.2, (weylRootDatum I hred hT).coroot_self g.2, hg]; abel
  · intro g hg
    obtain ⟨t, rfl⟩ := (h.mem_support g).1 hg
    exact ⟨t.castSucc, t.succ, Fin.castSucc_lt_succ.ne, by rw [chainE_succ, Function.comp_apply]; abel⟩
  · rintro g l ⟨i, j, hij, hg⟩ hl
    obtain ⟨t, rfl⟩ := (h.mem_support l).1 hl
    exact ⟨_, _, (Equiv.swap t.castSucc t.succ).injective.ne hij, by rw [hs, hg, h.smul_chainE]⟩

/-- The roots form a family of type `A` in the sense of `IsTypeAFamily`. -/
theorem IsChainA.isTypeAFamily {b : (reductiveRootDatum I hred hT).Base} (h : IsChainA b a) : IsTypeAFamily hred hT fun i j => chainE (Subtype.val ∘ a) i - chainE (Subtype.val ∘ a) j where
  mem i j hij := (h.root_ne hij).1
  add i j l := by abel
  pairing i j hij l m := by
    rw [(h.root_ne hij).2 (h.isCoord_root l m)]
    simp only [Pi.sub_apply, Pi.single_apply]
    ring
  orth g hg h0 := by
    obtain ⟨i, j, -, h1⟩ := h.exists_eq ⟨g, hg⟩
    exact absurd h1 (h0 i j)

/-- The coordinates of an element of the positive cone. -/
theorem IsChainA.exists_isCoord_posCone {b : (reductiveRootDatum I hred hT).Base} (h : IsChainA b a) {x : CharLattice k I} (hx : x ∈ posCone b) :
    ∃ n : Fin r → ℕ, x = ∑ t, n t • (a t).1 := by
  classical
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    obtain ⟨t, rfl⟩ := (h.mem_support i).1 hi
    exact ⟨Pi.single t 1, by rw [Finset.sum_eq_single t (fun s _ hs => by simp [hs]) (by simp)]; simp⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, rfl⟩ := hx
    obtain ⟨m, rfl⟩ := hy
    exact ⟨n + m, by simp [add_smul, Finset.sum_add_distrib]⟩

theorem IsChainA.isCoord_sum {b : (reductiveRootDatum I hred hT).Base} (h : IsChainA b a) (n : Fin r → ℤ) :
    Crd (∑ t, n t • (a t).1) (∑ t, n t • (Pi.single t.castSucc 1 - Pi.single t.succ 1)) := fun s => by
  rw [map_sum, Finset.sum_apply, Finset.sum_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun t _ => (h.isCoord_simple t).zsmul (n t) s

end Coord

theorem sum_single_sub {r : ℕ} (n : Fin r → ℤ) : ∑ j, (∑ t, n t • (Pi.single t.castSucc 1 - Pi.single t.succ 1 : Fin (r + 1) → ℤ)) j = 0 := by
  simp only [Finset.sum_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun t _ => by simp [← Finset.mul_sum, Finset.sum_sub_distrib]

theorem single_sub_zero_nonneg {r : ℕ} {n : Fin r → ℤ} (hn : ∀ t, 0 ≤ n t) :
    0 ≤ (∑ t, n t • (Pi.single t.castSucc 1 - Pi.single t.succ 1 : Fin (r + 1) → ℤ)) 0 ∧
      (∑ t, n t • (Pi.single t.castSucc 1 - Pi.single t.succ 1 : Fin (r + 1) → ℤ)) (Fin.last r) ≤ 0 := by
  simp only [Finset.sum_apply]
  constructor
  · refine Finset.sum_nonneg fun t _ => ?_
    have := hn t
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_eq_of_ne (Fin.succ_ne_zero t).symm, sub_zero]
    refine mul_nonneg this ?_
    rw [Pi.single_apply]; split_ifs <;> simp
  · refine Finset.sum_nonpos fun t _ => ?_
    have := hn t
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_eq_of_ne (Fin.castSucc_lt_last t).ne', zero_sub]
    refine mul_nonpos_of_nonneg_of_nonpos this ?_
    rw [Pi.single_apply]; split_ifs <;> simp

/-- If `lam - μ` is a sum of simple roots, then `lam` and `μ` have coordinates `l`, `m` with the same sum, and `m 0 ≤ l 0`, `l r ≤ m r`. -/
theorem IsChainA.of_mem_posCone {r : ℕ} {a : Fin r → rootSet I hT.isTorus} {b : (reductiveRootDatum I hred hT).Base} (h : IsChainA b a) {lam μ : CharLattice k I}
    (hx : lam - μ ∈ posCone b) {l m : Fin (r + 1) → ℤ} (hl : IsCoord (hred := hred) (hT := hT) a lam l) (hm : IsCoord (hred := hred) (hT := hT) a μ m)
    (hs : ∑ i, m i = ∑ i, l i) : m 0 ≤ l 0 ∧ l (Fin.last r) ≤ m (Fin.last r) := by
  obtain ⟨n, hn⟩ := h.exists_isCoord_posCone hx
  have h1 := h.isCoord_sum fun t => (n t : ℤ)
  simp only [natCast_zsmul] at h1
  rw [← hn] at h1
  have h2 := (hl.sub hm).unique h1 (by
    have := sum_single_sub fun t => (n t : ℤ)
    simp only [natCast_zsmul] at this
    rw [this]; simp [hs])
  have h3 := single_sub_zero_nonneg (n := fun t => (n t : ℤ)) fun t => Int.natCast_nonneg _
  simp only [natCast_zsmul] at h3
  rw [← h2] at h3
  simp only [Pi.sub_apply] at h3
  omega

/-! ### The dimension of simple modules with restricted highest weight -/

theorem IsCoord.sum_coroot {r : ℕ} {a : Fin r → rootSet I hT.isTorus} {ν : CharLattice k I} {z : Fin (r + 1) → ℤ}
    (h : IsCoord (hred := hred) (hT := hT) a ν z) : ∑ t, (weylRootDatum I hred hT).coroot (a t).1 ν = z 0 - z (Fin.last r) := by
  rw [← Finset.sum_congr rfl fun t _ => h t, Finset.sum_sub_distrib]
  have h1 := Fin.sum_univ_succ z
  rw [Fin.sum_univ_castSucc] at h1
  linarith

variable {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V}
  {b : (reductiveRootDatum I hred hT).Base} {r : ℕ} {a : Fin r → rootSet I hT.isTorus}

/-- The coordinate vectors of the weights of a simple module with restricted highest weight form a set which is closed under strings. -/
theorem IsChainA.exists_stringClosed (h : IsChainA b a) (p : ℕ) [Fact p.Prime] [CharP k p] (hρ : IsRational ρ) (hs : NoSub ρ) {lam : CharLattice k I}
    (hlam : IsHighest b ρ lam) (hr : Restricted b p lam) {z : Fin (r + 1) → ℤ} (hz : IsCoord (hred := hred) (hT := hT) a lam z) :
    ∃ T : Finset (Fin (r + 1) → ℤ), IntVector.StringClosed Finset.univ (T : Set (Fin (r + 1) → ℤ)) ∧ z ∈ T ∧ T.card ≤ Module.finrank k V := by
  classical
  have hfin : {μ | wt I ρ μ ≠ ⊥}.Finite := finite_weights hT ρ
  let P : CharLattice k I → (Fin (r + 1) → ℤ) → Prop := fun ν w => IsCoord (hred := hred) (hT := hT) a ν w ∧ ∑ i, w i = ∑ i, z i
  let F : CharLattice k I → Fin (r + 1) → ℤ := fun ν => if h : ∃ w, P ν w then h.choose else 0
  have hF : ∀ {ν w}, P ν w → F ν = w := fun {ν w} hw => by
    have h1 : ∃ w, P ν w := ⟨w, hw⟩
    have h2 := h1.choose_spec
    change (if h : ∃ w, P ν w then h.choose else 0) = w
    rw [dite_eq_left h1]
    exact h2.1.unique hw.1 (h2.2.trans hw.2.symm)
  let T := (hfin.toFinset.filter fun ν => ∃ w, P ν w).image F
  have hT' : ∀ w, w ∈ T ↔ ∃ ν, wt I ρ ν ≠ ⊥ ∧ P ν w := fun w => by
    simp only [T, Finset.mem_image, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ν, ⟨h1, w', h2⟩, rfl⟩
      exact ⟨ν, h1, by rwa [hF h2]⟩
    · rintro ⟨ν, h1, h2⟩
      exact ⟨ν, ⟨h1, w, h2⟩, hF h2⟩
  refine ⟨T, ?_, (hT' z).2 ⟨lam, hlam.ne_bot, hz, rfl⟩, ?_⟩
  · intro w hw i _ j _ hij t ht0 ht
    obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le ht0
    obtain ⟨ν, h1, h2, h3⟩ := (hT' w).1 (Finset.mem_coe.1 hw)
    rw [show IntVector.move w i j t = w - (t : ℤ) • (Pi.single i 1 - Pi.single j 1) by funext l; simp [IntVector.move, Pi.single_apply]; split_ifs <;> ring]
    refine Finset.mem_coe.2 <| (hT' _).2 ⟨ν - t • (chainE (Subtype.val ∘ a) i - chainE (Subtype.val ∘ a) j), ?_, ?_, ?_⟩
    · exact wt_sub_ne_bot_of_typeA p hρ hs hlam hr h.isTypeAFamily hij h1 (by rw [(h.root_ne hij).2 h2]; exact ht)
    · rw [← natCast_zsmul]; exact h2.sub ((h.isCoord_root i j).zsmul t)
    · rw [← h3]; simp [Finset.sum_sub_distrib, ← Finset.mul_sum]
  · refine Finset.card_image_le.trans ((Finset.card_le_card (Finset.filter_subset _ _)).trans ?_)
    exact card_le_finrank hT _ fun μ hμ => hfin.mem_toFinset.1 hμ

end Coordinates

/-! ### Natural modules -/

section Natural

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}

variable (hred hT) in
/-- A module whose restriction to the subgroup of type `A_r` with simple roots `a` is the sum of the natural module and a trivial module: its weights `ε j` have
multiplicity one, the weights `ε (s 0), …, ε (s r)` are those of the natural module, and the other weights are orthogonal to the coroots. Its trace form is not
degenerate on the Lie algebra of the torus (`gram`). -/
structure IsNatural {r : ℕ} (a : Fin r → rootSet I hT.isTorus) {d M : ℕ} (σ : Representation k (WithConv (A →ₐ[k] k)) (Fin d → k)) (ε : Fin M → CharLattice k I)
    (s : Fin (r + 1) → Fin M) : Prop where
  rational : IsRational σ
  inj : Function.Injective ε
  finrank_wt : ∀ j, Module.finrank k (wt I σ (ε j)) = 1
  exists_eq : ∀ ν, wt I σ ν ≠ ⊥ → ∃ j, ε j = ν
  inj_s : Function.Injective s
  sub_succ : ∀ t : Fin r, ε (s t.castSucc) - ε (s t.succ) = (a t).1
  coroot : ∀ (t : Fin r) (j : Fin M), (weylRootDatum I hred hT).coroot (a t).1 (ε j) = (if j = s t.castSucc then 1 else 0) - (if j = s t.succ then 1 else 0)
  gram : ∃ (D : ℕ) (y : Fin D → CocharLattice k I), D = Module.finrank ℤ (CharLattice k I) ∧
    (Matrix.of fun i j => ((∑ l, y i (ε l) * y j (ε l) : ℤ) : k)).det ≠ 0

variable {r : ℕ} {a : Fin r → rootSet I hT.isTorus} {d M : ℕ} {σ : Representation k (WithConv (A →ₐ[k] k)) (Fin d → k)} {ε : Fin M → CharLattice k I}
  {s : Fin (r + 1) → Fin M} {b : (reductiveRootDatum I hred hT).Base}

theorem IsNatural.wtGram_eq (h : IsNatural hred hT a σ ε s) (y z : CocharLattice k I) : wtGram σ I y z = ∑ l, y (ε l) * z (ε l) := by
  classical
  rw [wtGram_eq_sum (Finset.univ.image ε) (fun ν hν => by obtain ⟨j, rfl⟩ := h.exists_eq ν hν; simp), Finset.sum_image fun _ _ _ _ h' => h.inj h']
  exact Finset.sum_congr rfl fun j _ => by rw [h.finrank_wt]; simp

theorem IsNatural.wtGram_coroot (h : IsNatural hred hT a σ ε s) (t : Fin r) :
    wtGram σ I ((weylRootDatum I hred hT).coroot (a t).1) ((weylRootDatum I hred hT).coroot (a t).1) = 2 := by
  have h0 : s t.castSucc ≠ s t.succ := h.inj_s.ne Fin.castSucc_lt_succ.ne
  have h1 : ∀ l, (weylRootDatum I hred hT).coroot (a t).1 (ε l) * (weylRootDatum I hred hT).coroot (a t).1 (ε l) =
      (if l = s t.castSucc then 1 else 0) + (if l = s t.succ then 1 else 0) := fun l => by
    rw [h.coroot]
    by_cases h2 : l = s t.castSucc
    · subst h2; simp [h0]
    · by_cases h3 : l = s t.succ <;> simp [h2, h3, h0.symm]
  rw [h.wtGram_eq, Finset.sum_congr rfl fun l _ => h1 l, Finset.sum_add_distrib]
  simp

theorem IsNatural.nondegenerate (h : IsNatural hred hT a σ ε s) (hb : IsChainA b a) (h2 : (2 : k) ≠ 0) : h.rational.traceForm.Nondegenerate := by
  obtain ⟨D, y, hD, hdet⟩ := h.gram
  refine nondegenerate_of_gram b h.rational y (by simpa using hD) ?_ fun i hi => ?_
  · simp only [h.wtGram_eq]; exact hdet
  · obtain ⟨t, rfl⟩ := (hb.mem_support i).1 hi
    rw [h.wtGram_coroot]; exact_mod_cast h2

theorem IsNatural.eq_add_chainE (h : IsNatural hred hT a σ ε s) (i : Fin (r + 1)) : ε (s i) = ε (s 0) + chainE (Subtype.val ∘ a) i := by
  induction i using Fin.induction with
  | zero => rw [chainE_zero, add_zero]
  | succ i ih => rw [chainE_succ, Function.comp_apply, ← h.sub_succ, ih]; abel

theorem IsNatural.isCoord (h : IsNatural hred hT a σ ε s) (i : Fin (r + 1)) : IsCoord (hred := hred) (hT := hT) a (ε (s i)) (Pi.single i 1) := fun t => by
  rw [h.coroot]
  simp only [Pi.single_apply, h.inj_s.eq_iff, eq_comm]

/-- If `ε j` and `ε (s 0)` are congruent modulo the root lattice then `ε j` is a weight of the natural module. -/
theorem IsNatural.exists_of_sub (h : IsNatural hred hT a σ ε s) (hb : IsChainA b a) {j : Fin M} {n : Fin r → ℤ}
    (hn : ε j - ε (s 0) = ∑ t, n t • (a t).1) : ∃ i, s i = j := by
  by_contra! hj
  have h1 : IsCoord (hred := hred) (hT := hT) a (ε j) 0 := fun t => by
    rw [h.coroot, ite_eq_right (hj _).symm, ite_eq_right (hj _).symm]; simp
  have h2 := h1.sub (h.isCoord 0)
  rw [hn] at h2
  have h3 := hb.isCoord_sum n
  have h4 := sum_single_sub n
  set z := ∑ t, n t • (Pi.single t.castSucc 1 - Pi.single t.succ 1 : Fin (r + 1) → ℤ)
  -- the coordinates of `ε j - ε (s 0)` have sum `-1` modulo `r + 1`
  have h5 : IsCoord (hred := hred) (hT := hT) a (∑ t, n t • (a t).1) (z - fun _ => z 0) := fun t => by rw [← h3 t]; simp
  have h6 : ∀ i, z i - z 0 = (0 - Pi.single 0 1 : Fin (r + 1) → ℤ) i + 1 := fun i => by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih => have := h2 i; have := h3 i; omega
  have h7 : ∑ i, (z i - z 0) = r := by
    rw [Finset.sum_congr rfl fun i _ => h6 i]
    simp [Finset.sum_add_distrib]
  rw [Finset.sum_sub_distrib, h4, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, zero_sub] at h7
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have h8 : ε j = ε (s 0) := sub_eq_zero.1 (by rw [hn]; simp)
    exact hj 0 (h.inj h8).symm
  · have h8 : ((r + 1 : ℕ) : ℤ) ∣ r := ⟨-z 0, by linarith⟩
    have := Int.le_of_dvd (by exact_mod_cast hr) h8
    push_cast at this; omega

theorem IsNatural.exists_of_mem_posCone (h : IsNatural hred hT a σ ε s) (hb : IsChainA b a) {j : Fin M} (hj : ε j - ε (s 0) ∈ posCone b) : j = s 0 := by
  obtain ⟨n, hn⟩ := hb.exists_isCoord_posCone hj
  obtain ⟨i, rfl⟩ := h.exists_of_sub hb (n := fun t => (n t : ℤ)) (by simpa using hn)
  have h1 : ε (s i) - ε (s 0) = 0 := by
    obtain ⟨y, hy⟩ := exists_posOn b
    obtain ⟨h2, h3⟩ := hy.nonneg hj
    refine h3 (le_antisymm ?_ h2)
    rw [h.eq_add_chainE, add_sub_cancel_left, chainE, map_neg, map_sum, neg_nonpos]
    exact Finset.sum_nonneg fun t _ => (hy _ ((hb.mem_support _).2 ⟨t, rfl⟩)).le
  exact h.inj (sub_eq_zero.1 h1)

/-- The vectors of weight `ε (s 0)` are fixed by the positive root subgroups. -/
theorem IsNatural.exists_fixed (h : IsNatural hred hT a σ ε s) (hb : IsChainA b a) : ∃ x ∈ wt I σ (ε (s 0)), x ≠ 0 ∧
    ∀ i : rootSet I hT.isTorus, b.IsPos i → ∀ c, σ (rootPt I hred hT i.2 c) x = x := by
  have h0 : wt I σ (ε (s 0)) ≠ ⊥ := fun h0 => by have := h.finrank_wt (s 0); rw [h0, finrank_bot] at this; omega
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 h0
  refine ⟨x, hx, hx0, fun i hi c => rootPt_apply_of_wt hred hT h.rational i.2 hx (fun n hn => ?_) c⟩
  by_contra h1
  obtain ⟨j, hj⟩ := h.exists_eq _ h1
  have h2 : ε j - ε (s 0) = n • i.1 := by rw [hj]; abel
  have h3 := h.exists_of_mem_posCone hb (h2 ▸ AddSubmonoid.nsmul_mem _ (mem_posCone_of_isPos hi) n)
  rw [h3, sub_self] at h2
  obtain ⟨y, hy⟩ := exists_posOn b
  have h4 := congrArg y h2
  rw [map_zero, map_nsmul, nsmul_eq_mul] at h4
  have h5 := hy.pos_of_isPos hi
  have : (0 : ℤ) < n * y i.1 := mul_pos (by exact_mod_cast hn) h5
  omega

/-- **Translation by the natural module.** -/
theorem IsNatural.translate (h : IsNatural hred hT a σ ε s) (hb : IsChainA b a) {mu lam : CharLattice k I} (hl : Linked b mu lam) :
    ∃ i, Linked b (mu + ε (s 0)) (lam + ε (s i)) := by
  obtain ⟨x, hx, hx0, hfix⟩ := h.exists_fixed hb
  obtain ⟨ν, h1, -, h2⟩ := hl.translate_of_fixed h.rational hx hx0 hfix
  obtain ⟨j, rfl⟩ := h.exists_eq ν h1
  obtain ⟨n, hn⟩ := hb.exists_isCoord_posCone h2.sub_mem
  obtain ⟨m, hm⟩ := hb.exists_isCoord_posCone hl.sub_mem
  obtain ⟨i, rfl⟩ := h.exists_of_sub hb (j := j) (n := fun t => (n t : ℤ) - m t) (by
    simp only [sub_smul, natCast_zsmul, Finset.sum_sub_distrib]
    rw [← hn, ← hm]; abel)
  exact ⟨i, h2⟩

variable (hred hT) in
/-- Coordinates of `ν + ρ`, where `ρ = (r, r - 1, …, 0)` up to a constant. -/
def IsRhoCoord {r : ℕ} (a : Fin r → rootSet I hT.isTorus) (ν : CharLattice k I) (z : Fin (r + 1) → ℤ) : Prop :=
  IsCoord (hred := hred) (hT := hT) a ν fun j => z j + (j.val : ℤ)

theorem IsRhoCoord.sub_eq {ν : CharLattice k I} {z : Fin (r + 1) → ℤ} (h : IsRhoCoord hred hT a ν z) (t : Fin r) :
    z t.castSucc - z t.succ = (weylRootDatum I hred hT).coroot (a t).1 ν + 1 := by
  have := h t
  simp only [Fin.val_castSucc, Fin.val_succ] at this
  push_cast at this
  omega

theorem isRhoCoord_iff {ν : CharLattice k I} {z : Fin (r + 1) → ℤ} : IsRhoCoord hred hT a ν z ↔
    ∀ t : Fin r, z t.castSucc - z t.succ = (weylRootDatum I hred hT).coroot (a t).1 ν + 1 :=
  ⟨fun h => h.sub_eq, fun h t => by have := h t; simp only [Fin.val_castSucc, Fin.val_succ]; push_cast; omega⟩

/-- The difference of the coordinates in terms of the simple roots. -/
theorem IsChainA.exists_sub_eq (hb : IsChainA b a) {mu lam : CharLattice k I} (h : lam - mu ∈ posCone b) {m l : Fin (r + 1) → ℤ} (hm : IsRhoCoord hred hT a mu m)
    (hl : IsRhoCoord hred hT a lam l) (hs : ∑ i, m i = ∑ i, l i) : ∃ n : Fin r → ℕ, lam - mu = ∑ t, n t • (a t).1 ∧
      l - m = ∑ t, (n t : ℤ) • (Pi.single t.castSucc 1 - Pi.single t.succ 1) := by
  obtain ⟨n, hn⟩ := hb.exists_isCoord_posCone h
  refine ⟨n, hn, ?_⟩
  have h1 := hb.isCoord_sum fun t => (n t : ℤ)
  simp only [natCast_zsmul] at h1
  rw [← hn] at h1
  have h2 : IsCoord (hred := hred) (hT := hT) a (lam - mu) (l - m) := by
    convert IsCoord.sub hl hm using 1
    funext i; simp
  have h3 := h2.unique h1 (by
    have := sum_single_sub fun t => (n t : ℤ)
    simp only [natCast_zsmul] at this
    rw [this]; simp [hs])
  simpa using h3

theorem IsChainA.first_last_le (hb : IsChainA b a) {mu lam : CharLattice k I} (h : lam - mu ∈ posCone b) {m l : Fin (r + 1) → ℤ} (hm : IsRhoCoord hred hT a mu m)
    (hl : IsRhoCoord hred hT a lam l) (hs : ∑ i, m i = ∑ i, l i) : m 0 ≤ l 0 ∧ l (Fin.last r) ≤ m (Fin.last r) := by
  obtain ⟨n, -, hn⟩ := hb.exists_sub_eq h hm hl hs
  have h3 := single_sub_zero_nonneg (n := fun t => (n t : ℤ)) fun t => Int.natCast_nonneg _
  rw [← hn] at h3
  simp only [Pi.sub_apply] at h3
  omega

theorem IsRhoCoord.strictAnti (hb : IsChainA b a) {ν : CharLattice k I} {z : Fin (r + 1) → ℤ} (hz : IsRhoCoord hred hT a ν z) (hν : Dominant b ν) : StrictAnti z :=
  Fin.strictAnti_iff_succ_lt.2 fun t => by
    have h1 := hν (a t) ((hb.mem_support _).2 ⟨t, rfl⟩)
    have := hz.sub_eq t
    omega

theorem IsChainA.injective (hb : IsChainA b a) : Function.Injective a := fun t t' h => by
  have h1 := hb.pairing t t'
  rw [h, (weylRootDatum I hred hT).coroot_self (a t').2] at h1
  simp only [CartanMatrix.A, Matrix.of_apply] at h1
  by_contra h2
  rw [ite_eq_right h2] at h1
  split_ifs at h1; omega

theorem IsChainA.sum_support (hb : IsChainA b a) {X : Type*} [AddCommMonoid X] (f : rootSet I hT.isTorus → X) : ∑ i ∈ b.support, f i = ∑ t, f (a t) := by
  classical
  have h1 : b.support = Finset.univ.image a := by ext i; rw [hb.mem_support]; simp
  rw [h1, Finset.sum_image fun _ _ _ _ h => hb.injective h]

/-- **The Casimir operator in coordinates.** -/
theorem IsNatural.dvd (h : IsNatural hred hT a σ ε s) (hb : IsChainA b a) (p : ℕ) [Fact p.Prime] [CharP k p] (hp2 : p ≠ 2) {mu lam : CharLattice k I}
    (hl : Linked b mu lam) {m l : Fin (r + 1) → ℤ} (hm : IsRhoCoord hred hT a mu m) (hl' : IsRhoCoord hred hT a lam l) (hs : ∑ i, m i = ∑ i, l i) :
    (p : ℤ) ∣ ∑ i, l i ^ 2 - ∑ i, m i ^ 2 := by
  classical
  obtain ⟨n, hn, hn'⟩ := hb.exists_sub_eq hl.sub_mem hm hl' hs
  have hp : ¬ p ∣ 2 := fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 hd)
  have h2 : (2 : k) ≠ 0 := fun h0 => hp ((CharP.cast_eq_zero_iff k p 2).1 (by exact_mod_cast h0))
  let n' : rootSet I hT.isTorus → ℤ := fun i => ∑ t with a t = i, (n t : ℤ)
  have hinj : ∀ t, n' (a t) = n t := fun t => by
    have : (Finset.univ.filter fun t' => a t' = a t) = {t} := by
      ext t'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact hb.injective.eq_iff
    simp only [n', this, Finset.sum_singleton]
  have h3 := hl.dvd_sum p hp2 h.rational (h.nondegenerate hb h2) (q := fun _ => 1) (N := 2) (fun i hi => by
    obtain ⟨t, rfl⟩ := (hb.mem_support i).1 hi
    rw [h.wtGram_coroot]; rfl) (by exact_mod_cast hp) (n := n') (by
    rw [hb.sum_support, hn]; exact Finset.sum_congr rfl fun t _ => by rw [hinj, natCast_zsmul])
  rw [hb.sum_support] at h3
  convert h3 using 1
  have h4 : ∀ i, l i ^ 2 - m i ^ 2 = (l - m) i * (l i + m i) := fun i => by simp only [Pi.sub_apply]; ring
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ => h4 i, hn']
  simp only [Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hinj, map_add]
  have h5 := hm.sub_eq t
  have h6 := hl'.sub_eq t
  have h7 : ∀ i, ((n t : ℤ) • (Pi.single t.castSucc 1 - Pi.single t.succ 1) : Fin (r + 1) → ℤ) i * (l i + m i) =
      (if i = t.castSucc then n t * (l i + m i) else 0) - (if i = t.succ then n t * (l i + m i) else 0) := fun i => by
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun i _ => h7 i, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  linear_combination (n t : ℤ) * h5 + (n t : ℤ) * h6

end Natural

/-! ### Restriction to a Levi subgroup -/

/-- The relation on integer vectors for `LinkageA`: `m = μ + ρ` and `l = lam + ρ` in coordinates, for linked weights `μ`, `lam` of some connected reductive group
with a root system of type `A` and a module `V` as in `IsNatural`. -/
inductive LinkA (k : Type u) [Field k] [IsAlgClosed k] : ∀ n, (Fin n → ℤ) → (Fin n → ℤ) → Prop
  | zero (m l : Fin 0 → ℤ) : LinkA k 0 m l
  | mk {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
      {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I} {r : ℕ} {m l : Fin (r + 1) → ℤ}
      {b : (reductiveRootDatum I hred hT).Base} {a : Fin r → rootSet I hT.isTorus} (hb : IsChainA b a) {d M : ℕ}
      {σ : Representation k (WithConv (A →ₐ[k] k)) (Fin d → k)} {ε : Fin M → CharLattice k I} {s : Fin (r + 1) → Fin M} (hσ : IsNatural hred hT a σ ε s)
      {mu lam : CharLattice k I} (h : Linked b mu lam) (hm : IsRhoCoord hred hT a mu m) (hl : IsRhoCoord hred hT a lam l) (hs : ∑ i, m i = ∑ i, l i) :
      LinkA k (r + 1) m l

/-- Restriction to the Levi subgroup of type `A_{r - 1}` which belongs to the last `r` coordinates. -/
theorem LinkA.tail {n : ℕ} {m l : Fin (n + 1) → ℤ} (h : LinkA k (n + 1) m l) (h0 : m 0 = l 0) : LinkA k n (Fin.tail m) (Fin.tail l) := by
  classical
  cases h with
  | @mk A _ _ _ _ I _ _ hred hT _ _ _ b a hb d M σ ε s hσ mu lam h hm hl hs =>
  rcases n with _ | r
  · exact LinkA.zero _ _
  obtain ⟨c, hc, hcS⟩ := exists_cochar_vanishing_on I hred hT b {j | j.1 ≠ a 0}
  have hca : ∀ t : Fin r, cocharLatticeOf I c hc (a t.succ).1 = 0 := fun t =>
    (hcS ⟨a t.succ, (hb.mem_support _).2 ⟨_, rfl⟩⟩).2.2 (hb.injective.ne (Fin.succ_ne_zero t))
  have hc0 : ∀ i ∈ b.support, 0 ≤ cocharLatticeOf I c hc i.1 := fun i hi => (hcS ⟨i, hi⟩).1
  obtain ⟨hdomC, hredC⟩ := isReductive_dynamicLevi hred c
  have hCI : dynamicLeviIdeal k A c ≤ I := (dynamicLeviIdeal_le_iff_cocharFactorsThrough c hT).2 hc
  have : Algebra.FiniteType k (A ⧸ dynamicLeviIdeal k A c) := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  have hTC : IsMaxTorusIdeal k (A ⧸ dynamicLeviIdeal k A c) (Ideal.map (Ideal.Quotient.mk (dynamicLeviIdeal k A c)) I) := hT.map_mk _ hCI
  have := hTC.isHopfIdeal
  have := hTC.isDomain
  obtain ⟨b', hb'⟩ := exists_leviBase (b := b) hredC hTC hc rfl hCI hc0
  let E := subquotCharEquiv (k := k) (dynamicLeviIdeal k A c) I hCI
  have hroot := mem_rootSet_levi_iff I hT c hc _ rfl hCI hTC.isTorus
  let a' : Fin r → rootSet _ hTC.isTorus := fun t => ⟨E.symm (a t.succ).1, (hroot _).2 (by
    rw [show subquotCharEquiv (k := k) (dynamicLeviIdeal k A c) I hCI (E.symm (a t.succ).1) = (a t.succ).1 from E.apply_symm_apply _]
    exact ⟨(a t.succ).2, hca t⟩)⟩
  have ha' : ∀ t, E (a' t).1 = (a t.succ).1 := fun t => E.apply_symm_apply _
  have hco : ∀ t x, (weylRootDatum _ hredC hTC).coroot (a' t).1 x = (weylRootDatum I hred hT).coroot (a t.succ).1 (E x) := fun t x => by
    rw [coroot_subquot (hred := hred) (hT := hT) hCI (a' t).2 x]; exact congrArg (fun y => (weylRootDatum I hred hT).coroot y (E x)) (ha' t)
  have hbC : IsChainA b' a' := by
    refine ⟨fun i => ?_, fun t t' => ?_⟩
    · rw [hb' i]
      constructor
      · rintro ⟨j, hj, hj0, hij⟩
        obtain ⟨t, rfl⟩ := (hb.mem_support j).1 hj
        have ht : t ≠ 0 := by
          rintro rfl
          exact (hcS ⟨a 0, hj⟩).2.1 hj0 rfl
        obtain ⟨t, rfl⟩ := Fin.exists_succ_eq.2 ht
        exact ⟨t, Subtype.ext (E.injective ((ha' t).trans hij.symm))⟩
      · rintro ⟨t, rfl⟩
        exact ⟨a t.succ, (hb.mem_support _).2 ⟨_, rfl⟩, hca t, ha' t⟩
    · rw [hco, ha', hb.pairing]
      simp [CartanMatrix.A, Fin.ext_iff]
  have hwt := wt_comp_subPt (C := dynamicLeviIdeal k A c) hCI σ
  have hσ' : IsNatural hredC hTC a' (σ.comp (subPt (dynamicLeviIdeal k A c))) (E.symm ∘ ε) (s ∘ Fin.succ) :=
    { rational := hσ.rational.comp_subPt
      inj := E.symm.injective.comp hσ.inj
      finrank_wt := fun j => by
        rw [hwt, show subquotCharEquiv (k := k) (dynamicLeviIdeal k A c) I hCI ((E.symm ∘ ε) j) = ε j from E.apply_symm_apply _]; exact hσ.finrank_wt j
      exists_eq := fun ν hν => by
        rw [hwt] at hν
        obtain ⟨j, hj⟩ := hσ.exists_eq _ hν
        exact ⟨j, E.injective ((E.apply_symm_apply _).trans hj)⟩
      inj_s := hσ.inj_s.comp (Fin.succ_injective _)
      sub_succ := fun t => by
        have := hσ.sub_succ t.succ
        change E.symm _ - E.symm _ = E.symm _
        rw [← this, map_sub]; rfl
      coroot := fun t j => by
        rw [hco, show E ((E.symm ∘ ε) j) = ε j from E.apply_symm_apply _, hσ.coroot]; rfl
      gram := by
        obtain ⟨D, y, hD, hdet⟩ := hσ.gram
        refine ⟨D, fun i => (y i).comp E.toAddMonoidHom, hD.trans (LinearEquiv.finrank_eq E.symm.toIntLinearEquiv), ?_⟩
        convert hdet using 6
        exact Finset.sum_congr rfl fun l _ => congrArg₂ _ (congrArg (y _) (E.apply_symm_apply _)) (congrArg (y _) (E.apply_symm_apply _)) }
  -- the difference of the weights
  obtain ⟨n, hn, hn'⟩ := hb.exists_sub_eq h.sub_mem hm hl hs
  have hn0 : n 0 = 0 := by
    have h1 := congrFun hn' 0
    rw [Pi.sub_apply, h0, sub_self, Finset.sum_apply, Fin.sum_univ_succ, Finset.sum_eq_zero fun t _ => ?_] at h1
    · simpa using h1.symm
    · simp [Fin.ext_iff]
  have hcm : cocharLatticeOf I c hc mu = cocharLatticeOf I c hc lam := by
    have h1 := congrArg (cocharLatticeOf I c hc) hn
    rw [map_sub, map_sum, Fin.sum_univ_succ, hn0, zero_smul, map_zero, zero_add, Finset.sum_eq_zero fun t _ => by rw [map_nsmul, hca, smul_zero]] at h1
    omega
  have hL := h.levi (hredC := hredC) (hTC := hTC) hc rfl hCI hc0 (b' := b') (fun i hi => by
    obtain ⟨j, hj, -, hij⟩ := (hb' i).1 hi
    rw [hij]; exact mem_posCone_of_simple hj) hcm
  have hcoord : ∀ {ν z}, IsRhoCoord hred hT a ν z → IsRhoCoord hredC hTC a' (E.symm ν) (Fin.tail z) := fun {ν z} hz => isRhoCoord_iff.2 fun t => by
    rw [hco, E.apply_symm_apply]; exact hz.sub_eq t.succ
  refine LinkA.mk hbC hσ' hL (hcoord hm) (hcoord hl) ?_
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := l), h0] at hs
  exact add_left_cancel hs

/-- **Linked weights in type `A` satisfy the axioms of `LinkageA`.** -/
theorem linkageA (p : ℕ) [Fact p.Prime] [CharP k p] (hp2 : p ≠ 2) : IntVector.LinkageA p (LinkA k) where
  anti_left h := by
    cases h with
    | zero => exact fun i => i.elim0
    | mk hb hσ h hm hl hs => exact hm.strictAnti hb h.dominant_left
  anti_right h := by
    cases h with
    | zero => exact fun i => i.elim0
    | mk hb hσ h hm hl hs => exact hl.strictAnti hb h.dominant_right
  sum_eq h := by
    cases h with
    | zero => simp
    | mk hb hσ h hm hl hs => exact hs
  first_le h := by
    cases h with
    | mk hb hσ h hm hl hs => exact (hb.first_last_le h.sub_mem hm hl hs).1
  le_last h := by
    cases h with
    | mk hb hσ h hm hl hs => exact (hb.first_last_le h.sub_mem hm hl hs).2
  casimir h := by
    cases h with
    | zero => simp
    | mk hb hσ h hm hl hs => exact hσ.dvd hb p hp2 h hm hl hs
  translate h := by
    cases h with
    | mk hb hσ h hm hl hs =>
      obtain ⟨i, hi⟩ := hσ.translate hb h
      refine ⟨i, LinkA.mk hb hσ hi ?_ ?_ ?_⟩
      · refine isRhoCoord_iff.2 fun t => ?_
        have h1 := hm.sub_eq t
        have h2 := hσ.isCoord 0 t
        rw [map_add, ← h2]; simp only [Pi.add_apply]; linarith
      · refine isRhoCoord_iff.2 fun t => ?_
        have h1 := hl.sub_eq t
        have h2 := hσ.isCoord i t
        rw [map_add, ← h2]; simp only [Pi.add_apply]; linarith
      · simp [Finset.sum_add_distrib, hs]
  tail h h0 := h.tail h0

/-! ### The natural module -/

section Core

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {b : (reductiveRootDatum I hred hT).Base} {r : ℕ} {a : Fin r → rootSet I hT.isTorus}

omit [IsAlgClosed k] in
/-- The Cartan matrix of type `A_r` is invertible modulo `p` if `p` does not divide `r + 1`. -/
theorem det_cartanMatrix_A_ne_zero (p : ℕ) [CharP k p] (hp : ¬ p ∣ r + 1) : (Matrix.of fun i j => ((CartanMatrix.A r i j : ℤ) : k)).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  -- extend `v` by zero
  let w : ℕ → k := fun n => if h : 1 ≤ n ∧ n ≤ r then v ⟨n - 1, by omega⟩ else 0
  have hw : ∀ i : Fin r, v i = w (i.val + 1) := fun i => by
    have : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ r := ⟨by omega, i.2⟩
    simp only [w, dite_eq_left this]; rfl
  have hrec : ∀ n, n < r → w (n + 2) = 2 * w (n + 1) - w n := fun n hn => by
    have h1 := congrFun hv ⟨n, hn⟩
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at h1
    have h2 : ∀ j : Fin r, (Matrix.of fun i j => ((CartanMatrix.A r i j : ℤ) : k)) ⟨n, hn⟩ j * v j =
        (if j.val = n then 2 * w (n + 1) else 0) - (if j.val = n + 1 then w (n + 2) else 0) - (if j.val + 1 = n then w n else 0) := fun j => by
      rw [hw j]
      simp only [CartanMatrix.A, Matrix.of_apply, Fin.ext_iff]
      by_cases h3 : j.val = n
      · subst h3; simp
      · by_cases h4 : j.val = n + 1
        · rw [h4, ite_eq_right (show ¬ n + 1 + 1 = n by omega)]; simp
        · by_cases h5 : j.val + 1 = n
          · subst h5; rw [ite_eq_right (show ¬ j.val = j.val + 1 + 1 by omega)]; simp
          · simp [h3, h4, h5, Ne.symm h3, Ne.symm h4]
    have h6 : ∀ (m : ℕ) (x : k), (m < r ∨ x = 0) → ∑ j : Fin r, (if j.val = m then x else 0) = x := fun m x hm => by
      by_cases h7 : m < r
      · rw [Finset.sum_eq_single ⟨m, h7⟩ (fun j _ hj => ite_eq_right fun h => hj (Fin.ext h)) (by simp)]; simp
      · rw [hm.resolve_left h7]; simp
    rw [Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_sub_distrib, Finset.sum_sub_distrib, h6 n _ (Or.inl hn), h6 (n + 1) _ (by
      by_cases h7 : n + 1 < r
      · exact Or.inl h7
      · exact Or.inr (by simp only [w]; exact dite_eq_right (by omega)))] at h1
    have h8 : ∑ j : Fin r, (if j.val + 1 = n then w n else 0) = w n := by
      rcases n with _ | n
      · simp [w]
      · simp only [Nat.add_right_cancel_iff]
        exact h6 n _ (Or.inl (by omega))
    rw [h8] at h1
    linear_combination -h1
  have hlin : ∀ n, n ≤ r → w n = n * w 1 ∧ w (n + 1) = (n + 1) * w 1 := fun n => by
    induction n with
    | zero => intro _; simp [w]
    | succ n ih =>
      intro hn
      obtain ⟨h1, h2⟩ := ih (by omega)
      refine ⟨by rw [h2]; push_cast; ring, ?_⟩
      rw [hrec n (by omega), h1, h2]; push_cast; ring
  have h1 : w (r + 1) = 0 := by simp only [w]; exact dite_eq_right (by omega)
  rw [(hlin r le_rfl).2] at h1
  have h2 : w 1 = 0 := (mul_eq_zero.1 h1).resolve_left fun h => hp ((CharP.cast_eq_zero_iff k p _).1 (by exact_mod_cast h))
  refine hv0 (funext fun i => ?_)
  rw [hw, (hlin i.val i.2.le).2, h2, mul_zero]; rfl

/-- **The natural module.** Let the root system have type `A_r`, let `T` have rank `r`, let `ω` be a weight with labels `1, 0, …, 0` and suppose that `p` does not
divide `r + 1`. Then the simple module of highest weight `ω` satisfies `IsNatural`. -/
theorem IsChainA.exists_isNatural (hb : IsChainA b a) (p : ℕ) [CharP k p] (hp : ¬ p ∣ r + 1) (hrk : Module.finrank ℤ (CharLattice k I) = r)
    {ω : CharLattice k I} (hω : ∀ t : Fin r, (weylRootDatum I hred hT).coroot (a t).1 ω = if t.val = 0 then 1 else 0) :
    ∃ (d : ℕ) (σ : Representation k (WithConv (A →ₐ[k] k)) (Fin d → k)) (ε : Fin (r + 1) → CharLattice k I), IsNatural hred hT a σ ε id := by
  classical
  have hωz : IsCoord (hred := hred) (hT := hT) a ω (Pi.single 0 1) := fun t => by
    rw [hω]; simp [Pi.single_apply, Fin.ext_iff]
  have hdom : Dominant b ω := fun i hi => by
    obtain ⟨t, rfl⟩ := (hb.mem_support i).1 hi
    rw [hω]; split_ifs <;> simp
  obtain ⟨d, σ, hσ, hs, hh⟩ := hasSimple_iff_dominant.2 hdom
  let ε : Fin (r + 1) → CharLattice k I := fun j => ω + chainE (Subtype.val ∘ a) j
  have hεz : ∀ j, IsCoord (hred := hred) (hT := hT) a (ε j) (Pi.single j 1) := fun j => by
    convert hωz.add (hb.isCoord_chainE j) using 1
    funext i; simp
  have hεs : ∀ t : Fin r, ε t.castSucc - ε t.succ = (a t).1 := fun t => by
    simp only [ε, chainE_succ, Function.comp_apply]; abel
  have hinj : Function.Injective ε := fun i j hij => by
    have h1 := (hεz i).unique (hij ▸ hεz j) (by simp)
    by_contra h
    have := congrFun h1 i
    simp [h] at this
  -- a simple reflection permutes the weights `ε j`
  have hrefl : ∀ (t : Fin r) j, ∃ i, (weylRootDatum I hred hT).s (a t).1 • ε j = ε i := fun t j => by
    rw [(weylRootDatum I hred hT).s_smul (a t).2, ← hεz j t]
    have h0 : t.castSucc ≠ t.succ := Fin.castSucc_lt_succ.ne
    by_cases h1 : j = t.castSucc
    · subst h1; exact ⟨t.succ, by rw [← hεs]; simp [h0]⟩
    · by_cases h2 : j = t.succ
      · subst h2; exact ⟨t.castSucc, by rw [← hεs]; simp [h0]⟩
      · exact ⟨j, by simp [Ne.symm h1, Ne.symm h2]⟩
  have hnext : ∀ t : Fin r, (weylRootDatum I hred hT).s (a t).1 • ε t.castSucc = ε t.succ := fun t => by
    have h0 : t.castSucc ≠ t.succ := Fin.castSucc_lt_succ.ne
    rw [(weylRootDatum I hred hT).s_smul (a t).2, ← hεz _ t, ← hεs]; simp [h0]
  have hdim : ∀ j, Module.finrank k (wt I σ (ε j)) = 1 := fun j => by
    induction j using Fin.induction with
    | zero =>
      obtain ⟨y, hy⟩ := exists_posOn b
      have h1 : ε 0 = ω := by simp [ε, chainE_zero]
      rw [h1]
      exact finrank_wt_eq_one_of_isTop hred hT hσ hs hy.isRegularCochar (hh.isTop hy)
    | succ j ih => rw [← hnext, finrank_wt_smul, ih]
  -- a dominant weight is `ω`
  have hmin : ∀ ν, wt I σ ν ≠ ⊥ → Dominant b ν → ν = ω := fun ν hν hd => by
    obtain ⟨n, hn⟩ := hb.exists_isCoord_posCone (hh.sub_mem ν hν)
    have h1 := hωz.sub (hb.isCoord_sum fun t => (n t : ℤ))
    simp only [natCast_zsmul] at h1
    rw [← hn, sub_sub_cancel] at h1
    have h2 := single_sub_zero_nonneg (n := fun t => (n t : ℤ)) fun t => Int.natCast_nonneg _
    have h3 := sum_single_sub fun t => (n t : ℤ)
    simp only [natCast_zsmul] at h2 h3
    set q := ∑ t, n t • (Pi.single t.castSucc 1 - Pi.single t.succ 1 : Fin (r + 1) → ℤ) with hq
    have h4 := h1.antitone hb hd
    have h5 : ∀ i, 0 ≤ (Pi.single 0 1 - q : Fin (r + 1) → ℤ) i := fun i => by
      refine le_trans ?_ (h4 (Fin.le_last i))
      have : (0 : ℤ) ≤ (Pi.single 0 1 : Fin (r + 1) → ℤ) (Fin.last r) := by rw [Pi.single_apply]; split_ifs <;> simp
      simp only [Pi.sub_apply]; omega
    have h6 : ∑ i, (Pi.single 0 1 - q : Fin (r + 1) → ℤ) i = 1 := by simp [Finset.sum_sub_distrib, h3]
    have h7 : (Pi.single 0 1 - q : Fin (r + 1) → ℤ) 0 = 1 := by
      have h8 : (Pi.single 0 1 - q : Fin (r + 1) → ℤ) 0 ≤ 1 := by simp only [Pi.sub_apply, Pi.single_eq_same]; omega
      by_contra h9
      have h10 : (Pi.single 0 1 - q : Fin (r + 1) → ℤ) 0 = 0 := by have := h5 0; omega
      have h11 : ∑ i, (Pi.single 0 1 - q : Fin (r + 1) → ℤ) i ≤ 0 := Finset.sum_nonpos fun i _ => h10 ▸ h4 (Fin.zero_le i)
      omega
    have h8 : q = 0 := by
      rw [Fin.sum_univ_succ, h7] at h6
      have h9 : ∑ i : Fin r, (Pi.single 0 1 - q : Fin (r + 1) → ℤ) i.succ = 0 := by omega
      rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => h5 _] at h9
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Pi.sub_apply, Pi.single_eq_same] at h7; simp only [Pi.zero_apply]; omega
      · have := h9 i (Finset.mem_univ _)
        simpa using this
    have h9 : Dominant b (ν - ω) := fun i hi => by
      obtain ⟨t, rfl⟩ := (hb.mem_support i).1 hi
      rw [h8, sub_zero] at h1
      rw [map_sub, ← h1 t, ← hωz t, sub_self]
    exact sub_eq_zero.1 (h9.eq_zero (by rw [neg_sub]; exact hh.sub_mem ν hν))
  have hall : ∀ ν, wt I σ ν ≠ ⊥ → ∃ j, ε j = ν := by
    by_contra! h
    obtain ⟨ν₀, h1, h2⟩ := h
    obtain ⟨y, hy⟩ := exists_posOn b
    have hfin : {μ | wt I σ μ ≠ ⊥ ∧ ∀ j, ε j ≠ μ}.Finite := (finite_weights hT σ).subset fun μ h => h.1
    obtain ⟨ν, ⟨h3, h4⟩, h5⟩ := hfin.exists_maximalFor y _ ⟨ν₀, h1, h2⟩
    have h6 : ¬ Dominant b ν := fun hd => h4 0 (by rw [hmin ν h3 hd]; simp [ε, chainE_zero])
    simp only [Dominant, not_forall, not_le] at h6
    obtain ⟨i, hi, hlt⟩ := h6
    obtain ⟨t, rfl⟩ := (hb.mem_support i).1 hi
    have h7 : y ν < y ((weylRootDatum I hred hT).s (a t).1 • ν) := by
      rw [(weylRootDatum I hred hT).s_smul (a t).2, map_sub, map_zsmul, smul_eq_mul]
      nlinarith [hy _ hi]
    have h8 : ∃ j, ε j = (weylRootDatum I hred hT).s (a t).1 • ν := by
      by_contra! h8
      exact absurd (h5 ⟨wt_smul_ne_bot _ h3, h8⟩ h7.le) (not_le.2 h7)
    obtain ⟨j, hj⟩ := h8
    obtain ⟨i, hi⟩ := hrefl t j
    refine h4 i ?_
    rw [← hi, hj, ← (weylRootDatum I hred hT).s_inv_smul (a t).2, inv_smul_smul]
  refine ⟨d, σ, ε, hσ, hinj, hdim, hall, Function.injective_id, hεs, fun t j => ?_, r, fun t => (weylRootDatum I hred hT).coroot (a t).1, hrk.symm, ?_⟩
  · rw [← hεz j t]; simp [Pi.single_apply, eq_comm]
  · convert det_cartanMatrix_A_ne_zero (k := k) (r := r) p hp using 5 with i j
    rw [← hb.pairing, ← hεs j, map_sub, ← hεz _ i, ← hεz _ i]
    have h1 : ∀ l, (weylRootDatum I hred hT).coroot (a j).1 (ε l) = (if l = j.castSucc then 1 else 0) - (if l = j.succ then 1 else 0) := fun l => by
      rw [← hεz l j]; simp [Pi.single_apply, eq_comm]
    have h2 : ∀ l, (weylRootDatum I hred hT).coroot (a i).1 (ε l) * (weylRootDatum I hred hT).coroot (a j).1 (ε l) =
        (if l = j.castSucc then (weylRootDatum I hred hT).coroot (a i).1 (ε l) else 0) -
          (if l = j.succ then (weylRootDatum I hred hT).coroot (a i).1 (ε l) else 0) := fun l => by
      rw [h1]; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun l _ => h2 l, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← hεz _ i, ← hεz _ i]

/-! ### Linked weights and dimensions -/

/-- Decreasing vectors with the same sum agree if the first one takes at most two consecutive values and the second one lies between them. -/
theorem _root_.IntVector.eq_of_antitone {r : ℕ} {z w : Fin (r + 1) → ℤ} (hz : Antitone z) (hw : Antitone w) (h0 : w 0 ≤ z 0) (h1 : z (Fin.last r) ≤ w (Fin.last r))
    (h : z 0 - z (Fin.last r) ≤ 1) (hs : ∑ i, z i = ∑ i, w i) : z = w := by
  have hz' : ∀ i, z i ≤ z 0 ∧ z (Fin.last r) ≤ z i := fun i => ⟨hz (Fin.zero_le i), hz (Fin.le_last i)⟩
  have hw' : ∀ i, w i ≤ w 0 ∧ w (Fin.last r) ≤ w i := fun i => ⟨hw (Fin.zero_le i), hw (Fin.le_last i)⟩
  funext i
  rcases lt_trichotomy (z i) (w i) with h2 | h2 | h2
  · refine absurd hs (Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, h2⟩).ne
    have := hz' i; have := hz' j; have := hw' i; have := hw' j
    rcases le_total i j with h3 | h3
    · have := hz h3; omega
    · have := hw h3; omega
  · exact h2
  · refine absurd hs (Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, h2⟩).ne'
    have := hz' i; have := hz' j; have := hw' i; have := hw' j
    rcases le_total i j with h3 | h3
    · have := hw h3; omega
    · have := hz h3; omega

/-- Coordinates with equal sums. -/
theorem IsChainA.exists_coords (hb : IsChainA b a) {mu lam : CharLattice k I} (h : lam - mu ∈ posCone b) (hne : mu ≠ lam) :
    ∃ m l, IsCoord (hred := hred) (hT := hT) a mu m ∧ IsCoord (hred := hred) (hT := hT) a lam l ∧ ∑ i, m i = ∑ i, l i ∧ m ≠ l := by
  obtain ⟨l, hl⟩ := exists_isCoord hred a lam
  obtain ⟨n, hn⟩ := hb.exists_isCoord_posCone h
  have h1 := hb.isCoord_sum fun t => (n t : ℤ)
  have h2 := sum_single_sub fun t => (n t : ℤ)
  simp only [natCast_zsmul] at h1 h2
  rw [← hn] at h1
  have h3 := hl.sub h1
  rw [sub_sub_cancel] at h3
  refine ⟨_, l, h3, hl, by simp only [Pi.sub_apply, Finset.sum_sub_distrib]; rw [h2, sub_zero], fun h4 => hne ?_⟩
  have h5 : Dominant b (mu - lam) := fun i hi => by
    obtain ⟨t, rfl⟩ := (hb.mem_support i).1 hi
    rw [map_sub, ← h3 t, ← hl t, h4, sub_self]
  exact sub_eq_zero.1 (h5.eq_zero (by rwa [neg_sub]))

/-- If `mu < lam` are dominant then `⟨lam, θ^∨⟩ ≥ 2` for the highest root `θ`. -/
theorem IsChainA.two_le (hb : IsChainA b a) {mu lam : CharLattice k I} (h : lam - mu ∈ posCone b) (hne : mu ≠ lam) (hmu : Dominant b mu) (hlam : Dominant b lam) :
    2 ≤ ∑ t, (weylRootDatum I hred hT).coroot (a t).1 lam := by
  obtain ⟨m, l, hm, hl, hs, h1⟩ := hb.exists_coords h hne
  obtain ⟨h2, h3⟩ := hb.of_mem_posCone h hl hm hs
  rw [hl.sum_coroot]
  by_contra! h4
  exact h1 (IntVector.eq_of_antitone (hl.antitone hb hlam) (hm.antitone hb hmu) h2 h3 (by omega) hs.symm).symm

/-- **Linked weights in type `A_r`.** Let the root system have type `A_r`, let `T` have rank `r`, let the fundamental weights exist in `X(T)` and suppose that `p ≠ 2`
does not divide `r + 1`. If `mu ≠ lam` is linked to `lam` then `⟨lam + ρ, θ^∨⟩ > p` for the highest root `θ`. -/
theorem Linked.lt_of_typeA (hb : IsChainA b a) (p : ℕ) [Fact p.Prime] [CharP k p] (hp2 : p ≠ 2) (hp : ¬ p ∣ r + 1)
    (hrk : Module.finrank ℤ (CharLattice k I) = r) (hf : HasFundamental b) {mu lam : CharLattice k I} (h : Linked b mu lam) (hne : mu ≠ lam) :
    (p : ℤ) < ∑ t, (weylRootDatum I hred hT).coroot (a t).1 lam + r := by
  classical
  obtain ⟨ω, hω⟩ := hf fun i => if ∃ t : Fin r, a t = i.1 ∧ t.val = 0 then 1 else 0
  obtain ⟨d, σ, ε, hσ⟩ := hb.exists_isNatural p hp hrk (ω := ω) fun t => by
    rw [hω ⟨a t, (hb.mem_support _).2 ⟨t, rfl⟩⟩]
    refine if_congr ⟨?_, fun h => ⟨t, rfl, h⟩⟩ rfl rfl
    rintro ⟨t', h1, h2⟩
    rwa [← hb.injective h1]
  obtain ⟨m, l, hm, hl, hs, h1⟩ := hb.exists_coords h.sub_mem hne
  have hrho : ∀ {ν z}, IsCoord (hred := hred) (hT := hT) a ν z → IsRhoCoord hred hT a ν fun j => z j - j.val := fun {ν z} hz => by
    simpa [IsRhoCoord] using hz
  have h2 := (linkageA (k := k) p hp2).lt_of_ne (by exact_mod_cast (Fact.out : p.Prime).odd_of_ne_two hp2)
    (LinkA.mk hb hσ h (hrho hm) (hrho hl) (by rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hs]))
    (fun h3 => h1 (funext fun i => by have := congrFun h3 i; simpa using this))
  rw [hl.sum_coroot]
  simp only [Fin.val_zero, Fin.val_last] at h2
  push_cast at h2
  linarith

/-- The bound for binomial coefficients in type `A_r`. -/
theorem two_mul_le_choose {x r : ℕ} (hx : 2 ≤ x) (hr : 2 ≤ r) : 2 * (x + r - 1) ≤ (x + r).choose r := by
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hx
  induction r, hr using Nat.le_induction with
  | base =>
    rw [Nat.choose_two_right, Nat.le_div_iff_mul_le two_pos, show 2 + y + 2 - 1 = y + 3 by omega]
    nlinarith
  | succ r hr ih =>
    have h1 : (r + 1 + 1).choose (r + 1) ≤ (2 + y + r).choose (r + 1) := Nat.choose_le_choose _ (by omega)
    rw [Nat.choose_succ_self_right] at h1
    rw [show 2 + y + (r + 1) = 2 + y + r + 1 by ring, Nat.choose_succ_succ']
    omega

/-- The rank of the maximal torus of a simply connected group with a base of type `A_r` is `r`. -/
theorem IsChainA.finrank_charLattice (hb : IsChainA b a) (hsc : IsSimplyConnected I hred hT) : Module.finrank ℤ (CharLattice k I) = r := by
  classical
  have := free_charLattice I hT.isTorus
  have := moduleFinite_charLattice I hT.isTorus
  have := finite_rootSet_subtype I hT
  let v : b.support → CocharLattice k I := fun i => (reductiveRootDatum I hred hT).coroot i.1
  have hv : LinearIndependent ℤ v := b.linearIndepOn_coroot
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    rw [← hsc, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have h2 : AddSubmonoid.closure ((reductiveRootDatum I hred hT).coroot '' (b.support : Set (rootSet I hT.isTorus))) ≤
        (Submodule.span ℤ (Set.range v)).toAddSubmonoid := (AddSubmonoid.closure_le).2 (by
      rintro _ ⟨j, hj, rfl⟩
      exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
    rcases b.coroot_mem_or_neg_mem i with h | h
    · exact h2 h
    · exact (Submodule.neg_mem_iff _).1 (h2 h)
  rw [Module.finrank_of_isPerfPair (reductiveRootDatum I hred hT).toLinearMap, Module.finrank_eq_card_basis (Module.Basis.mk hv hsp), Fintype.card_coe,
    Finset.card_eq_sum_ones, hb.sum_support]
  simp

section Modules

variable {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V}

/-- **Linked restricted weights in type `A_r`, `r ≥ 2`.** Let `lam` be restricted and let `mu ≠ lam` be linked to `lam`. Then the simple module of highest weight
`lam` has dimension at least `2 p`. Here `p ≠ 2`, the torus has rank `r` and the fundamental weights exist in `X(T)`; for instance `G` is simply connected.
There is no condition on `r` modulo `p`. -/
theorem Linked.two_mul_le_finrank_of_typeA (hb : IsChainA b a) (hr2 : 2 ≤ r) (p : ℕ) [Fact p.Prime] [CharP k p] (hp2 : p ≠ 2)
    (hrk : Module.finrank ℤ (CharLattice k I) = r) (hf : HasFundamental b) {mu lam : CharLattice k I} (h : Linked b mu lam) (hne : mu ≠ lam)
    (hr : Restricted b p lam) (hρ : IsRational ρ) (hs : NoSub ρ) (hlam : IsHighest b ρ lam) : 2 * p ≤ Module.finrank k V := by
  have h2 := hb.two_le h.sub_mem hne h.dominant_left h.dominant_right
  obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ ∑ t, (weylRootDatum I hred hT).coroot (a t).1 lam by omega)
  have hx2 : 2 ≤ x := by rw [hx] at h2; exact_mod_cast h2
  have h3 : (x + r).choose r ≤ Module.finrank k V := by
    obtain ⟨z, hz⟩ := exists_isCoord hred a lam
    obtain ⟨T, h1, h4, h5⟩ := hb.exists_stringClosed p hρ hs hlam hr hz
    rw [hz.sum_coroot] at hx
    exact (IntVector.choose_le_card_of_stringClosed (by simp) h1 h4 0 (Fin.last r) hx).trans h5
  have h5 : p + 1 ≤ x + r := by
    by_cases hp : p ∣ r + 1
    · have := Nat.le_of_dvd (by omega) hp; omega
    · have := h.lt_of_typeA hb p hp2 hp hrk hf hne
      rw [hx] at this; omega
  have h6 := two_mul_le_choose hx2 hr2
  omega

end Modules
/-- **Type `A_r`, `r ≥ 2`.** The bound `2 p` for highest weight modules with two restricted composition factors. -/
theorem hwTwoMul_A {r : ℕ} {a : Fin r → rootSet I hT.isTorus} (hb : IsChainA b a) (hr2 : 2 ≤ r) (hsc : IsSimplyConnected I hred hT) (p : ℕ) [Fact p.Prime]
    [CharP k p] (hp2 : p ≠ 2) : HwTwoMul b p := by
  intro n ε S lam mu v hε hv hN hQ hm hl hr hr' hne hL
  have h1 := hL.two_mul_le_finrank_of_typeA hb hr2 p hp2 (hb.finrank_charLattice hsc) (.of_isSimplyConnected hsc) hne hr (hε.quot _ _) hQ hl
  have h2 := S.toSubmodule.finrank_quotient_add_finrank
  rw [Module.finrank_fin_fun] at h2
  omega

/-- For a simply connected group of type `A_r`, `r ≥ 2`, there is a base with `HwTwoMul b p`. -/
theorem exists_hwTwoMul_A (p : ℕ) [Fact p.Prime] [CharP k p] (hp2 : p ≠ 2) {r : ℕ} (hr : 2 ≤ r) (hsc : IsSimplyConnected I hred hT)
    (ht : IsOfDynkinType I hred hT (.A r)) : ∃ b : (reductiveRootDatum I hred hT).Base, HwTwoMul b p := by
  obtain ⟨b, a, hb⟩ := exists_isChainA ht
  exact ⟨b, hwTwoMul_A hb hr hsc p hp2⟩

end Core
end GroupScheme
end AlgebraicGeometry
