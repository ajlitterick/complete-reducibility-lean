/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Classical.SymplecticRoots

/-!
# Block subsystem subgroups of `Sp_{2(a+b)}`: `H = (Sp_{2a} × Sp_{2b})° ⊆ G = Sp_{2(a+b)}°`

Coordinates: `V = k^{N ⊕ N}` with `N = Fin (a+b)`, the basis vector `e_c` has index
`spIdx c ∈ N`; the first block `V_1` is spanned by the `e_c` with `spIdx c < a`, the second block
`V_2` by the rest. Both are non-degenerate for `ω_std`, and `V = V_1 ⊥ V_2`.

* `blockSp a b`: the points of `Sp` preserving both blocks (block-diagonal symplectic matrices),
  defined as `Sp ⊓ ⨅ s, centralizer (diag(s on V_1, 1 on V_2))`; `mem_blockSp_iff`.
* `blockIdeal a b k`: the Hopf ideal of `H = (blockSp)°`; `spConnIdeal ≤ blockIdeal ≤ spTorusIdeal`
  (`H ⊆ G`, `T ⊆ H`).
* `mem_blockRootSet_iff`: for the maximal torus `T` of `G` and `I_H = blockIdeal.map mk`,
  `α ≠ 0 ∧ pdWeightSpace α ⊓ pointDerivationKill I_H ≠ ⊥` (the body of `subgroupRootSet`) iff
  `spPsi α ∈ Φ_C(a+b)` has support inside one block, i.e. is a root of `Φ(V_1)` or of `Φ(V_2)`.
* `blockRootSet_closed`: this set is closed under addition inside `Φ_C(a+b)`.
-/

open Polynomial
open scoped Matrix

universe u

namespace AlgebraicGeometry
namespace GroupScheme

open ClassicalForms ClassicalRoots

section Defs

variable (a b : ℕ)

/-- The coordinate index of a basis vector of `k^{N ⊕ N}`. -/
def spIdx : Fin (a + b) ⊕ Fin (a + b) → Fin (a + b) := Sum.elim id id

/-- Membership of a basis vector in the first block `V_1`. -/
def InFirstBlock (c : Fin (a + b) ⊕ Fin (a + b)) : Prop := (spIdx a b c).val < a

instance (c : Fin (a + b) ⊕ Fin (a + b)) : Decidable (InFirstBlock a b c) := by
  unfold InFirstBlock; infer_instance

/-- Two basis vectors lie in the same block. -/
def SameBlk (c d : Fin (a + b) ⊕ Fin (a + b)) : Prop := InFirstBlock a b c ↔ InFirstBlock a b d

variable (k : Type u) [Field k]

/-- The diagonal entries of `blkScalar s`: `s` on the first block, `1` on the second. -/
def blkD (s : k) (c : Fin (a + b) ⊕ Fin (a + b)) : k := if InFirstBlock a b c then s else 1

/-- The element acting by `s` on `V_1` and by `1` on `V_2`. -/
def blkScalar (s : kˣ) : Matrix.GeneralLinearGroup (Fin (a + b) ⊕ Fin (a + b)) k :=
  ⟨Matrix.diagonal (blkD a b k s), Matrix.diagonal (blkD a b k ((s⁻¹ : kˣ) : k)), by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext c; unfold blkD; split_ifs <;> simp, by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext c; unfold blkD; split_ifs <;> simp⟩

/-- The block-diagonal symplectic group `Sp(V_1) × Sp(V_2) ⊆ Sp(V)` at the level of points. -/
def blockSp : Subgroup (Matrix.GeneralLinearGroup (Fin (a + b) ⊕ Fin (a + b)) k) :=
  spGroup k (Fin (a + b) ⊕ Fin (a + b)) (ωStd (Fin (a + b)) k) ⊓
    ⨅ s : kˣ, Subgroup.centralizer {blkScalar a b k s}

variable {k}

lemma blkD_eq_of_same {c d : Fin (a + b) ⊕ Fin (a + b)} (h : SameBlk a b c d) (s : k) :
    blkD a b k s c = blkD a b k s d := by
  by_cases hc : InFirstBlock a b c
  · simp [blkD, hc, h.1 hc]
  · have hd : ¬ InFirstBlock a b d := fun hd => hc (h.2 hd)
    simp [blkD, hc, hd]

/-- An element centralises all `blkScalar a b k s` if and only if its entries off the two blocks vanish. -/
lemma mem_inf_centralizer_blkScalar_iff [IsAlgClosed k] (K : Subgroup (Matrix.GeneralLinearGroup (Fin (a + b) ⊕ Fin (a + b)) k))
    (g : Matrix.GeneralLinearGroup (Fin (a + b) ⊕ Fin (a + b)) k) :
    g ∈ K ⊓ ⨅ s : kˣ, Subgroup.centralizer {blkScalar a b k s} ↔ g ∈ K ∧ ∀ c d, ¬ SameBlk a b c d → (g : Matrix _ _ k) c d = 0 := by
  classical
  have key : ∀ s : kˣ, g ∈ Subgroup.centralizer {blkScalar a b k s} ↔
      ∀ c d, (g : Matrix _ _ k) c d * blkD a b k s d = blkD a b k s c * (g : Matrix _ _ k) c d := by
    intro s
    rw [Subgroup.mem_centralizer_iff]
    simp only [Set.mem_singleton_iff, forall_eq]
    constructor
    · intro h c d
      have := congrArg (fun m : Matrix.GeneralLinearGroup _ k =>
        (m : Matrix (Fin (a + b) ⊕ Fin (a + b)) (Fin (a + b) ⊕ Fin (a + b)) k) c d) h
      simpa [blkScalar, Matrix.diagonal_mul, Matrix.mul_diagonal] using this.symm
    · intro h
      apply Units.ext
      ext c d
      have := h c d
      simpa [blkScalar, Matrix.diagonal_mul, Matrix.mul_diagonal] using this.symm
  rw [Subgroup.mem_inf, Subgroup.mem_iInf]
  simp only [key]
  refine and_congr_right fun _ => ⟨fun h c d hcd => ?_, fun h s c d => ?_⟩
  · obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset k)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    have h1 := h (Units.mk0 s hs.1) c d
    have e : ∀ x : Fin (a + b) ⊕ Fin (a + b), blkD a b k ((Units.mk0 s hs.1 : kˣ) : k) x =
        if InFirstBlock a b x then s else 1 := fun x => rfl
    rw [e, e] at h1
    by_cases hc : InFirstBlock a b c
    · have hd : ¬ InFirstBlock a b d := fun hd => hcd ⟨fun _ => hd, fun _ => hc⟩
      simp only [hd, hc, ite_false, ite_true] at h1
      have : (g : Matrix _ _ k) c d * (1 - s) = 0 := by linear_combination h1
      rcases mul_eq_zero.1 this with h2 | h2
      · exact h2
      · exact absurd (sub_eq_zero.1 h2).symm hs.2
    · have hd : InFirstBlock a b d := by
        by_contra hd; exact hcd ⟨fun h => absurd h hc, fun h => absurd h hd⟩
      simp only [hd, hc, ite_false, ite_true] at h1
      have : (g : Matrix _ _ k) c d * (s - 1) = 0 := by linear_combination h1
      rcases mul_eq_zero.1 this with h2 | h2
      · exact h2
      · exact absurd (sub_eq_zero.1 h2) hs.2
  · by_cases hcd : SameBlk a b c d
    · rw [blkD_eq_of_same a b hcd (s : k)]; ring
    · rw [h c d hcd]; simp

lemma mem_blockSp_iff [IsAlgClosed k]
    (g : Matrix.GeneralLinearGroup (Fin (a + b) ⊕ Fin (a + b)) k) :
    g ∈ blockSp a b k ↔ g ∈ spGroup k (Fin (a + b) ⊕ Fin (a + b)) (ωStd (Fin (a + b)) k) ∧
      ∀ c d, ¬ SameBlk a b c d → (g : Matrix _ _ k) c d = 0 :=
  mem_inf_centralizer_blkScalar_iff a b _ g

end Defs

section Ideals

variable (a b : ℕ) (k : Type u) [Field k] [IsAlgClosed k]

/-- The Hopf ideal of `H = (Sp(V_1) × Sp(V_2))°`, the identity component of the block-diagonal
points, as an ideal of `GLHopf k (N ⊕ N)`. -/
noncomputable def blockIdeal : Ideal (GLHopf k (Fin (a + b) ⊕ Fin (a + b))) :=
  matrixIdentityIdeal k (Fin (a + b) ⊕ Fin (a + b)) (blockSp a b k)

instance isHopfIdeal_blockIdeal : (blockIdeal a b k).IsHopfIdeal k :=
  isHopfIdeal_matrixIdentityIdeal k _ _

instance isPrime_blockIdeal : (blockIdeal a b k).IsPrime := by
  unfold blockIdeal matrixIdentityIdeal
  exact RingHom.ker_isPrime _

instance isDomain_quotient_blockIdeal :
    IsDomain (GLHopf k (Fin (a + b) ⊕ Fin (a + b)) ⧸ blockIdeal a b k) :=
  Ideal.Quotient.isDomain _

variable {k}

/-- Off-block matrix entries vanish on `H`. -/
lemma glX_mem_matrixGroupIdeal_blockSp {c d : Fin (a + b) ⊕ Fin (a + b)} (h : ¬ SameBlk a b c d) :
    glX k (Fin (a + b) ⊕ Fin (a + b)) c d ∈
      matrixGroupIdeal k (Fin (a + b) ⊕ Fin (a + b)) (blockSp a b k) := by
  rw [matrixGroupIdeal, mem_vanishingIdeal_iff]
  intro p hp
  obtain ⟨g, hg, hp⟩ := hp
  subst hp
  have h1 : ((GLHopf.pointsEquiv k k _ ((GLHopf.pointsEquiv k k (Fin (a + b) ⊕ Fin (a + b))).symm g) :
      Matrix.GeneralLinearGroup _ k) : Matrix _ _ k) c d =
      ((GLHopf.pointsEquiv k k (Fin (a + b) ⊕ Fin (a + b))).symm g).ofConv (glX k _ c d) := rfl
  rw [MulEquiv.apply_symm_apply] at h1
  exact h1.symm.trans (((mem_blockSp_iff a b g).1 hg).2 c d h)

lemma matrixGroupIdeal_sp_le_blockSp :
    matrixGroupIdeal k (Fin (a + b) ⊕ Fin (a + b))
        (spGroup k (Fin (a + b) ⊕ Fin (a + b)) (ωStd (Fin (a + b)) k)) ≤
      matrixGroupIdeal k (Fin (a + b) ⊕ Fin (a + b)) (blockSp a b k) := by
  intro f hf
  rw [matrixGroupIdeal, mem_vanishingIdeal_iff]
  intro p hp
  obtain ⟨g, hg, hp⟩ := hp
  subst hp
  exact (mem_vanishingIdeal_iff k _ _ f).1 hf _ ⟨g, ((mem_blockSp_iff a b g).1 hg).1, rfl⟩

/-- `T ⊆ H`, vanishing-ideal form: `I(block-diagonal points) ≤ I(T)`. -/
theorem matrixGroupIdeal_blockSp_le_spTorusIdeal :
    matrixGroupIdeal k (Fin (a + b) ⊕ Fin (a + b)) (blockSp a b k) ≤
      spTorusIdeal.{u} k (a + b) := by
  intro f hf
  by_contra hne
  have hne' : wtBialgHom.{u} k (spWeights (a + b)) f ≠ 0 := fun h =>
    hne ((mem_wtTorusIdeal k (spWeights (a + b)) f).2 h)
  obtain ⟨φ, hφ⟩ := exists_algHom_ne_zero_of_isReduced (k := k) hne'
  let ψ : GLHopf k (Fin (a + b) ⊕ Fin (a + b)) →ₐ[k] k :=
    φ.comp (wtBialgHom.{u} k (spWeights (a + b))).toAlgHom
  let g := GLHopf.pointsEquiv k k (Fin (a + b) ⊕ Fin (a + b)) (WithConv.toConv ψ)
  have hent : ∀ c d, ((g : Matrix.GeneralLinearGroup _ k) : Matrix _ _ k) c d =
      φ (if c = d then AddMonoidAlgebra.single (wtVec.{u} (spWeights (a + b)) c) (1 : k) else 0) :=
    fun c d => by
      rw [pointsEquiv_apply_entry]
      change φ (wtBialgHom.{u} k (spWeights (a + b)) (glX k _ c d)) = _
      rw [wtBialgHom_glX']
  have hoff : ∀ c d : Fin (a + b) ⊕ Fin (a + b), c ≠ d → ((g : Matrix.GeneralLinearGroup _ k) : Matrix _ _ k) c d = 0 :=
    fun c d hcd => by rw [hent, ite_eq_right hcd, map_zero]
  have hsp : g ∈ spGroup k (Fin (a + b) ⊕ Fin (a + b)) (ωStd (Fin (a + b)) k) := by
    refine mem_spGroup_of_diagonal g hoff (fun i => ?_)
    rw [hent, hent, ite_eq_left rfl, ite_eq_left rfl, ← map_mul, AddMonoidAlgebra.single_mul_single]
    have h0 : wtVec.{u} (spWeights (a + b)) (Sum.inl i) +
        wtVec.{u} (spWeights (a + b)) (Sum.inr i) = 0 := by
      apply ULift.ext
      simp [wtVec, spWeights]
    rw [h0, mul_one, ← AddMonoidAlgebra.one_def, map_one]
  have hg : g ∈ blockSp a b k := by
    rw [mem_blockSp_iff]
    refine ⟨hsp, fun c d hcd => ?_⟩
    exact hoff c d (fun h => hcd (by subst h; exact Iff.rfl))
  have hmem : WithConv.toConv ψ ∈ matrixPoints k (Fin (a + b) ⊕ Fin (a + b)) (blockSp a b k) :=
    ⟨g, hg, by simp [g]⟩
  have h1 := (mem_vanishingIdeal_iff k _ _ f).1 hf _ hmem
  exact hφ h1

/-- `T ⊆ H`: the diagonal torus lies in `H`. -/
theorem blockIdeal_le_spTorusIdeal :
    blockIdeal a b k ≤ spTorusIdeal.{u} k (a + b) :=
  matrixIdentityIdeal_le_ker_of_bialgHom (blockSp a b k) (wtBialgHom.{u} k (spWeights (a + b)))
    (matrixGroupIdeal_blockSp_le_spTorusIdeal a b)

/-- `H ⊆ G`: `I(Sp°) ≤ I(H)`. -/
theorem spConnIdeal_le_blockIdeal : spConnIdeal (Fin (a + b)) k ≤ blockIdeal a b k := by
  have h := matrixIdentityIdeal_le_ker_of_bialgHom
    (spGroup k (Fin (a + b) ⊕ Fin (a + b)) (ωStd (Fin (a + b)) k))
    (Bialgebra.Quotient.mkBialgHom (R := k) (blockIdeal a b k)) (fun f hf => by
      have h1 := matrixGroupIdeal_sp_le_blockSp a b (k := k) hf
      have h2 := matrixGroupIdeal_le_matrixIdentityIdeal k _ _ h1
      exact Ideal.Quotient.eq_zero_iff_mem.2 h2)
  intro x hx
  exact Ideal.Quotient.eq_zero_iff_mem.1 (h hx)

end Ideals

section Combinatorics

variable (a b : ℕ)

/-- `v ∈ ℤ^{a+b}` is supported in the first `a` coordinates (the block `V_1`). -/
def BlkSupp1 (v : Fin (a + b) → ℤ) : Prop := ∀ i : Fin (a + b), a ≤ i.val → v i = 0

/-- `v ∈ ℤ^{a+b}` is supported in the last `b` coordinates (the block `V_2`). -/
def BlkSupp2 (v : Fin (a + b) → ℤ) : Prop := ∀ i : Fin (a + b), i.val < a → v i = 0

/-- Every root of `C_n` has `ℓ¹`-norm `2`. -/
lemma sum_abs_of_mem_PhiC {n : ℕ} {v : Fin n → ℤ} (hv : v ∈ PhiC n) : ∑ i, |v i| = 2 := by
  classical
  rw [mem_PhiC] at hv
  rcases hv with ⟨i, j, hij, s, t, hs, ht, rfl⟩ | ⟨i, s, hs, rfl⟩
  · have : ∀ m, |(s • eps i + t • eps j) m| =
        (if m = i then 1 else 0) + (if m = j then 1 else 0) := by
      intro m
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
        by_cases hmi : m = i <;> by_cases hmj : m = j <;>
        first
          | (exfalso; exact hij (hmi.symm.trans hmj))
          | simp [eps, hmi, hmj, hij, hij.symm]
    simp only [this]
    rw [Finset.sum_add_distrib]
    simp
  · have : ∀ m, |((2 * s) • eps i) m| = if m = i then 2 else 0 := by
      intro m
      rcases hs with rfl | rfl <;> by_cases hmi : m = i <;> simp [eps, hmi]
    simp only [this]
    simp

/-- The sum of a root supported in `V_1` and a root supported in `V_2` is not a root. -/
lemma add_not_mem_PhiC_of_blocks {u v : Fin (a + b) → ℤ} (hu : u ∈ PhiC (a + b))
    (hv : v ∈ PhiC (a + b)) (h1 : BlkSupp1 a b u) (h2 : BlkSupp2 a b v) :
    u + v ∉ PhiC (a + b) := by
  intro h
  have e : ∀ m, |(u + v) m| = |u m| + |v m| := by
    intro m
    by_cases hm : m.val < a
    · simp [h2 m hm]
    · simp [h1 m (not_lt.1 hm)]
  have := sum_abs_of_mem_PhiC h
  simp only [e, Finset.sum_add_distrib, sum_abs_of_mem_PhiC hu, sum_abs_of_mem_PhiC hv] at this
  omega

lemma spWeights_ne_zero_iff (c : Fin (a + b) ⊕ Fin (a + b)) (m : Fin (a + b)) :
    spWeights (a + b) c m ≠ 0 ↔ m = spIdx a b c := by
  rcases c with i | i <;> simp [spWeights, eps, Pi.single_apply, spIdx, eq_comm]

lemma spWeights_eq_zero_of_ne (c : Fin (a + b) ⊕ Fin (a + b)) (m : Fin (a + b))
    (h : m ≠ spIdx a b c) : spWeights (a + b) c m = 0 := by
  by_contra h0
  exact h ((spWeights_ne_zero_iff a b c m).1 h0)

lemma blkSupp_of_same {c d : Fin (a + b) ⊕ Fin (a + b)} (h : SameBlk a b c d) :
    (InFirstBlock a b c → BlkSupp1 a b (spWeights (a + b) c - spWeights (a + b) d)) ∧
    (¬ InFirstBlock a b c → BlkSupp2 a b (spWeights (a + b) c - spWeights (a + b) d)) := by
  constructor
  · intro hc m hm
    have hd := h.1 hc
    unfold InFirstBlock at hc hd
    simp only [Pi.sub_apply]
    rw [spWeights_eq_zero_of_ne a b c m (by intro e; rw [e] at hm; omega),
      spWeights_eq_zero_of_ne a b d m (by intro e; rw [e] at hm; omega)]
    simp
  · intro hc m hm
    have hd : ¬ InFirstBlock a b d := fun hd => hc (h.2 hd)
    unfold InFirstBlock at hc hd
    simp only [Pi.sub_apply]
    rw [spWeights_eq_zero_of_ne a b c m (by intro e; rw [e] at hm; omega),
      spWeights_eq_zero_of_ne a b d m (by intro e; rw [e] at hm; omega)]
    simp

lemma not_blkSupp_of_not_same {c d : Fin (a + b) ⊕ Fin (a + b)} (h : ¬ SameBlk a b c d) :
    ¬ BlkSupp1 a b (spWeights (a + b) c - spWeights (a + b) d) ∧
    ¬ BlkSupp2 a b (spWeights (a + b) c - spWeights (a + b) d) := by
  have key : ∀ x y : Fin (a + b) ⊕ Fin (a + b), spIdx a b x ≠ spIdx a b y →
      (spWeights (a + b) x - spWeights (a + b) y) (spIdx a b x) ≠ 0 := by
    intro x y hxy
    simp only [Pi.sub_apply]
    rw [spWeights_eq_zero_of_ne a b y _ hxy, sub_zero]
    exact (spWeights_ne_zero_iff a b x _).2 rfl
  have key' : ∀ x y : Fin (a + b) ⊕ Fin (a + b), spIdx a b x ≠ spIdx a b y →
      (spWeights (a + b) x - spWeights (a + b) y) (spIdx a b y) ≠ 0 := by
    intro x y hxy
    simp only [Pi.sub_apply]
    rw [spWeights_eq_zero_of_ne a b x _ hxy.symm, zero_sub, neg_ne_zero]
    exact (spWeights_ne_zero_iff a b y _).2 rfl
  have hne : spIdx a b c ≠ spIdx a b d := by
    intro e
    apply h
    unfold SameBlk InFirstBlock
    rw [e]
  by_cases hc : InFirstBlock a b c
  · have hd : ¬ InFirstBlock a b d := fun hd => h ⟨fun _ => hd, fun _ => hc⟩
    unfold InFirstBlock at hc hd
    exact ⟨fun h1 => key' c d hne (h1 _ (by omega)), fun h2 => key c d hne (h2 _ hc)⟩
  · have hd : InFirstBlock a b d := by
      by_contra hd; exact h ⟨fun h => absurd h hc, fun h => absurd h hd⟩
    unfold InFirstBlock at hc hd
    exact ⟨fun h1 => key c d hne (h1 _ (by omega)), fun h2 => key' c d hne (h2 _ hd)⟩

end Combinatorics

section RootSet

variable (a b : ℕ) (k : Type u) [Field k] [IsAlgClosed k]

/-- The image of the torus `T` of `G = Sp°` in `A = k[Sp°]`. -/
noncomputable abbrev spTMap (n : ℕ) : Ideal (GLHopf k (Fin n ⊕ Fin n) ⧸ spConnIdeal (Fin n) k) :=
  (spTorusIdeal.{u} k n).map (Ideal.Quotient.mk (spConnIdeal (Fin n) k))

/-- The ideal of `H` in `A = k[Sp°]`. -/
noncomputable abbrev blockIdealA :
    Ideal (GLHopf k (Fin (a + b) ⊕ Fin (a + b)) ⧸ spConnIdeal (Fin (a + b)) k) :=
  (blockIdeal a b k).map (Ideal.Quotient.mk (spConnIdeal (Fin (a + b)) k))

/-- The roots of `H` in the sense of `subgroupRootSet`: `α ≠ 0` and the `α`-weight space of
`Lie G` meets `Lie H`. -/
def blockRootSet : Set (CharLattice k (spTMap k (a + b))) :=
  {α | α ≠ 0 ∧ pdWeightSpace (spTMap k (a + b))
      (isTorusIdeal_map_spTorusIdeal k (a + b)).isTorus α ⊓
        pointDerivationKill (k := k) (blockIdealA a b k) ≠ ⊥}

variable {k}

omit [IsAlgClosed k] in
lemma pointDerivation_quot_ext {n : Type} [Fintype n] [DecidableEq n]
    (J : Ideal (GLHopf k n)) [J.IsHopfIdeal k] (E D : PointDerivation k (GLHopf k n ⧸ J))
    (h : ∀ i j, E (Ideal.Quotient.mk J (glX k n i j)) = D (Ideal.Quotient.mk J (glX k n i j))) :
    E = D := by
  have h1 : (pointDerivationQuotEquiv (k := k) J E).1 = (pointDerivationQuotEquiv (k := k) J D).1 := by
    apply PointDerivation.glToMatrix_injective
    ext i j
    exact h i j
  exact (pointDerivationQuotEquiv (k := k) J).injective (Subtype.ext h1)

end RootSet

section MainRoots

variable (a b : ℕ) {k : Type u} [Field k] [IsAlgClosed k]

lemma spPsi_eq_iff {n : ℕ} (α : CharLattice k (spTMap k n)) (i j : Fin n ⊕ Fin n) :
    α = wtChi (closure_spWeights n) (spConnIdeal (Fin n) k) (spConnIdeal_le_spTorusIdeal k n) i -
        wtChi (closure_spWeights n) (spConnIdeal (Fin n) k) (spConnIdeal_le_spTorusIdeal k n) j ↔
      spPsi k n α = spWeights n i - spWeights n j := by
  have hw := closure_spWeights n
  have hJ := spConnIdeal_le_spTorusIdeal k n
  have key : α = wtChi hw (spConnIdeal (Fin n) k) hJ i - wtChi hw (spConnIdeal (Fin n) k) hJ j ↔
      wtPsi hw (spConnIdeal (Fin n) k) hJ α =
        wtVec.{u} (spWeights n) i - wtVec.{u} (spWeights n) j := by
    rw [← wtPsi_wtChi hw (spConnIdeal (Fin n) k) hJ i, ← wtPsi_wtChi hw (spConnIdeal (Fin n) k) hJ j,
      ← map_sub]
    exact ⟨fun h => by rw [h], fun h => (wtPsi hw (spConnIdeal (Fin n) k) hJ).injective h⟩
  rw [key]
  exact ⟨fun h => congrArg ULift.down h, fun h => ULift.ext h⟩

/-- **Roots of `H = (Sp(V_1) × Sp(V_2))°` inside `G = Sp(V)°`.** A character `α` of `T` lies in
`blockRootSet` iff it is a root of `C_{a+b}` supported in one of the two blocks. -/
theorem mem_blockRootSet_iff (α : CharLattice k (spTMap k (a + b))) :
    α ∈ blockRootSet a b k ↔
      spPsi k (a + b) α ∈ PhiC (a + b) ∧
        (BlkSupp1 a b (spPsi k (a + b) α) ∨ BlkSupp2 a b (spPsi k (a + b) α)) := by
  classical
  have hw := closure_spWeights (a + b)
  have hJ := spConnIdeal_le_spTorusIdeal k (a + b)
  have hpsi0 : α ≠ 0 ↔ spPsi k (a + b) α ≠ 0 :=
    (map_ne_zero_iff (spPsi k (a + b)) (spPsi k (a + b)).injective).symm
  constructor
  · rintro ⟨hα0, hne⟩
    obtain ⟨D, hD, hD0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨hDw, hDk⟩ := Submodule.mem_inf.1 hD
    have hk : ∀ x ∈ blockIdealA a b k, D x = 0 := hDk
    have hex : ∃ i j, D (Ideal.Quotient.mk (spConnIdeal (Fin (a + b)) k)
        (glX k (Fin (a + b) ⊕ Fin (a + b)) i j)) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hD0 (pointDerivation_quot_eq_zero (spConnIdeal (Fin (a + b)) k) D hcon)
    obtain ⟨i, j, hij⟩ := hex
    have hpr := (mem_pdWeightSpace_iff _ _ α D).1 hDw
    have h2 : D (Ideal.Quotient.mk (spConnIdeal (Fin (a + b)) k)
          (glX k (Fin (a + b) ⊕ Fin (a + b)) i j)) =
        if α = wtChi hw (spConnIdeal (Fin (a + b)) k) hJ i -
            wtChi hw (spConnIdeal (Fin (a + b)) k) hJ j then
          D (Ideal.Quotient.mk (spConnIdeal (Fin (a + b)) k)
            (glX k (Fin (a + b) ⊕ Fin (a + b)) i j)) else 0 :=
      (congrArg (fun E : PointDerivation k _ => E (Ideal.Quotient.mk (spConnIdeal (Fin (a + b)) k)
          (glX k (Fin (a + b) ⊕ Fin (a + b)) i j))) hpr).symm.trans
        (torusWeightProj_wt_glX hw (spConnIdeal (Fin (a + b)) k) hJ α D i j)
    have hcond : α = wtChi hw (spConnIdeal (Fin (a + b)) k) hJ i -
        wtChi hw (spConnIdeal (Fin (a + b)) k) hJ j := by
      by_contra hc
      rw [ite_eq_right hc] at h2
      exact hij h2
    have hψ := (spPsi_eq_iff α i j).1 hcond
    have hsame : SameBlk a b i j := by
      by_contra hs
      exact hij (hk _ (Ideal.mem_map_of_mem _
        (matrixGroupIdeal_le_matrixIdentityIdeal k _ _ (glX_mem_matrixGroupIdeal_blockSp a b hs))))
    have hne0 : spWeights (a + b) i - spWeights (a + b) j ≠ 0 := by
      rw [← hψ]; exact hpsi0.1 hα0
    refine ⟨by rw [hψ]; exact spWeights_sub_mem_PhiC i j hne0, ?_⟩
    rw [hψ]
    by_cases hi : InFirstBlock a b i
    · exact Or.inl ((blkSupp_of_same a b hsame).1 hi)
    · exact Or.inr ((blkSupp_of_same a b hsame).2 hi)
  · rintro ⟨hPhi, hsupp⟩
    have hα0 : α ≠ 0 := hpsi0.2 (ne_zero_of_mem_PhiC hPhi)
    refine ⟨hα0, ?_⟩
    obtain ⟨E, hEsp, h2, hEw, i0, j0, hE1, -⟩ := exists_isRootMat (k := k) hPhi
    have hEs : ∀ c d, E c d ≠ 0 → SameBlk a b c d := by
      intro c d hne
      by_contra hs
      have hn := not_blkSupp_of_not_same a b hs
      rw [hEw c d hne] at hn
      rcases hsupp with h | h
      · exact hn.1 h
      · exact hn.2 h
    have hcurve : IsCurveIn (blockSp a b k) (rootCurve E) :=
      { at_zero := (isCurveIn_rootCurve hEsp h2).at_zero
        mem := fun t => ⟨rootElem E h2 t, (mem_blockSp_iff a b _).2
        ⟨rootElem_mem_spGroup hEsp h2 t, fun c d hcd => by
          have hcd' : c ≠ d := fun h => hcd (by subst h; exact Iff.rfl)
          have hE0 : E c d = 0 := by
            by_contra hne; exact hcd (hEs c d hne)
          rw [coe_rootElem]
          simp [hcd', hE0]⟩, by
        ext c d
        by_cases hcd : c = d <;> simp [rootCurve, hcd] <;> ring⟩ }
    have hLH : InLieOf (blockIdeal a b k) E := by
      have := inLieOf_curve_identity hcurve
      rw [rootCurve_derivative] at this
      exact this
    have hLG : InLieOf (spConnIdeal (Fin (a + b)) k) E := fun f hf =>
      hLH f (spConnIdeal_le_blockIdeal a b hf)
    let D : PointDerivation k (GLHopf k (Fin (a + b) ⊕ Fin (a + b)) ⧸
        spConnIdeal (Fin (a + b)) k) :=
      (pointDerivationQuotEquiv (k := k) (spConnIdeal (Fin (a + b)) k)).symm
        ⟨PointDerivation.glOfMatrix E, hLG⟩
    have hDmk : ∀ f, D (Ideal.Quotient.mk (spConnIdeal (Fin (a + b)) k) f) =
        PointDerivation.glOfMatrix E f := fun f => rfl
    have hDX : ∀ i j, D (Ideal.Quotient.mk (spConnIdeal (Fin (a + b)) k)
        (glX k (Fin (a + b) ⊕ Fin (a + b)) i j)) = E i j := fun i j => by
      rw [hDmk]
      exact congrFun (congrFun (PointDerivation.glToMatrix_glOfMatrix E) i) j
    have hDk : D ∈ pointDerivationKill (k := k) (blockIdealA a b k) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hy
      rw [hDmk]
      exact hLH x hx
    have hDw : D ∈ pdWeightSpace (spTMap k (a + b))
        (isTorusIdeal_map_spTorusIdeal k (a + b)).isTorus α := by
      rw [mem_pdWeightSpace_iff]
      apply pointDerivation_quot_ext (spConnIdeal (Fin (a + b)) k)
      intro i j
      refine (torusWeightProj_wt_glX hw (spConnIdeal (Fin (a + b)) k) hJ α D i j).trans ?_
      split_ifs with hc
      · rfl
      · rw [hDX]
        by_contra hne
        exact hc ((spPsi_eq_iff α i j).2 (hEw i j (Ne.symm hne)).symm)
    refine Submodule.ne_bot_iff _ |>.2 ⟨D, Submodule.mem_inf.2 ⟨hDw, hDk⟩, ?_⟩
    intro hD0
    have := hDX i0 j0
    rw [hD0, hE1] at this
    exact zero_ne_one (this)

/-- **`Φ(V_1) ⊔ Φ(V_2)` is closed in `Φ_C(a+b)`**: the closedness hypothesis of
`ReductivePairOfClosedSubsystem` (cited, BMRT Lemma 3.9) for `H = (Sp(V_1) × Sp(V_2))°`. -/
theorem blockRootSet_closed {α β : CharLattice k (spTMap k (a + b))}
    (hα : α ∈ blockRootSet a b k) (hβ : β ∈ blockRootSet a b k)
    (h : α + β ∈ rootSet (spTMap k (a + b))
      (isTorusIdeal_map_spTorusIdeal k (a + b)).isTorus) :
    α + β ∈ blockRootSet a b k := by
  rw [mem_blockRootSet_iff] at hα hβ ⊢
  rw [mem_rootSet_sp_iff] at h
  rw [map_add] at h ⊢
  obtain ⟨hu, hu'⟩ := hα
  obtain ⟨hv, hv'⟩ := hβ
  refine ⟨h, ?_⟩
  rcases hu' with h1 | h1 <;> rcases hv' with h2 | h2
  · exact Or.inl fun i hi => by simp [h1 i hi, h2 i hi]
  · exact absurd h (add_not_mem_PhiC_of_blocks a b hu hv h1 h2)
  · have := add_not_mem_PhiC_of_blocks a b hv hu h2 h1
    rw [add_comm (spPsi k (a + b) β) (spPsi k (a + b) α)] at this
    exact absurd h this
  · exact Or.inr fun i hi => by simp [h1 i hi, h2 i hi]

/-- `I_H ≤ I_T` in `A = k[Sp°]` (`T ⊆ H`). -/
theorem blockIdealA_le_spTMap : blockIdealA a b k ≤ spTMap k (a + b) :=
  Ideal.map_mono (blockIdeal_le_spTorusIdeal a b)

end MainRoots

end GroupScheme
end AlgebraicGeometry
