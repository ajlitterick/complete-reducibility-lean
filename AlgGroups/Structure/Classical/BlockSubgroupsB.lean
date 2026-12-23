/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Classical.BlockSubgroupsSO

/-!
# Block subsystem subgroups of `SO_{2(a+b)+1}`: `H = (SO(V_1) × SO(V_2))° ⊆ G = SO_{2(a+b)+1}`

The `B`-type analogue of `BlockSubgroupsSO.lean`, for `q_B` on `V = k^{Option (N ⊕ N)}`,
`N = Fin (a+b)`. `V_1` is spanned by the `e_{some c}` with `spIdx c < a` (hyperbolic, dimension
`2a`); `V_2` by the other `e_{some c}` together with `e_none` (dimension `2b+1`);
`V = V_1 ⊥ V_2` and `q_B` restricts to `q_D` on `V_1` and `q_B` on `V_2`. Every characteristic
(for `p = 2`, `e_none` spans the polar radical and lies in `V_2`).

* `blockB a b k`: the points of `O(q_B)` preserving both blocks; `mem_blockB_iff`.
* `blockIdealB a b k`: the Hopf ideal of `H = (blockB)°`; `soB ≤ blockIdealB ≤ I(T)`.
* `mem_blockRootSetB_iff`: `α` lies in the roots of `H` iff `charEquivB α ∈ Φ_B(a+b)` and
  either `α` is a long root supported in the first `a` coordinates (`Φ_D(V_1)`) or `α` is supported
  in the last `b` coordinates (`Φ_B(V_2)`).
* `blockRootSetB_closed`: this set is closed under addition inside `Φ_B(a+b)`.

For `a = 4`, `b = 2`: `H = D₄ B₂ ⊆ B₆`.
-/

open Polynomial
open scoped Matrix

universe u

namespace AlgebraicGeometry
namespace GroupScheme
namespace Orth

open ClassicalForms ClassicalRoots

section Defs

variable (a b : ℕ)

/-- Membership of a basis vector in the first block `V_1` (never `e_none`). -/
def InBlk1B : Option (Fin (a + b) ⊕ Fin (a + b)) → Prop
  | none => False
  | some c => InFirstBlock a b c

instance (c : Option (Fin (a + b) ⊕ Fin (a + b))) : Decidable (InBlk1B a b c) := by
  cases c <;> (unfold InBlk1B; infer_instance)

/-- Two basis vectors lie in the same block. -/
def SameBlkB (c d : Option (Fin (a + b) ⊕ Fin (a + b))) : Prop := InBlk1B a b c ↔ InBlk1B a b d

variable (k : Type u) [Field k]

/-- The diagonal entries of `blkScalarB s`: `s` on `V_1`, `1` on `V_2`. -/
def blkDB (s : k) (c : Option (Fin (a + b) ⊕ Fin (a + b))) : k := if InBlk1B a b c then s else 1

/-- The element acting by `s` on `V_1` and by `1` on `V_2`. -/
def blkScalarB (s : kˣ) : Matrix.GeneralLinearGroup (Option (Fin (a + b) ⊕ Fin (a + b))) k :=
  ⟨Matrix.diagonal (blkDB a b k s), Matrix.diagonal (blkDB a b k ((s⁻¹ : kˣ) : k)), by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext c; unfold blkDB; split_ifs <;> simp, by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext c; unfold blkDB; split_ifs <;> simp⟩

/-- The block-diagonal orthogonal group `O(V_1) × O(V_2) ⊆ O(V)` at the level of points. -/
noncomputable def blockB :
    Subgroup (Matrix.GeneralLinearGroup (Option (Fin (a + b) ⊕ Fin (a + b))) k) :=
  oGroup k (Option (Fin (a + b) ⊕ Fin (a + b))) (qB (Fin (a + b)) k) ⊓
    ⨅ s : kˣ, Subgroup.centralizer {blkScalarB a b k s}

variable {k}

lemma blkDB_eq_of_same {c d : Option (Fin (a + b) ⊕ Fin (a + b))} (h : SameBlkB a b c d) (s : k) :
    blkDB a b k s c = blkDB a b k s d := by
  by_cases hc : InBlk1B a b c
  · simp [blkDB, hc, h.1 hc]
  · have hd : ¬ InBlk1B a b d := fun hd => hc (h.2 hd)
    simp [blkDB, hc, hd]

lemma mem_blockB_iff [IsAlgClosed k]
    (g : Matrix.GeneralLinearGroup (Option (Fin (a + b) ⊕ Fin (a + b))) k) :
    g ∈ blockB a b k ↔
      g ∈ oGroup k (Option (Fin (a + b) ⊕ Fin (a + b))) (qB (Fin (a + b)) k) ∧
      ∀ c d, ¬ SameBlkB a b c d → (g : Matrix _ _ k) c d = 0 := by
  classical
  have key : ∀ s : kˣ, g ∈ Subgroup.centralizer {blkScalarB a b k s} ↔
      ∀ c d, (g : Matrix _ _ k) c d * blkDB a b k s d = blkDB a b k s c * (g : Matrix _ _ k) c d := by
    intro s
    rw [Subgroup.mem_centralizer_iff]
    simp only [Set.mem_singleton_iff, forall_eq]
    constructor
    · intro h c d
      have := congrArg (fun m : Matrix.GeneralLinearGroup _ k =>
        (m : Matrix (Option (Fin (a + b) ⊕ Fin (a + b))) (Option (Fin (a + b) ⊕ Fin (a + b))) k) c d) h
      simpa [blkScalarB, Matrix.diagonal_mul, Matrix.mul_diagonal] using this.symm
    · intro h
      apply Units.ext
      ext c d
      have := h c d
      simpa [blkScalarB, Matrix.diagonal_mul, Matrix.mul_diagonal] using this.symm
  unfold blockB
  rw [Subgroup.mem_inf, Subgroup.mem_iInf]
  simp only [key]
  refine and_congr_right fun _ => ⟨fun h c d hcd => ?_, fun h s c d => ?_⟩
  · obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset k)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    have h1 := h (Units.mk0 s hs.1) c d
    have e : ∀ x : Option (Fin (a + b) ⊕ Fin (a + b)), blkDB a b k ((Units.mk0 s hs.1 : kˣ) : k) x =
        if InBlk1B a b x then s else 1 := fun x => rfl
    rw [e, e] at h1
    by_cases hc : InBlk1B a b c
    · have hd : ¬ InBlk1B a b d := fun hd => hcd ⟨fun _ => hd, fun _ => hc⟩
      simp only [hd, hc, ite_false, ite_true] at h1
      have : (g : Matrix _ _ k) c d * (1 - s) = 0 := by linear_combination h1
      rcases mul_eq_zero.1 this with h2 | h2
      · exact h2
      · exact absurd (sub_eq_zero.1 h2).symm hs.2
    · have hd : InBlk1B a b d := by
        by_contra hd; exact hcd ⟨fun h => absurd h hc, fun h => absurd h hd⟩
      simp only [hd, hc, ite_false, ite_true] at h1
      have : (g : Matrix _ _ k) c d * (s - 1) = 0 := by linear_combination h1
      rcases mul_eq_zero.1 this with h2 | h2
      · exact h2
      · exact absurd (sub_eq_zero.1 h2) hs.2
  · by_cases hcd : SameBlkB a b c d
    · rw [blkDB_eq_of_same a b hcd (s : k)]; ring
    · rw [h c d hcd]; simp

end Defs

section Ideals

variable (a b : ℕ) (k : Type u) [Field k] [IsAlgClosed k]

/-- The Hopf ideal of `H = (O(V_1) × O(V_2))°`, the identity component of the block-diagonal
points, as an ideal of `GLHopf k (N ⊕ N)`. -/
noncomputable def blockIdealB : Ideal (GLHopf k (Option (Fin (a + b) ⊕ Fin (a + b)))) :=
  matrixIdentityIdeal k (Option (Fin (a + b) ⊕ Fin (a + b))) (blockB a b k)

instance isHopfIdeal_blockIdealB : (blockIdealB a b k).IsHopfIdeal k :=
  isHopfIdeal_matrixIdentityIdeal k _ _

instance isPrime_blockIdealB : (blockIdealB a b k).IsPrime := by
  unfold blockIdealB matrixIdentityIdeal
  exact RingHom.ker_isPrime _

instance isDomain_quotient_blockIdealB :
    IsDomain (GLHopf k (Option (Fin (a + b) ⊕ Fin (a + b))) ⧸ blockIdealB a b k) :=
  Ideal.Quotient.isDomain _

variable {k}

/-- Off-block matrix entries vanish on `H`. -/
lemma glX_mem_matrixGroupIdeal_blockB {c d : Option (Fin (a + b) ⊕ Fin (a + b))} (h : ¬ SameBlkB a b c d) :
    glX k (Option (Fin (a + b) ⊕ Fin (a + b))) c d ∈
      matrixGroupIdeal k (Option (Fin (a + b) ⊕ Fin (a + b))) (blockB a b k) := by
  rw [matrixGroupIdeal, mem_vanishingIdeal_iff]
  intro p hp
  obtain ⟨g, hg, hp⟩ := hp
  subst hp
  have h1 : ((GLHopf.pointsEquiv k k _ ((GLHopf.pointsEquiv k k (Option (Fin (a + b) ⊕ Fin (a + b)))).symm g) :
      Matrix.GeneralLinearGroup _ k) : Matrix _ _ k) c d =
      ((GLHopf.pointsEquiv k k (Option (Fin (a + b) ⊕ Fin (a + b)))).symm g).ofConv (glX k _ c d) := rfl
  rw [MulEquiv.apply_symm_apply] at h1
  exact h1.symm.trans (((mem_blockB_iff a b g).1 hg).2 c d h)

lemma matrixGroupIdeal_o_le_blockB :
    matrixGroupIdeal k (Option (Fin (a + b) ⊕ Fin (a + b)))
        (oGroup k (Option (Fin (a + b) ⊕ Fin (a + b))) (qB (Fin (a + b)) k)) ≤
      matrixGroupIdeal k (Option (Fin (a + b) ⊕ Fin (a + b))) (blockB a b k) := by
  intro f hf
  rw [matrixGroupIdeal, mem_vanishingIdeal_iff]
  intro p hp
  obtain ⟨g, hg, hp⟩ := hp
  subst hp
  exact (mem_vanishingIdeal_iff k _ _ f).1 hf _ ⟨g, ((mem_blockB_iff a b g).1 hg).1, rfl⟩

/-- `T ⊆ H`, vanishing-ideal form: `I(block-diagonal points) ≤ I(T)`. -/
theorem matrixGroupIdeal_blockB_le_wtTorusIdeal :
    matrixGroupIdeal k (Option (Fin (a + b) ⊕ Fin (a + b))) (blockB a b k) ≤
      wtTorusIdeal.{u} k (orthWeightsB (a + b)) := by
  intro f hf
  by_contra hne
  have hne' : wtBialgHom.{u} k (orthWeightsB (a + b)) f ≠ 0 := fun h =>
    hne ((mem_wtTorusIdeal k (orthWeightsB (a + b)) f).2 h)
  obtain ⟨φ, hφ⟩ := exists_algHom_ne_zero_of_isReduced (k := k) hne'
  let ψ : GLHopf k (Option (Fin (a + b) ⊕ Fin (a + b))) →ₐ[k] k :=
    φ.comp (wtBialgHom.{u} k (orthWeightsB (a + b))).toAlgHom
  let g := GLHopf.pointsEquiv k k (Option (Fin (a + b) ⊕ Fin (a + b))) (WithConv.toConv ψ)
  have hent : ∀ c d, ((g : Matrix.GeneralLinearGroup _ k) : Matrix _ _ k) c d =
      φ (if c = d then AddMonoidAlgebra.single (wtVec.{u} (orthWeightsB (a + b)) c) (1 : k)
        else 0) :=
    fun c d => by
      rw [pointsEquiv_apply_entry]
      change φ (wtBialgHom.{u} k (orthWeightsB (a + b)) (glX k _ c d)) = _
      rw [wtBialgHom_glX']
  have hoff : ∀ c d : Option (Fin (a + b) ⊕ Fin (a + b)), c ≠ d →
      ((g : Matrix.GeneralLinearGroup _ k) : Matrix _ _ k) c d = 0 :=
    fun c d hcd => by rw [hent, ite_eq_right hcd, map_zero]
  have ho : g ∈ oGroup k (Option (Fin (a + b) ⊕ Fin (a + b))) (qB (Fin (a + b)) k) := by
    refine mem_oGroup_qB_of_diagonal g hoff ?_ (fun i => ?_)
    · rw [hent, ite_eq_left rfl]
      have h0 : wtVec.{u} (orthWeightsB (a + b)) none = 0 := by
        apply ULift.ext
        simp [wtVec]
      rw [h0, ← AddMonoidAlgebra.one_def, map_one]; simp
    · rw [hent, hent, ite_eq_left rfl, ite_eq_left rfl, ← map_mul, AddMonoidAlgebra.single_mul_single]
      have h0 : wtVec.{u} (orthWeightsB (a + b)) (some (Sum.inl i)) +
          wtVec.{u} (orthWeightsB (a + b)) (some (Sum.inr i)) = 0 := by
        apply ULift.ext
        simp [wtVec]
      rw [h0, mul_one, ← AddMonoidAlgebra.one_def, map_one]
  have hg : g ∈ blockB a b k := by
    rw [mem_blockB_iff]
    refine ⟨ho, fun c d hcd => ?_⟩
    exact hoff c d (fun h => hcd (by subst h; exact Iff.rfl))
  have hmem : WithConv.toConv ψ ∈ matrixPoints k (Option (Fin (a + b) ⊕ Fin (a + b))) (blockB a b k) :=
    ⟨g, hg, by simp [g]⟩
  have h1 := (mem_vanishingIdeal_iff k _ _ f).1 hf _ hmem
  exact hφ h1

/-- `T ⊆ H`: the diagonal torus lies in `H`. -/
theorem blockIdealB_le_wtTorusIdeal :
    blockIdealB a b k ≤ wtTorusIdeal.{u} k (orthWeightsB (a + b)) :=
  matrixIdentityIdeal_le_ker_of_bialgHom (blockB a b k)
    (wtBialgHom.{u} k (orthWeightsB (a + b))) (matrixGroupIdeal_blockB_le_wtTorusIdeal a b)

/-- `H ⊆ G`: `I(SO) ≤ I(H)`. -/
theorem soB_le_blockIdealB : soB k (a + b) ≤ blockIdealB a b k := by
  have h := matrixIdentityIdeal_le_ker_of_bialgHom
    (oGroup k (Option (Fin (a + b) ⊕ Fin (a + b))) (qB (Fin (a + b)) k))
    (Bialgebra.Quotient.mkBialgHom (R := k) (blockIdealB a b k)) (fun f hf => by
      have h1 := matrixGroupIdeal_o_le_blockB a b (k := k) hf
      have h2 := matrixGroupIdeal_le_matrixIdentityIdeal k _ _ h1
      exact Ideal.Quotient.eq_zero_iff_mem.2 h2)
  intro x hx
  exact Ideal.Quotient.eq_zero_iff_mem.1 (h hx)

end Ideals

section Combinatorics

variable (a b : ℕ)

lemma InBlk1B_none : ¬ InBlk1B a b none := fun h => h

@[simp] lemma InBlk1B_some (c : Fin (a + b) ⊕ Fin (a + b)) :
    InBlk1B a b (some c) ↔ InFirstBlock a b c := Iff.rfl

lemma sameBlkB_of_not_blk1 {c d : Option (Fin (a + b) ⊕ Fin (a + b))} (hc : ¬ InBlk1B a b c)
    (hd : ¬ InBlk1B a b d) : SameBlkB a b c d :=
  ⟨fun h => absurd h hc, fun h => absurd h hd⟩

lemma abs_le_one_of_mem_PhiB {n : ℕ} {v : Fin n → ℤ} (hv : v ∈ PhiB n) (m : Fin n) :
    |v m| ≤ 1 := by
  classical
  rcases mem_PhiB.1 hv with ⟨i, j, hij, s, t, hs, ht, rfl⟩ | ⟨i, s, hs, rfl⟩
  · rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
      by_cases hmi : m = i <;> by_cases hmj : m = j <;>
      first
        | (exfalso; exact hij (hmi.symm.trans hmj))
        | simp [eps, hmi, hmj, hij, hij.symm]
  · rcases hs with rfl | rfl <;> by_cases hmi : m = i <;> simp [eps, hmi]

lemma sum_abs_PhiB_cases {n : ℕ} {v : Fin n → ℤ} (hv : v ∈ PhiB n) :
    ∑ i, |v i| = 2 ∨ ∑ i, |v i| = 1 := by
  classical
  rcases mem_PhiB.1 hv with hl | ⟨i, s, hs, rfl⟩
  · exact Or.inl (sum_abs_of_mem_PhiD (mem_PhiD.2 hl))
  · right
    have : ∀ m, |(s • eps i) m| = if m = i then 1 else 0 := by
      intro m
      rcases hs with rfl | rfl <;> by_cases hmi : m = i <;> simp [eps, hmi]
    simp only [this]
    simp

lemma sum_mod_long {n : ℕ} {v : Fin n → ℤ} (hv : v ∈ PhiD n) : (∑ i, v i) % 2 = 0 := by
  classical
  obtain ⟨i, j, hij, s, t, hs, ht, rfl⟩ := mem_PhiD.1 hv
  simp only [Pi.add_apply, Finset.sum_add_distrib, Pi.smul_apply, smul_eq_mul]
  have h1 : ∑ m, s * eps i m = s := by simp [eps, Pi.single_apply]
  have h2 : ∑ m, t * eps j m = t := by simp [eps, Pi.single_apply]
  rw [h1, h2]
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> omega

lemma sum_mod_short {n : ℕ} {v : Fin n → ℤ} (hv : IsShort v) : (∑ i, v i) % 2 = 1 := by
  classical
  obtain ⟨i, s, hs, rfl⟩ := hv
  simp only [Pi.smul_apply, smul_eq_mul]
  have h1 : ∑ m, s * eps i m = s := by simp [eps, Pi.single_apply]
  rw [h1]
  rcases hs with rfl | rfl <;> omega

/-- The sum of two long roots is a long root, if it is a root of `B_n`. -/
lemma add_mem_PhiD_of_mem_PhiB {n : ℕ} {u v : Fin n → ℤ} (hu : u ∈ PhiD n) (hv : v ∈ PhiD n)
    (h : u + v ∈ PhiB n) : u + v ∈ PhiD n := by
  rcases mem_PhiB.1 h with hl | hs
  · exact mem_PhiD.2 hl
  · exfalso
    have h1 := sum_mod_short hs
    have h2 := sum_mod_long hu
    have h3 := sum_mod_long hv
    simp only [Pi.add_apply, Finset.sum_add_distrib] at h1
    omega

/-- The sum of a long root supported in `V_1` and a root of `B` supported in `V_2` is not a
root of `B` (it would have `3` or `4` nonzero coordinates counted with absolute values). -/
lemma add_not_mem_PhiB_of_blocks {u v : Fin (a + b) → ℤ} (hu : u ∈ PhiD (a + b))
    (hv : v ∈ PhiB (a + b)) (h1 : BlkSupp1 a b u) (h2 : BlkSupp2 a b v) :
    u + v ∉ PhiB (a + b) := by
  intro h
  have e : ∀ m, |(u + v) m| = |u m| + |v m| := by
    intro m
    by_cases hm : m.val < a
    · simp [h2 m hm]
    · simp [h1 m (not_lt.1 hm)]
  have h3 := sum_abs_PhiB_cases h
  have h4 := sum_abs_PhiB_cases hv
  simp only [e, Finset.sum_add_distrib, sum_abs_of_mem_PhiD hu] at h3
  omega

lemma not_mem_PhiB_two_w (n : ℕ) (y : Fin n ⊕ Fin n) :
    orthWeightsD n y.swap - orthWeightsD n y ∉ PhiB n := by
  intro h
  have key : ∀ i : Fin n, ¬ (|(orthWeightsD n (Sum.inr i) - orthWeightsD n (Sum.inl i)) i| ≤ 1) ∧
      ¬ (|(orthWeightsD n (Sum.inl i) - orthWeightsD n (Sum.inr i)) i| ≤ 1) := by
    intro i
    simp [eps]
  rcases y with i | i
  · exact (key i).1 (abs_le_one_of_mem_PhiB (by simpa using h) i)
  · exact (key i).2 (abs_le_one_of_mem_PhiB (by simpa using h) i)

lemma blkSuppB_of_same {c d : Option (Fin (a + b) ⊕ Fin (a + b))} (h : SameBlkB a b c d) :
    (InBlk1B a b c → BlkSupp1 a b (orthWeightsB (a + b) c - orthWeightsB (a + b) d)) ∧
    (¬ InBlk1B a b c → BlkSupp2 a b (orthWeightsB (a + b) c - orthWeightsB (a + b) d)) := by
  rcases c with _ | c <;> rcases d with _ | d
  · exact ⟨fun h => absurd h (InBlk1B_none a b), fun _ m _ => by simp⟩
  · have hd : ¬ InFirstBlock a b d := fun hd => absurd (h.2 hd) (InBlk1B_none a b)
    refine ⟨fun h => absurd h (InBlk1B_none a b), fun _ m hm => ?_⟩
    simp only [orthWeightsB_none, orthWeightsB_some, Pi.sub_apply, Pi.zero_apply, zero_sub,
      neg_eq_zero]
    exact spWeights_eq_zero_of_ne a b d m (by intro e; rw [e] at hm; unfold InFirstBlock at hd; omega)
  · have hc : ¬ InFirstBlock a b c := fun hc => absurd (h.1 hc) (InBlk1B_none a b)
    refine ⟨fun h' => absurd ((InBlk1B_some a b c).1 h') hc, fun _ m hm => ?_⟩
    simp only [orthWeightsB_none, orthWeightsB_some, Pi.sub_apply, Pi.zero_apply, sub_zero]
    exact spWeights_eq_zero_of_ne a b c m (by intro e; rw [e] at hm; unfold InFirstBlock at hc; omega)
  · exact blkSuppD_of_same a b h

lemma not_blkSuppB_of_not_same {c d : Fin (a + b) ⊕ Fin (a + b)} (h : ¬ SameBlk a b c d) :
    ¬ BlkSupp1 a b (orthWeightsB (a + b) (some c) - orthWeightsB (a + b) (some d)) ∧
    ¬ BlkSupp2 a b (orthWeightsB (a + b) (some c) - orthWeightsB (a + b) (some d)) :=
  not_blkSuppD_of_not_same a b h

lemma spIdx_signIdx (s : ℤ) (i : Fin (a + b)) : spIdx a b (signIdx s i) = i := by
  unfold signIdx; split_ifs <;> rfl

end Combinatorics

section Curves

variable (a b : ℕ) {k : Type u} [Field k] [IsAlgClosed k]

/-- The long root curve `1 + t (E_{xy} - E_{y'x'})` for `x, y` in the same block lies in `H`. -/
lemma isCurveIn_blockB_rootBl {x y : Fin (a + b) ⊕ Fin (a + b)} (hxy : x ≠ y)
    (hs : SameBlk a b x y) :
    IsCurveIn (blockB a b k) (polyCurve (rootBl x y)
      (0 : Matrix (Option (Fin (a + b) ⊕ Fin (a + b))) (Option (Fin (a + b) ⊕ Fin (a + b))) k)) := by
  have hO := isCurveIn_oGroup_rootBl (k := k) (l := Fin (a + b)) hxy
  refine ⟨hO.at_zero, fun t => ?_⟩
  obtain ⟨g, hg, hge⟩ := hO.mem t
  refine ⟨g, (mem_blockB_iff a b g).2 ⟨hg, fun c d hcd => ?_⟩, hge⟩
  rw [hge, polyCurve_map]
  have hc : c ≠ d := fun h => hcd (by subst h; exact Iff.rfl)
  have hr : (rootBl x y : Matrix _ _ k) c d = 0 := by
    simp only [rootBl, Matrix.sub_apply, Matrix.single_apply]
    rw [ite_eq_right, ite_eq_right]
    · simp
    · rintro ⟨rfl, rfl⟩; exact hcd (sameBlk_swap_swap a b hs)
    · rintro ⟨rfl, rfl⟩; exact hcd hs
  simp [hc, hr]

/-- The short root curve `1 + t (E_{0,c'} - 2 E_{c,0}) - t² E_{c,c'}` for `c ∈ V_2` lies in `H`. -/
lemma isCurveIn_blockB_rootBs {c : Fin (a + b) ⊕ Fin (a + b)} (hc : ¬ InFirstBlock a b c) :
    IsCurveIn (blockB a b k) (polyCurve (rootBsN c) (rootBsM c)) := by
  have hO := isCurveIn_oGroup_rootBs (k := k) (l := Fin (a + b)) c
  have hc' : ¬ InFirstBlock a b c.swap := by
    unfold InFirstBlock at hc ⊢; rw [spIdx_swap]; exact hc
  refine ⟨hO.at_zero, fun t => ?_⟩
  obtain ⟨g, hg, hge⟩ := hO.mem t
  refine ⟨g, (mem_blockB_iff a b g).2 ⟨hg, fun c1 d1 hcd => ?_⟩, hge⟩
  rw [hge, polyCurve_map]
  have hne : c1 ≠ d1 := fun h => hcd (by subst h; exact Iff.rfl)
  have hN : (rootBsN c : Matrix _ _ k) c1 d1 = 0 := by
    simp only [rootBsN, Matrix.sub_apply, Matrix.single_apply]
    rw [ite_eq_right, ite_eq_right]
    · simp
    · rintro ⟨rfl, rfl⟩
      exact hcd (sameBlkB_of_not_blk1 a b hc (InBlk1B_none a b))
    · rintro ⟨rfl, rfl⟩
      exact hcd (sameBlkB_of_not_blk1 a b (InBlk1B_none a b) hc')
  have hM : (rootBsM c : Matrix _ _ k) c1 d1 = 0 := by
    simp only [rootBsM, Matrix.neg_apply, Matrix.single_apply]
    rw [ite_eq_right]
    · simp
    · rintro ⟨rfl, rfl⟩
      exact hcd (sameBlkB_of_not_blk1 a b hc hc')
  simp [hne, hN, hM]

end Curves

section RootSet

variable (a b : ℕ) (k : Type u) [Field k] [IsAlgClosed k]

/-- The ideal of `H` in `A = k[SO_{2(a+b)+1}]`. -/
noncomputable abbrev blockIdealBA :
    Ideal (GLHopf k (Option (Fin (a + b) ⊕ Fin (a + b))) ⧸ soB k (a + b)) :=
  (blockIdealB a b k).map (Ideal.Quotient.mk (soB k (a + b)))

/-- The roots of `H` in the sense of `subgroupRootSet`: `α ≠ 0` and the `α`-weight space of
`Lie G` meets `Lie H`. -/
def blockRootSetB : Set (CharLattice k (torusIdealB k (a + b))) :=
  {α | α ≠ 0 ∧ pdWeightSpace (torusIdealB k (a + b))
      (isTorusIdeal_map_orthTorusB k (a + b)).isTorus α ⊓
        pointDerivationKill (k := k) (blockIdealBA a b k) ≠ ⊥}

end RootSet

section MainRoots

variable (a b : ℕ) {k : Type u} [Field k] [IsAlgClosed k]

lemma charEquivB_eq_iff {n : ℕ} (α : CharLattice k (torusIdealB k n))
    (i j : Option (Fin n ⊕ Fin n)) :
    α = wtChi (closure_orthWeightsB n) (soB k n) (soIdeal_qB_le_wtTorusIdeal k n) i -
        wtChi (closure_orthWeightsB n) (soB k n) (soIdeal_qB_le_wtTorusIdeal k n) j ↔
      charEquivB k n α = orthWeightsB n i - orthWeightsB n j := by
  have hw := closure_orthWeightsB n
  have hJ := soIdeal_qB_le_wtTorusIdeal k n
  have key : α = wtChi hw (soB k n) hJ i - wtChi hw (soB k n) hJ j ↔
      wtPsi hw (soB k n) hJ α =
        wtVec.{u} (orthWeightsB n) i - wtVec.{u} (orthWeightsB n) j := by
    rw [← wtPsi_wtChi hw (soB k n) hJ i, ← wtPsi_wtChi hw (soB k n) hJ j, ← map_sub]
    exact ⟨fun h => by rw [h], fun h => (wtPsi hw (soB k n) hJ).injective h⟩
  rw [key]
  exact ⟨fun h => congrArg ULift.down h, fun h => ULift.ext h⟩

/-- **Roots of `H = (SO(V_1) × SO(V_2))°` inside `G = SO_{2(a+b)+1}`.** A character `α` of `T`
lies in `blockRootSetB` iff it is a root of `B_{a+b}` which is either a long root supported in the
first `a` coordinates (a root of `D_a`, the roots of `SO(V_1)`) or is supported in the last `b`
coordinates (a root of `B_b`, the roots of `SO(V_2)`). -/
theorem mem_blockRootSetB_iff (α : CharLattice k (torusIdealB k (a + b))) :
    α ∈ blockRootSetB a b k ↔
      charEquivB k (a + b) α ∈ PhiB (a + b) ∧
        ((BlkSupp1 a b (charEquivB k (a + b) α) ∧ charEquivB k (a + b) α ∈ PhiD (a + b)) ∨
          BlkSupp2 a b (charEquivB k (a + b) α)) := by
  classical
  have hw := closure_orthWeightsB (a + b)
  have hJ := soIdeal_qB_le_wtTorusIdeal k (a + b)
  constructor
  · rintro ⟨hα0, hne⟩
    have hroot : α ∈ rootSet (torusIdealB k (a + b))
        (isTorusIdeal_map_orthTorusB k (a + b)).isTorus :=
      ⟨hα0, fun h => hne (by rw [h]; exact bot_inf_eq _)⟩
    have hPhi := (rootSet_qB_iff α).1 hroot
    obtain ⟨D, hD, hD0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨hDw, hDk⟩ := Submodule.mem_inf.1 hD
    have hk : ∀ x ∈ blockIdealBA a b k, D x = 0 := hDk
    have hex : ∃ i j, D (Ideal.Quotient.mk (soB k (a + b))
        (glX k (Option (Fin (a + b) ⊕ Fin (a + b))) i j)) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hD0 (pointDerivation_quot_eq_zero (soB k (a + b)) D hcon)
    obtain ⟨i, j, hij⟩ := hex
    have hpr := (mem_pdWeightSpace_iff _ _ α D).1 hDw
    have h2 : D (Ideal.Quotient.mk (soB k (a + b))
          (glX k (Option (Fin (a + b) ⊕ Fin (a + b))) i j)) =
        if α = wtChi hw (soB k (a + b)) hJ i - wtChi hw (soB k (a + b)) hJ j then
          D (Ideal.Quotient.mk (soB k (a + b))
            (glX k (Option (Fin (a + b) ⊕ Fin (a + b))) i j)) else 0 :=
      (congrArg (fun E : PointDerivation k _ => E (Ideal.Quotient.mk (soB k (a + b))
          (glX k (Option (Fin (a + b) ⊕ Fin (a + b))) i j))) hpr).symm.trans
        (torusWeightProj_wt_glX hw (soB k (a + b)) hJ α D i j)
    have hcond : α = wtChi hw (soB k (a + b)) hJ i - wtChi hw (soB k (a + b)) hJ j := by
      by_contra hc
      rw [ite_eq_right hc] at h2
      exact hij h2
    have hψ := (charEquivB_eq_iff α i j).1 hcond
    have hsame : SameBlkB a b i j := by
      by_contra hs
      exact hij (hk _ (Ideal.mem_map_of_mem _
        (matrixGroupIdeal_le_matrixIdentityIdeal k _ _ (glX_mem_matrixGroupIdeal_blockB a b hs))))
    refine ⟨hPhi, ?_⟩
    have hz : charEquivB k (a + b) α ≠ 0 := fun h => hα0 ((map_eq_zero_iff _
      (charEquivB k (a + b)).injective).1 h)
    by_cases hi : InBlk1B a b i
    · left
      refine ⟨by rw [hψ]; exact (blkSuppB_of_same a b hsame).1 hi, ?_⟩
      -- both indices are `some`, in block 1
      rcases i with _ | x
      · exact absurd hi (InBlk1B_none a b)
      rcases j with _ | y
      · exact absurd (hsame.1 hi) (InBlk1B_none a b)
      by_cases hsw : x = y.swap
      · exfalso
        rw [hψ, hsw] at hPhi
        exact not_mem_PhiB_two_w (a + b) y (by simpa using hPhi)
      · have hne' : orthWeightsD (a + b) x ≠ orthWeightsD (a + b) y := fun h => hz (by
          rw [hψ]; simp [orthWeightsB, h])
        rw [hψ]
        exact orthWeightsD_sub_mem_PhiD hne' hsw
    · right
      rw [hψ]
      exact (blkSuppB_of_same a b hsame).2 hi
  · rintro ⟨hPhi, hsupp⟩
    have hα0 : α ≠ 0 := by
      intro h
      rcases mem_PhiB.1 hPhi with hl | ⟨i, s, hs, hv⟩
      · exact ne_zero_of_mem_PhiD (mem_PhiD.2 hl) (by rw [h]; exact map_zero _)
      · have h' : charEquivB k (a + b) α = 0 := by rw [h]; exact map_zero _
        rw [hv] at h'
        have := congrFun h' i
        rcases hs with rfl | rfl <;> simp [eps] at this
    refine ⟨hα0, ?_⟩
    -- a curve in `H` whose tangent vector has a nonzero `α`-weight entry
    suffices hmain : ∃ (M : Matrix (Option (Fin (a + b) ⊕ Fin (a + b)))
        (Option (Fin (a + b) ⊕ Fin (a + b))) k) (i j : Option (Fin (a + b) ⊕ Fin (a + b))),
        InLieOf (blockIdealB a b k) M ∧ M i j ≠ 0 ∧
        ∀ c d, M c d ≠ 0 → charEquivB k (a + b) α = orthWeightsB (a + b) c - orthWeightsB (a + b) d by
      obtain ⟨M, i, j, hLH, hMij, hall⟩ := hmain
      have hLG : InLieOf (soB k (a + b)) M := fun f hf => hLH f (soB_le_blockIdealB a b hf)
      let D : PointDerivation k (GLHopf k (Option (Fin (a + b) ⊕ Fin (a + b))) ⧸
          soB k (a + b)) :=
        (pointDerivationQuotEquiv (k := k) (soB k (a + b))).symm
          ⟨PointDerivation.glOfMatrix M, hLG⟩
      have hDmk : ∀ f, D (Ideal.Quotient.mk (soB k (a + b)) f) =
          PointDerivation.glOfMatrix M f := fun f => rfl
      have hDX : ∀ i j, D (Ideal.Quotient.mk (soB k (a + b))
          (glX k (Option (Fin (a + b) ⊕ Fin (a + b))) i j)) = M i j := fun i j => by
        rw [hDmk]
        exact congrFun (congrFun (PointDerivation.glToMatrix_glOfMatrix M) i) j
      have hDk : D ∈ pointDerivationKill (k := k) (blockIdealBA a b k) := by
        intro y' hy
        obtain ⟨x', hx, rfl⟩ :=
          (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hy
        rw [hDmk]
        exact hLH x' hx
      have hDw : D ∈ pdWeightSpace (torusIdealB k (a + b))
          (isTorusIdeal_map_orthTorusB k (a + b)).isTorus α := by
        rw [mem_pdWeightSpace_iff]
        apply pointDerivation_quot_ext (soB k (a + b))
        intro i j
        refine (torusWeightProj_wt_glX hw (soB k (a + b)) hJ α D i j).trans ?_
        split_ifs with hc
        · rfl
        · rw [hDX]
          by_contra hne
          apply hc
          rw [charEquivB_eq_iff]
          exact hall i j (fun h => hne h.symm)
      refine Submodule.ne_bot_iff _ |>.2 ⟨D, Submodule.mem_inf.2 ⟨hDw, hDk⟩, ?_⟩
      intro hD0
      have := hDX i j
      rw [hD0] at this
      exact hMij this.symm
    have hlongP : charEquivB k (a + b) α ∈ PhiD (a + b) →
        (BlkSupp1 a b (charEquivB k (a + b) α) ∨ BlkSupp2 a b (charEquivB k (a + b) α)) →
        ∃ (M : Matrix (Option (Fin (a + b) ⊕ Fin (a + b)))
          (Option (Fin (a + b) ⊕ Fin (a + b))) k) (i j : Option (Fin (a + b) ⊕ Fin (a + b))),
          InLieOf (blockIdealB a b k) M ∧ M i j ≠ 0 ∧
          ∀ c d, M c d ≠ 0 → charEquivB k (a + b) α =
            orthWeightsB (a + b) c - orthWeightsB (a + b) d := by
      intro hD hsp
      obtain ⟨x, y, hxy, hxy', hwt⟩ := exists_long' hD
      have hsame : SameBlk a b x y := by
        by_contra hs
        have hn := not_blkSuppD_of_not_same a b hs
        rw [hwt] at hn
        rcases hsp with h | h
        · exact hn.1 h
        · exact hn.2 h
      have hwtB : charEquivB k (a + b) α =
          orthWeightsB (a + b) (some x) - orthWeightsB (a + b) (some y) := hwt.symm
      refine ⟨rootBl x y, some x, some y, ?_, ?_, ?_⟩
      · have := inLieOf_curve_identity (isCurveIn_blockB_rootBl (k := k) a b hxy hsame)
        rw [polyCurve_deriv] at this
        exact this
      · have hn : ¬ (y.swap = x ∧ x.swap = y) := fun h => hxy' h.1.symm
        simp [rootBl, hn]
      · intro c d h
        simp only [rootBl, Matrix.sub_apply, Matrix.single_apply] at h
        by_cases h1 : some x = c ∧ some y = d
        · obtain ⟨rfl, rfl⟩ := h1; exact hwtB
        · by_cases h2 : some y.swap = c ∧ some x.swap = d
          · obtain ⟨rfl, rfl⟩ := h2
            rw [hwtB]
            simp only [orthWeightsB_some, orthWeightsD_swap]
            ring
          · simp [h1, h2] at h
    have hshortP : IsShort (charEquivB k (a + b) α) → BlkSupp2 a b (charEquivB k (a + b) α) →
        ∃ (M : Matrix (Option (Fin (a + b) ⊕ Fin (a + b)))
          (Option (Fin (a + b) ⊕ Fin (a + b))) k) (i j : Option (Fin (a + b) ⊕ Fin (a + b))),
          InLieOf (blockIdealB a b k) M ∧ M i j ≠ 0 ∧
          ∀ c d, M c d ≠ 0 → charEquivB k (a + b) α =
            orthWeightsB (a + b) c - orthWeightsB (a + b) d := by
      rintro ⟨i, s, hs, hv⟩ hsp
      have hc : orthWeightsD (a + b) (signIdx s i) = charEquivB k (a + b) α := by
        rw [orthWeightsD_signIdx hs, hv]
      have hi : ¬ InFirstBlock a b (signIdx s i) := by
        unfold InFirstBlock
        rw [spIdx_signIdx]
        intro hlt
        have := hsp i hlt
        rw [hv] at this
        rcases hs with rfl | rfl <;> simp [eps] at this
      refine ⟨rootBsN (signIdx s i), none, some (signIdx s i).swap, ?_, ?_, ?_⟩
      · have := inLieOf_curve_identity (isCurveIn_blockB_rootBs (k := k) a b hi)
        rw [polyCurve_deriv] at this
        exact this
      · simp [rootBsN]
      · intro c1 d1 h
        simp only [rootBsN, Matrix.sub_apply, Matrix.single_apply] at h
        by_cases h1 : none = c1 ∧ some (signIdx s i).swap = d1
        · obtain ⟨rfl, rfl⟩ := h1
          rw [← hc]; simp [orthWeightsB, orthWeightsD_swap]
        · by_cases h2 : some (signIdx s i) = c1 ∧ none = d1
          · obtain ⟨rfl, rfl⟩ := h2
            rw [← hc]; simp [orthWeightsB]
          · simp [h1, h2] at h
    rcases hsupp with ⟨h1, hD⟩ | h2
    · exact hlongP hD (Or.inl h1)
    · rcases mem_PhiB.1 hPhi with hl | hs
      · exact hlongP (mem_PhiD.2 hl) (Or.inr h2)
      · exact hshortP hs h2

/-- **`Φ(V_1) ⊔ Φ(V_2)` is closed in `Φ_B(a+b)`**: the closedness hypothesis of
`ReductivePairOfClosedSubsystem` (cited, BMRT Lemma 3.9) for `H = (SO(V_1) × SO(V_2))°`. -/
theorem blockRootSetB_closed {α β : CharLattice k (torusIdealB k (a + b))}
    (hα : α ∈ blockRootSetB a b k) (hβ : β ∈ blockRootSetB a b k)
    (h : α + β ∈ rootSet (torusIdealB k (a + b))
      (isTorusIdeal_map_orthTorusB k (a + b)).isTorus) :
    α + β ∈ blockRootSetB a b k := by
  rw [mem_blockRootSetB_iff] at hα hβ ⊢
  rw [rootSet_qB_iff] at h
  rw [map_add] at h ⊢
  obtain ⟨hu, hu'⟩ := hα
  obtain ⟨hv, hv'⟩ := hβ
  refine ⟨h, ?_⟩
  rcases hu' with ⟨h1, hu1⟩ | h1 <;> rcases hv' with ⟨h2, hv1⟩ | h2
  · exact Or.inl ⟨fun i hi => by simp [h1 i hi, h2 i hi],
      add_mem_PhiD_of_mem_PhiB hu1 hv1 h⟩
  · exact absurd h (add_not_mem_PhiB_of_blocks a b hu1 hv h1 h2)
  · have := add_not_mem_PhiB_of_blocks a b hv1 hu h2 h1
    rw [add_comm (charEquivB k (a + b) β) (charEquivB k (a + b) α)] at this
    exact absurd h this
  · exact Or.inr fun i hi => by simp [h1 i hi, h2 i hi]

/-- `I_H ≤ I_T` in `A = k[SO_{2(a+b)+1}]` (`T ⊆ H`). -/
theorem blockIdealBA_le_torusIdealB : blockIdealBA a b k ≤ torusIdealB k (a + b) :=
  Ideal.map_mono (blockIdealB_le_wtTorusIdeal a b)

end MainRoots

end Orth
end GroupScheme
end AlgebraicGeometry
