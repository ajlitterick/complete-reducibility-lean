import AlgGroups.Structure.Classical.BlockSubgroups
import AlgGroups.Structure.Classical.OrthogonalRoots

/-!
# Block subsystem subgroups of `SO_{2(a+b)}`: `H = (SO(V_1) × SO(V_2))° ⊆ G = SO_{2(a+b)}`

The orthogonal analogue of `BlockSubgroups.lean`, for `q_D` on `V = k^{N ⊕ N}`, `N = Fin (a+b)`,
with the blocks `V_1` (basis vectors `e_c`, `spIdx c < a`) and `V_2` (the rest) of the `Sp` file;
`V = V_1 ⊥ V_2` and `q_D` restricts to `q_D` on each. Every characteristic.

* `blockD a b k`: the points of `O(q_D)` preserving both blocks (block-diagonal);
  `mem_blockD_iff`.
* `blockIdealD a b k`: the Hopf ideal of `H = (blockD)°`; `soD ≤ blockIdealD ≤ I(T)`.
* `mem_blockRootSetD_iff`: `α` lies in the roots of `H` iff `charEquivD α ∈ Φ_D(a+b)` has support
  inside one block (a root of `Φ(V_1)` or of `Φ(V_2)`).
* `blockRootSetD_closed`: this set is closed under addition inside `Φ_D(a+b)`.

For `a = 4`, `b = 2`: `H = D₄ A₁ A₁ ⊆ D₆` (`SO_4` has roots `±ε₅ ± ε₆`).
-/

open Polynomial
open scoped Matrix

universe u

namespace AlgebraicGeometry
namespace GroupScheme
namespace Orth

open ClassicalForms ClassicalRoots

section Defs

variable (a b : ℕ) (k : Type u) [Field k]

/-- The block-diagonal orthogonal group `O(V_1) × O(V_2) ⊆ O(V)` at the level of points. -/
noncomputable def blockD : Subgroup (Matrix.GeneralLinearGroup (Fin (a + b) ⊕ Fin (a + b)) k) :=
  oGroup k (Fin (a + b) ⊕ Fin (a + b)) (qD (Fin (a + b)) k) ⊓
    ⨅ s : kˣ, Subgroup.centralizer {blkScalar a b k s}

variable {k}

lemma mem_blockD_iff [IsAlgClosed k]
    (g : Matrix.GeneralLinearGroup (Fin (a + b) ⊕ Fin (a + b)) k) :
    g ∈ blockD a b k ↔
      g ∈ oGroup k (Fin (a + b) ⊕ Fin (a + b)) (qD (Fin (a + b)) k) ∧
      ∀ c d, ¬ SameBlk a b c d → (g : Matrix _ _ k) c d = 0 := by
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
  unfold blockD
  rw [Subgroup.mem_inf, Subgroup.mem_iInf]
  simp only [key]
  refine and_congr_right fun _ => ⟨fun h c d hcd => ?_, fun h s c d => ?_⟩
  · obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset k)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    have h1 := h (Units.mk0 s hs.1) c d
    have e : ∀ x : Fin (a + b) ⊕ Fin (a + b), blkD a b k ((Units.mk0 s hs.1 : kˣ) : k) x =
        if InBlk1 a b x then s else 1 := fun x => rfl
    rw [e, e] at h1
    by_cases hc : InBlk1 a b c
    · have hd : ¬ InBlk1 a b d := fun hd => hcd ⟨fun _ => hd, fun _ => hc⟩
      simp only [hd, hc, ite_false, ite_true] at h1
      have : (g : Matrix _ _ k) c d * (1 - s) = 0 := by linear_combination h1
      rcases mul_eq_zero.1 this with h2 | h2
      · exact h2
      · exact absurd (sub_eq_zero.1 h2).symm hs.2
    · have hd : InBlk1 a b d := by
        by_contra hd; exact hcd ⟨fun h => absurd h hc, fun h => absurd h hd⟩
      simp only [hd, hc, ite_false, ite_true] at h1
      have : (g : Matrix _ _ k) c d * (s - 1) = 0 := by linear_combination h1
      rcases mul_eq_zero.1 this with h2 | h2
      · exact h2
      · exact absurd (sub_eq_zero.1 h2) hs.2
  · by_cases hcd : SameBlk a b c d
    · rw [blkD_eq_of_same a b hcd (s : k)]; ring
    · rw [h c d hcd]; simp

end Defs

section Ideals

variable (a b : ℕ) (k : Type u) [Field k] [IsAlgClosed k]

/-- The Hopf ideal of `H = (O(V_1) × O(V_2))°`, the identity component of the block-diagonal
points, as an ideal of `GLHopf k (N ⊕ N)`. -/
noncomputable def blockIdealD : Ideal (GLHopf k (Fin (a + b) ⊕ Fin (a + b))) :=
  matrixIdentityIdeal k (Fin (a + b) ⊕ Fin (a + b)) (blockD a b k)

instance isHopfIdeal_blockIdealD : (blockIdealD a b k).IsHopfIdeal k :=
  isHopfIdeal_matrixIdentityIdeal k _ _

instance isPrime_blockIdealD : (blockIdealD a b k).IsPrime := by
  unfold blockIdealD matrixIdentityIdeal
  exact RingHom.ker_isPrime _

instance isDomain_quotient_blockIdealD :
    IsDomain (GLHopf k (Fin (a + b) ⊕ Fin (a + b)) ⧸ blockIdealD a b k) :=
  Ideal.Quotient.isDomain _

variable {k}

/-- Off-block matrix entries vanish on `H`. -/
lemma glX_mem_matrixGroupIdeal_blockD {c d : Fin (a + b) ⊕ Fin (a + b)} (h : ¬ SameBlk a b c d) :
    glX k (Fin (a + b) ⊕ Fin (a + b)) c d ∈
      matrixGroupIdeal k (Fin (a + b) ⊕ Fin (a + b)) (blockD a b k) := by
  rw [matrixGroupIdeal, mem_vanishingIdeal_iff]
  intro p hp
  obtain ⟨g, hg, hp⟩ := hp
  subst hp
  have h1 : ((GLHopf.pointsEquiv k k _ ((GLHopf.pointsEquiv k k (Fin (a + b) ⊕ Fin (a + b))).symm g) :
      Matrix.GeneralLinearGroup _ k) : Matrix _ _ k) c d =
      ((GLHopf.pointsEquiv k k (Fin (a + b) ⊕ Fin (a + b))).symm g).ofConv (glX k _ c d) := rfl
  rw [MulEquiv.apply_symm_apply] at h1
  exact h1.symm.trans (((mem_blockD_iff a b g).1 hg).2 c d h)

lemma matrixGroupIdeal_o_le_blockD :
    matrixGroupIdeal k (Fin (a + b) ⊕ Fin (a + b))
        (oGroup k (Fin (a + b) ⊕ Fin (a + b)) (qD (Fin (a + b)) k)) ≤
      matrixGroupIdeal k (Fin (a + b) ⊕ Fin (a + b)) (blockD a b k) := by
  intro f hf
  rw [matrixGroupIdeal, mem_vanishingIdeal_iff]
  intro p hp
  obtain ⟨g, hg, hp⟩ := hp
  subst hp
  exact (mem_vanishingIdeal_iff k _ _ f).1 hf _ ⟨g, ((mem_blockD_iff a b g).1 hg).1, rfl⟩

/-- `T ⊆ H`, vanishing-ideal form: `I(block-diagonal points) ≤ I(T)`. -/
theorem matrixGroupIdeal_blockD_le_wtTorusIdeal :
    matrixGroupIdeal k (Fin (a + b) ⊕ Fin (a + b)) (blockD a b k) ≤
      wtTorusIdeal.{u} k (orthWeightsD (a + b)) := by
  intro f hf
  by_contra hne
  have hne' : wtBialgHom.{u} k (orthWeightsD (a + b)) f ≠ 0 := fun h =>
    hne ((mem_wtTorusIdeal k (orthWeightsD (a + b)) f).2 h)
  obtain ⟨φ, hφ⟩ := exists_algHom_ne_zero_of_isReduced (k := k) hne'
  let ψ : GLHopf k (Fin (a + b) ⊕ Fin (a + b)) →ₐ[k] k :=
    φ.comp (wtBialgHom.{u} k (orthWeightsD (a + b))).toAlgHom
  let g := GLHopf.pointsEquiv k k (Fin (a + b) ⊕ Fin (a + b)) (WithConv.toConv ψ)
  have hent : ∀ c d, ((g : Matrix.GeneralLinearGroup _ k) : Matrix _ _ k) c d =
      φ (if c = d then AddMonoidAlgebra.single (wtVec.{u} (orthWeightsD (a + b)) c) (1 : k)
        else 0) :=
    fun c d => by
      rw [pointsEquiv_apply_entry]
      change φ (wtBialgHom.{u} k (orthWeightsD (a + b)) (glX k _ c d)) = _
      rw [wtBialgHom_glX']
  have hoff : ∀ c d : Fin (a + b) ⊕ Fin (a + b), c ≠ d →
      ((g : Matrix.GeneralLinearGroup _ k) : Matrix _ _ k) c d = 0 :=
    fun c d hcd => by rw [hent, if_neg hcd, map_zero]
  have ho : g ∈ oGroup k (Fin (a + b) ⊕ Fin (a + b)) (qD (Fin (a + b)) k) := by
    refine mem_oGroup_qD_of_diagonal g hoff (fun i => ?_)
    rw [hent, hent, if_pos rfl, if_pos rfl, ← map_mul, AddMonoidAlgebra.single_mul_single]
    have h0 : wtVec.{u} (orthWeightsD (a + b)) (Sum.inl i) +
        wtVec.{u} (orthWeightsD (a + b)) (Sum.inr i) = 0 := by
      apply ULift.ext
      simp [wtVec]
    rw [h0, mul_one, ← AddMonoidAlgebra.one_def, map_one]
  have hg : g ∈ blockD a b k := by
    rw [mem_blockD_iff]
    refine ⟨ho, fun c d hcd => ?_⟩
    exact hoff c d (fun h => hcd (by subst h; exact Iff.rfl))
  have hmem : WithConv.toConv ψ ∈ matrixPoints k (Fin (a + b) ⊕ Fin (a + b)) (blockD a b k) :=
    ⟨g, hg, by simp [g]⟩
  have h1 := (mem_vanishingIdeal_iff k _ _ f).1 hf _ hmem
  exact hφ h1

/-- `T ⊆ H`: the diagonal torus lies in `H`. -/
theorem blockIdealD_le_wtTorusIdeal :
    blockIdealD a b k ≤ wtTorusIdeal.{u} k (orthWeightsD (a + b)) :=
  matrixIdentityIdeal_le_ker_of_bialgHom (blockD a b k)
    (wtBialgHom.{u} k (orthWeightsD (a + b))) (matrixGroupIdeal_blockD_le_wtTorusIdeal a b)

/-- `H ⊆ G`: `I(SO) ≤ I(H)`. -/
theorem soD_le_blockIdealD : soD k (a + b) ≤ blockIdealD a b k := by
  have h := matrixIdentityIdeal_le_ker_of_bialgHom
    (oGroup k (Fin (a + b) ⊕ Fin (a + b)) (qD (Fin (a + b)) k))
    (Bialgebra.Quotient.mkBialgHom (R := k) (blockIdealD a b k)) (fun f hf => by
      have h1 := matrixGroupIdeal_o_le_blockD a b (k := k) hf
      have h2 := matrixGroupIdeal_le_matrixIdentityIdeal k _ _ h1
      exact Ideal.Quotient.eq_zero_iff_mem.2 h2)
  intro x hx
  exact Ideal.Quotient.eq_zero_iff_mem.1 (h hx)

end Ideals

section Combinatorics

variable (a b : ℕ)

lemma orthWeightsD_eq_spWeights (n : ℕ) : orthWeightsD n = spWeights n := rfl

/-- Every root of `D_n` has `ℓ¹`-norm `2`. -/
lemma sum_abs_of_mem_PhiD {n : ℕ} {v : Fin n → ℤ} (hv : v ∈ PhiD n) : ∑ i, |v i| = 2 := by
  classical
  rw [mem_PhiD] at hv
  obtain ⟨i, j, hij, s, t, hs, ht, rfl⟩ := hv
  have : ∀ m, |(s • eps i + t • eps j) m| =
      (if m = i then 1 else 0) + (if m = j then 1 else 0) := by
    intro m
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
      by_cases hmi : m = i <;> by_cases hmj : m = j <;>
      first
        | (exfalso; exact hij (hmi.symm.trans hmj))
        | simp [eps, Pi.single_apply, hmi, hmj, hij, hij.symm]
  simp only [this]
  rw [Finset.sum_add_distrib]
  simp

/-- The sum of a root supported in `V_1` and a root supported in `V_2` is not a root of `D`. -/
lemma add_not_mem_PhiD_of_blocks {u v : Fin (a + b) → ℤ} (hu : u ∈ PhiD (a + b))
    (hv : v ∈ PhiD (a + b)) (h1 : BlkSupp1 a b u) (h2 : BlkSupp2 a b v) :
    u + v ∉ PhiD (a + b) := by
  intro h
  have e : ∀ m, |(u + v) m| = |u m| + |v m| := by
    intro m
    by_cases hm : m.val < a
    · simp [h2 m hm]
    · simp [h1 m (not_lt.1 hm)]
  have := sum_abs_of_mem_PhiD h
  simp only [e, Finset.sum_add_distrib, sum_abs_of_mem_PhiD hu, sum_abs_of_mem_PhiD hv] at this
  omega

lemma blkSuppD_of_same {c d : Fin (a + b) ⊕ Fin (a + b)} (h : SameBlk a b c d) :
    (InBlk1 a b c → BlkSupp1 a b (orthWeightsD (a + b) c - orthWeightsD (a + b) d)) ∧
    (¬ InBlk1 a b c → BlkSupp2 a b (orthWeightsD (a + b) c - orthWeightsD (a + b) d)) :=
  blkSupp_of_same a b h

lemma not_blkSuppD_of_not_same {c d : Fin (a + b) ⊕ Fin (a + b)} (h : ¬ SameBlk a b c d) :
    ¬ BlkSupp1 a b (orthWeightsD (a + b) c - orthWeightsD (a + b) d) ∧
    ¬ BlkSupp2 a b (orthWeightsD (a + b) c - orthWeightsD (a + b) d) :=
  not_blkSupp_of_not_same a b h

lemma spIdx_swap (c : Fin (a + b) ⊕ Fin (a + b)) : spIdx a b c.swap = spIdx a b c := by
  rcases c with i | i <;> rfl

lemma sameBlk_swap_swap {c d : Fin (a + b) ⊕ Fin (a + b)} (h : SameBlk a b c d) :
    SameBlk a b d.swap c.swap := by
  unfold SameBlk InBlk1 at h ⊢
  rw [spIdx_swap, spIdx_swap]
  exact h.symm

end Combinatorics

section RootSet

variable (a b : ℕ) (k : Type u) [Field k] [IsAlgClosed k]

/-- The ideal of `H` in `A = k[SO_{2(a+b)}]`. -/
noncomputable abbrev blockIdealDA :
    Ideal (GLHopf k (Fin (a + b) ⊕ Fin (a + b)) ⧸ soD k (a + b)) :=
  (blockIdealD a b k).map (Ideal.Quotient.mk (soD k (a + b)))

/-- The roots of `H` in the sense of `subgroupRootSet`: `α ≠ 0` and the `α`-weight space of
`Lie G` meets `Lie H`. -/
def blockRootSetD : Set (CharLattice k (torusIdealD k (a + b))) :=
  {α | α ≠ 0 ∧ pdWeightSpace (torusIdealD k (a + b))
      (isTorusIdeal_map_orthTorusD k (a + b)).isTorus α ⊓
        pointDerivationKill (k := k) (blockIdealDA a b k) ≠ ⊥}

end RootSet

section MainRoots

variable (a b : ℕ) {k : Type u} [Field k] [IsAlgClosed k]

lemma charEquivD_eq_iff {n : ℕ} (α : CharLattice k (torusIdealD k n)) (i j : Fin n ⊕ Fin n) :
    α = wtChi (closure_orthWeightsD n) (soD k n) (soIdeal_qD_le_wtTorusIdeal k n) i -
        wtChi (closure_orthWeightsD n) (soD k n) (soIdeal_qD_le_wtTorusIdeal k n) j ↔
      charEquivD k n α = orthWeightsD n i - orthWeightsD n j := by
  have hw := closure_orthWeightsD n
  have hJ := soIdeal_qD_le_wtTorusIdeal k n
  have key : α = wtChi hw (soD k n) hJ i - wtChi hw (soD k n) hJ j ↔
      wtPsi hw (soD k n) hJ α =
        wtVec.{u} (orthWeightsD n) i - wtVec.{u} (orthWeightsD n) j := by
    rw [← wtPsi_wtChi hw (soD k n) hJ i, ← wtPsi_wtChi hw (soD k n) hJ j, ← map_sub]
    exact ⟨fun h => by rw [h], fun h => (wtPsi hw (soD k n) hJ).injective h⟩
  rw [key]
  exact ⟨fun h => congrArg ULift.down h, fun h => ULift.ext h⟩

/-- **Roots of `H = (SO(V_1) × SO(V_2))°` inside `G = SO(V)`.** A character `α` of `T` lies in
`blockRootSetD` iff it is a root of `D_{a+b}` supported in one of the two blocks. -/
theorem mem_blockRootSetD_iff (α : CharLattice k (torusIdealD k (a + b))) :
    α ∈ blockRootSetD a b k ↔
      charEquivD k (a + b) α ∈ PhiD (a + b) ∧
        (BlkSupp1 a b (charEquivD k (a + b) α) ∨ BlkSupp2 a b (charEquivD k (a + b) α)) := by
  classical
  have hw := closure_orthWeightsD (a + b)
  have hJ := soIdeal_qD_le_wtTorusIdeal k (a + b)
  constructor
  · rintro ⟨hα0, hne⟩
    have hroot : α ∈ rootSet (torusIdealD k (a + b)) (isTorusIdeal_map_orthTorusD k (a + b)).isTorus :=
      ⟨hα0, fun h => hne (by rw [h]; exact bot_inf_eq _)⟩
    have hPhi := (rootSet_qD_iff α).1 hroot
    obtain ⟨D, hD, hD0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨hDw, hDk⟩ := Submodule.mem_inf.1 hD
    have hk : ∀ x ∈ blockIdealDA a b k, D x = 0 := hDk
    have hex : ∃ i j, D (Ideal.Quotient.mk (soD k (a + b))
        (glX k (Fin (a + b) ⊕ Fin (a + b)) i j)) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hD0 (pointDerivation_quot_eq_zero (soD k (a + b)) D hcon)
    obtain ⟨i, j, hij⟩ := hex
    have hpr := (mem_pdWeightSpace_iff _ _ α D).1 hDw
    have h2 : D (Ideal.Quotient.mk (soD k (a + b))
          (glX k (Fin (a + b) ⊕ Fin (a + b)) i j)) =
        if α = wtChi hw (soD k (a + b)) hJ i - wtChi hw (soD k (a + b)) hJ j then
          D (Ideal.Quotient.mk (soD k (a + b))
            (glX k (Fin (a + b) ⊕ Fin (a + b)) i j)) else 0 :=
      (congrArg (fun E : PointDerivation k _ => E (Ideal.Quotient.mk (soD k (a + b))
          (glX k (Fin (a + b) ⊕ Fin (a + b)) i j))) hpr).symm.trans
        (torusWeightProj_wt_glX hw (soD k (a + b)) hJ α D i j)
    have hcond : α = wtChi hw (soD k (a + b)) hJ i - wtChi hw (soD k (a + b)) hJ j := by
      by_contra hc
      rw [if_neg hc] at h2
      exact hij h2
    have hψ := (charEquivD_eq_iff α i j).1 hcond
    have hsame : SameBlk a b i j := by
      by_contra hs
      exact hij (hk _ (Ideal.mem_map_of_mem _
        (matrixGroupIdeal_le_matrixIdentityIdeal k _ _ (glX_mem_matrixGroupIdeal_blockD a b hs))))
    refine ⟨hPhi, ?_⟩
    rw [hψ]
    by_cases hi : InBlk1 a b i
    · exact Or.inl ((blkSuppD_of_same a b hsame).1 hi)
    · exact Or.inr ((blkSuppD_of_same a b hsame).2 hi)
  · rintro ⟨hPhi, hsupp⟩
    have hα0 : α ≠ 0 := fun h => ne_zero_of_mem_PhiD hPhi (by rw [h]; exact map_zero _)
    refine ⟨hα0, ?_⟩
    obtain ⟨x, y, hxy, hxy', hwt⟩ := exists_long' hPhi
    have hsame : SameBlk a b x y := by
      by_contra hs
      have hn := not_blkSuppD_of_not_same a b hs
      rw [hwt] at hn
      rcases hsupp with h | h
      · exact hn.1 h
      · exact hn.2 h
    -- the root curve lies in the block group
    have hcurve : IsCurveIn (blockD a b k) (polyCurve (rootD x y)
        (0 : Matrix (Fin (a + b) ⊕ Fin (a + b)) (Fin (a + b) ⊕ Fin (a + b)) k)) := by
      have hO := isCurveIn_oGroup_rootD (k := k) (l := Fin (a + b)) hxy
      refine ⟨hO.at_zero, fun t => ?_⟩
      obtain ⟨g, hg, hge⟩ := hO.mem t
      refine ⟨g, (mem_blockD_iff a b g).2 ⟨hg, fun c d hcd => ?_⟩, hge⟩
      rw [hge, polyCurve_map]
      have hc : c ≠ d := fun h => hcd (by subst h; exact Iff.rfl)
      have hr : (rootD x y : Matrix _ _ k) c d = 0 := by
        simp only [rootD, Matrix.sub_apply, Matrix.single_apply]
        rw [if_neg, if_neg]
        · simp
        · rintro ⟨rfl, rfl⟩; exact hcd (sameBlk_swap_swap a b hsame)
        · rintro ⟨rfl, rfl⟩; exact hcd hsame
      simp [Matrix.one_apply, hc, hr]
    have hLH : InLieOf (blockIdealD a b k) (rootD x y) := by
      have := inLieOf_curve_identity hcurve
      rw [polyCurve_deriv] at this
      exact this
    have hLG : InLieOf (soD k (a + b)) (rootD x y) := fun f hf =>
      hLH f (soD_le_blockIdealD a b hf)
    let D : PointDerivation k (GLHopf k (Fin (a + b) ⊕ Fin (a + b)) ⧸ soD k (a + b)) :=
      (pointDerivationQuotEquiv (k := k) (soD k (a + b))).symm
        ⟨PointDerivation.glOfMatrix (rootD x y), hLG⟩
    have hDmk : ∀ f, D (Ideal.Quotient.mk (soD k (a + b)) f) =
        PointDerivation.glOfMatrix (rootD x y) f := fun f => rfl
    have hDX : ∀ i j, D (Ideal.Quotient.mk (soD k (a + b))
        (glX k (Fin (a + b) ⊕ Fin (a + b)) i j)) = rootD x y i j := fun i j => by
      rw [hDmk]
      exact congrFun (congrFun (PointDerivation.glToMatrix_glOfMatrix (rootD x y)) i) j
    have hDk : D ∈ pointDerivationKill (k := k) (blockIdealDA a b k) := by
      intro y' hy
      obtain ⟨x', hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hy
      rw [hDmk]
      exact hLH x' hx
    have hDw : D ∈ pdWeightSpace (torusIdealD k (a + b))
        (isTorusIdeal_map_orthTorusD k (a + b)).isTorus α := by
      rw [mem_pdWeightSpace_iff]
      apply pointDerivation_quot_ext (soD k (a + b))
      intro i j
      refine (torusWeightProj_wt_glX hw (soD k (a + b)) hJ α D i j).trans ?_
      split_ifs with hc
      · rfl
      · rw [hDX]
        by_contra hne
        apply hc
        rw [charEquivD_eq_iff]
        simp only [rootD, Matrix.sub_apply, Matrix.single_apply] at hne
        by_cases h1 : x = i ∧ y = j
        · obtain ⟨rfl, rfl⟩ := h1; exact hwt.symm
        · by_cases h2 : y.swap = i ∧ x.swap = j
          · obtain ⟨rfl, rfl⟩ := h2
            rw [← hwt, orthWeightsD_swap, orthWeightsD_swap]; ring
          · simp [h1, h2] at hne
    refine Submodule.ne_bot_iff _ |>.2 ⟨D, Submodule.mem_inf.2 ⟨hDw, hDk⟩, ?_⟩
    intro hD0
    have := hDX x y
    rw [hD0] at this
    have h1 : (rootD x y : Matrix _ _ k) x y = 1 := by
      have hn : ¬ (y.swap = x ∧ x.swap = y) := fun h => hxy' h.1.symm
      simp [rootD, Matrix.single_apply, hn]
    rw [h1] at this
    exact zero_ne_one this

/-- **`Φ(V_1) ⊔ Φ(V_2)` is closed in `Φ_D(a+b)`**: the closedness hypothesis of
`ReductivePairOfClosedSubsystem` (cited, BMRT Lemma 3.9) for `H = (SO(V_1) × SO(V_2))°`. -/
theorem blockRootSetD_closed {α β : CharLattice k (torusIdealD k (a + b))}
    (hα : α ∈ blockRootSetD a b k) (hβ : β ∈ blockRootSetD a b k)
    (h : α + β ∈ rootSet (torusIdealD k (a + b))
      (isTorusIdeal_map_orthTorusD k (a + b)).isTorus) :
    α + β ∈ blockRootSetD a b k := by
  rw [mem_blockRootSetD_iff] at hα hβ ⊢
  rw [rootSet_qD_iff] at h
  rw [map_add] at h ⊢
  obtain ⟨hu, hu'⟩ := hα
  obtain ⟨hv, hv'⟩ := hβ
  refine ⟨h, ?_⟩
  rcases hu' with h1 | h1 <;> rcases hv' with h2 | h2
  · exact Or.inl fun i hi => by simp [h1 i hi, h2 i hi]
  · exact absurd h (add_not_mem_PhiD_of_blocks a b hu hv h1 h2)
  · have := add_not_mem_PhiD_of_blocks a b hv hu h2 h1
    rw [add_comm (charEquivD k (a + b) β) (charEquivD k (a + b) α)] at this
    exact absurd h this
  · exact Or.inr fun i hi => by simp [h1 i hi, h2 i hi]

/-- `I_H ≤ I_T` in `A = k[SO_{2(a+b)}]` (`T ⊆ H`). -/
theorem blockIdealDA_le_torusIdealD : blockIdealDA a b k ≤ torusIdealD k (a + b) :=
  Ideal.map_mono (blockIdealD_le_wtTorusIdeal a b)

end MainRoots

end Orth
end GroupScheme
end AlgebraicGeometry
