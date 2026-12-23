/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.Weights.TopWeight
import AlgGroups.Structure.RootSubgroups.CommutatorUnit
import AlgGroups.Structure.Lie.TwoRootFixed

/-!
# Groups whose Weyl group contains `-1`

Let `G = Spec A` be connected reductive with maximal torus `T = Spec (A ⧸ I)`, and let `n ∈ N_G(T)(k)` act as `-1` on the characters of `T`.
Then `n ^ 2 ∈ T(k)`, every root takes the value `1` at `n ^ 2`, so `n ^ 2` is central, and `n ^ 4 = 1`.

* `sq_mem_of_neg`, `torusVal_sq_root`, `sq_central`, `torusVal_sq_mul_self`: these facts.
* `sq_eq_sq_of_neg`: `n ^ 2` does not depend on `n`.
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)

/-- `n ∈ N_G(T)(k)` acts as `-1` on the characters of `T`. -/
def ActsAsNeg (n : normaliserPoints k I) : Prop := ∀ μ : CharLattice k I, (QuotientGroup.mk n : WeylGroup k I) • μ = -μ

include hT in
omit [Algebra.FiniteType k A] [IsDomain A] [IsDomain (A ⧸ I)] in
/-- A point of `T` is determined by the values of the characters. -/
theorem torusPts_ext {s t : torusPts (k := k) I} (h : ∀ μ, torusVal μ s = torusVal μ t) : s = t := by
  refine Subtype.ext (WithConv.ofConv_injective (AlgHom.ext fun F => ?_))
  have h1 := ofConv_eq_sum_torusVal hT.isTorus F s
  have h2 := ofConv_eq_sum_torusVal hT.isTorus F t
  simp only [h] at h1
  exact h1.trans h2.symm

omit [Algebra.FiniteType k A] [IsDomain A] [IsDomain (A ⧸ I)] in
theorem torusVal_neg (μ : CharLattice k I) (t : torusPts (k := k) I) : torusVal (-μ) t = (torusVal μ t)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← torusVal_add, neg_add_cancel, torusVal_apply, ofAdd_zero, map_one]

omit [IsDomain A] in
/-- Conjugation by `n` inverts `T`. -/
theorem conj_mem_torusPts (n : normaliserPoints k I) (t : torusPts (k := k) I) : n.1⁻¹ * t.1 * n.1 ∈ torusPts (k := k) I :=
  (mem_killSubgroup_iff I _).2 ((mem_normaliserPoints_iff I n.1).1 n.2 t.1 (kills_torusPts t)).2

theorem torusVal_conj {n : normaliserPoints k I} (hn : ActsAsNeg n) (μ : CharLattice k I) (t : torusPts (k := k) I) :
    torusVal μ ⟨_, conj_mem_torusPts n t⟩ = (torusVal μ t)⁻¹ := by
  rw [← torusVal_neg, torusVal_apply, torusVal_apply, ← hn μ]
  exact (torusPtChar_weyl_smul n μ t.1 (kills_torusPts t) (kills_torusPts ⟨_, conj_mem_torusPts n t⟩)).symm

include hT in
theorem conj_mul_self {n : normaliserPoints k I} (hn : ActsAsNeg n) (t : torusPts (k := k) I) : n.1⁻¹ * t.1 * n.1 * t.1 = 1 := by
  have h : (⟨_, conj_mem_torusPts n t⟩ : torusPts (k := k) I) * t = 1 := torusPts_ext hT fun μ => by
    rw [map_mul, torusVal_conj hn, inv_mul_cancel₀ (torusVal_ne_zero μ t), map_one]
  exact congrArg Subtype.val h

include hred hT in
theorem sq_mem_of_neg {n : normaliserPoints k I} (hn : ActsAsNeg n) : n.1 * n.1 ∈ torusPts (k := k) I := by
  change _ ∈ killSubgroup (k := k) I
  rw [← centraliserPoints_eq_killSubgroup_of_isReductive I hred hT, mem_centraliserPoints_iff]
  intro t ht
  let t' : torusPts (k := k) I := ⟨t, (mem_killSubgroup_iff I t).2 ht⟩
  let s : torusPts (k := k) I := ⟨_, conj_mem_torusPts n t'⟩
  have h1 : n.1⁻¹ * t * n.1 * t = 1 := conj_mul_self hT hn t'
  have h2 : n.1⁻¹ * (n.1⁻¹ * t * n.1) * n.1 * (n.1⁻¹ * t * n.1) = 1 := conj_mul_self hT hn s
  have h3 : n.1⁻¹ * (n.1⁻¹ * t * n.1) * n.1 = t := by
    rw [eq_inv_of_mul_eq_one_left h2, eq_inv_of_mul_eq_one_left h1, inv_inv]
  have h4 : t * (n.1 * n.1) = n.1 * n.1 * t := by
    conv_rhs => rw [← h3]
    group
  rw [← h4, mul_inv_cancel_right]

include hT in
/-- The element `n ^ 2` does not depend on `n`. -/
theorem sq_eq_sq_of_neg {n n' : normaliserPoints k I} (hn : ActsAsNeg n) (hn' : ActsAsNeg n') (hred : IsReductive k (Spec[k] A)) :
    n'.1 * n'.1 = n.1 * n.1 := by
  -- `n' = n t` with `t ∈ T(k)`
  have ht : n.1⁻¹ * n'.1 ∈ killSubgroup (k := k) I := by
    rw [← centraliserPoints_eq_killSubgroup_of_isReductive I hred hT, mem_centraliserPoints_iff]
    intro t ht
    let t' : torusPts (k := k) I := ⟨t, (mem_killSubgroup_iff I t).2 ht⟩
    have h1 : n.1⁻¹ * t * n.1 * t = 1 := conj_mul_self hT hn t'
    have h2 : n'.1⁻¹ * t * n'.1 * t = 1 := conj_mul_self hT hn' t'
    have h3 : n'.1⁻¹ * t * n'.1 = n.1⁻¹ * t * n.1 := mul_right_cancel (h2.trans h1.symm)
    let s : torusPts (k := k) I := ⟨_, conj_mem_torusPts n t'⟩
    have hs : (n.1⁻¹ * t * n.1)⁻¹ = t := by rw [eq_inv_of_mul_eq_one_left h1, inv_inv]
    have h5 : n.1⁻¹ * (n.1⁻¹ * t * n.1) * n.1 = t := (eq_inv_of_mul_eq_one_left (conj_mul_self hT hn s)).trans hs
    have h6 : n'.1⁻¹ * (n.1⁻¹ * t * n.1) * n'.1 = t := (eq_inv_of_mul_eq_one_left (conj_mul_self hT hn' s)).trans hs
    have h7 : n.1 * t * n.1⁻¹ = n.1⁻¹ * t * n.1 := by
      calc n.1 * t * n.1⁻¹ = n.1 * (n.1⁻¹ * (n.1⁻¹ * t * n.1) * n.1) * n.1⁻¹ := by rw [h5]
        _ = _ := by group
    have h8 : n'.1 * t = n.1⁻¹ * t * n.1 * n'.1 := by
      calc n'.1 * t = n'.1 * (n'.1⁻¹ * (n.1⁻¹ * t * n.1) * n'.1) := by rw [h6]
        _ = _ := by group
    have h4 : t * (n.1⁻¹ * n'.1) = n.1⁻¹ * n'.1 * t := by
      rw [mul_assoc n.1⁻¹, h8, ← h7]; group
    rw [← h4, mul_inv_cancel_right]
  have h1 : n.1⁻¹ * (n.1⁻¹ * n'.1) * n.1 * (n.1⁻¹ * n'.1) = 1 := conj_mul_self hT hn ⟨_, ht⟩
  have h2 : n'.1 * n'.1 = n.1 * n.1 * (n.1⁻¹ * (n.1⁻¹ * n'.1) * n.1 * (n.1⁻¹ * n'.1)) := by group
  rw [h2, h1, mul_one]

include hred hT in
theorem torusVal_sq_mul_self {n : normaliserPoints k I} (hn : ActsAsNeg n) (μ : CharLattice k I) :
    torusVal μ ⟨_, sq_mem_of_neg hred hT hn⟩ * torusVal μ ⟨_, sq_mem_of_neg hred hT hn⟩ = 1 := by
  have h : n.1⁻¹ * (n.1 * n.1) * n.1 * (n.1 * n.1) = 1 := conj_mul_self hT hn ⟨_, sq_mem_of_neg hred hT hn⟩
  have h1 : (⟨_, sq_mem_of_neg hred hT hn⟩ : torusPts (k := k) I) * ⟨_, sq_mem_of_neg hred hT hn⟩ = 1 := Subtype.ext (by
    refine Eq.trans ?_ h
    change n.1 * n.1 * (n.1 * n.1) = _
    group)
  rw [← map_mul, h1, map_one]

/-- Every root takes the value `1` at `n ^ 2`. -/
theorem torusVal_sq_root {n : normaliserPoints k I} (hn : ActsAsNeg n) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) :
    torusVal α ⟨_, sq_mem_of_neg hred hT hn⟩ = 1 := by
  have hα' := neg_mem_rootSet I hred hT hα
  obtain ⟨c, hc, -, -, -, -, -, h⟩ := steinberg_calculus I hred hT hα
  obtain ⟨γ, hγ, hγα⟩ := exists_cocharLatticeOf_eq I hT.isTorus ((weylRootDatum I hred hT).coroot α)
  have hst := (h γ hγ hγα).2
  obtain ⟨d, hd, h1⟩ := exists_conj_rootPt_of_smul_eq I hred hT hα hα' n (hn α)
  obtain ⟨e, he, h2⟩ := exists_conj_rootPt_of_smul_eq I hred hT hα' hα n ((hn (-α)).trans (neg_neg α))
  have hγ2 : cocharLatticeOf I γ hγ α = 2 := by rw [hγα]; exact (weylRootDatum I hred hT).coroot_self hα
  -- the value of `α` at `n ^ 2` is `e * d`
  have hz : torusVal α ⟨_, sq_mem_of_neg hred hT hn⟩ = e * d := by
    have h3 := torusPt_mul_rootPt_mul_inv I hred hT hα (n.1 * n.1) (kills_torusPts ⟨_, sq_mem_of_neg hred hT hn⟩) 1
    have h4 : n.1 * n.1 * rootPt I hred hT hα 1 * (n.1 * n.1)⁻¹ = rootPt I hred hT hα (e * (d * 1)) := by
      rw [← h2, ← h1]; group
    have h5 := rootPt_injective I hred hT hα (h3.symm.trans h4)
    rw [mul_one, mul_one] at h5
    exact h5
  rw [hz]
  by_contra hne
  have := IsAlgClosed.instInfinite (K := k)
  have hed : e * d ≠ 0 := mul_ne_zero he hd
  obtain ⟨b, hb⟩ := (Set.toFinite ({0, -1, -(e * d)⁻¹} : Set k)).exists_notMem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hb
  obtain ⟨hb0, hb1, hb2⟩ := hb
  have hu : 1 + 1 * b ≠ 0 := fun h0 => hb1 (by linear_combination h0)
  have hu' : 1 + (-(e * c * b)) * (-(d / c)) ≠ 0 := fun h0 => hb2 (by
    have h3 : 1 + e * d * b = 0 := by rw [← h0]; field_simp
    rw [eq_neg_iff_add_eq_zero]
    refine mul_left_cancel₀ hed ?_
    rw [mul_zero, mul_add, mul_inv_cancel₀ hed, add_comm]; exact h3)
  have e1 := congrArg (fun g => (n.1 * g * n.1⁻¹)⁻¹) (hst 1 b hu)
  have e2 := hst (-(e * c * b)) (-(d / c)) hu'
  have hconj : ∀ x y : WithConv (A →ₐ[k] k), n.1 * (x * y) * n.1⁻¹ = (n.1 * x * n.1⁻¹) * (n.1 * y * n.1⁻¹) := fun x y => by group
  have hY : ∀ s, n.1 * steinY I hred hT hα c s * n.1⁻¹ = rootPt I hred hT hα (e * (c * s)) := fun s => h2 _
  -- conjugation by `n` inverts the torus
  have hinv : ∀ r : kˣ, (n.1 * cocharEval γ r * n.1⁻¹)⁻¹ = cocharEval γ r := fun r => by
    have h3 : n.1⁻¹ * cocharEval γ r * n.1 * cocharEval γ r = 1 := conj_mul_self hT hn ⟨_, (mem_killSubgroup_iff I _).2 (cocharEval_kills I γ hγ r)⟩
    have h4 : n.1 * cocharEval γ r * n.1⁻¹ = n.1⁻¹ * cocharEval γ r * n.1 := by
      have h5 := (mem_centraliserPoints_iff I _).1 (by
        rw [centraliserPoints_eq_killSubgroup_of_isReductive I hred hT]; exact sq_mem_of_neg hred hT hn) _ (cocharEval_kills I γ hγ r)
      have h6 : n.1 * n.1 * cocharEval γ r = cocharEval γ r * (n.1 * n.1) := by
        first
        | exact h5
        | exact h5.symm
        | exact mul_inv_eq_iff_eq_mul.1 h5
      calc n.1 * cocharEval γ r * n.1⁻¹ = n.1⁻¹ * (n.1 * n.1 * cocharEval γ r) * n.1⁻¹ := by group
        _ = n.1⁻¹ * cocharEval γ r * n.1 := by rw [h6]; group
    rw [h4, eq_inv_of_mul_eq_one_left h3, inv_inv]
  simp only [hconj, h1, hY, mul_inv_rev, hinv] at e1
  simp only [← rootPt_neg I hred hT] at e1
  have h6 : rootPt I hred hT hα' (-(d * 1)) = steinY I hred hT hα c (-(d / c)) := by
    change _ = rootPt I hred hT hα' _
    congr 1; field_simp
  have h7 : rootPt I hred hT hα (-(e * (c * b))) = rootPt I hred hT hα (-(e * c * b)) := by congr 1; ring
  rw [h6, h7, e2] at e1
  -- compare the components in `U_{-α}` modulo the parabolic subgroup
  let P := parSubgroup k k γ
  have hTP : ∀ r : kˣ, cocharEval γ r ∈ P := fun r => leviSubgroup_le_parSubgroup_kPoints γ (mem_leviSubgroup_cocharEval γ r)
  have hUP : ∀ s, rootPt I hred hT hα s ∈ P := fun s => rootPt_mem_parSubgroup_of_pos I hred hT hα hγ (by omega) s
  have h8 : ∀ s s' : k, ∀ x ∈ P, ∀ x' ∈ P, rootPt I hred hT hα' s * x = rootPt I hred hT hα' s' * x' → s = s' := fun s s' x hx x' hx' h => by
    have h9 : rootPt I hred hT hα' (-s' + s) = x' * x⁻¹ := by
      rw [rootPt_add, rootPt_neg]
      calc (rootPt I hred hT hα' s')⁻¹ * rootPt I hred hT hα' s = (rootPt I hred hT hα' s')⁻¹ * (rootPt I hred hT hα' s * x) * x⁻¹ := by group
        _ = x' * x⁻¹ := by rw [h]; group
    by_contra hss
    refine rootPt_notMem_parSubgroup_of_neg I hred hT hα' hγ (by rw [map_neg]; omega) (b := -s' + s) (fun h0 => hss (by linear_combination h0)) ?_
    rw [h9]; exact mul_mem hx' (inv_mem hx)
  have h10 := h8 _ _ _ (mul_mem (hTP _) (hUP _)) _ (mul_mem (hTP _) (hUP _)) (by simpa only [steinY, mul_assoc] using e1)
  refine hne ?_
  have hu2 : 1 + b ≠ 0 := by simpa using hu
  have hu3 : 1 + e * d * b ≠ 0 := fun h0 => hu' (by rw [← h0]; field_simp)
  have h11 : (1 + -(e * (c * b)) * -(d / c)) = 1 + e * d * b := by field_simp
  rw [h11, one_mul] at h10
  have h12 : d / (1 + e * d * b) = d / (1 + b) := by
    have h13 : c * (-(d / c) / (1 + e * d * b)) = -(d / (1 + e * d * b)) := by field_simp
    rw [h13, mul_one_div] at h10
    exact neg_injective h10
  rw [div_eq_div_iff hu3 hu2] at h12
  have h14 := mul_left_cancel₀ hd h12
  exact mul_right_cancel₀ hb0 (by linear_combination -h14)

include hred hT in
/-- `n ^ 2` is central. -/
theorem sq_central {n : normaliserPoints k I} (hn : ActsAsNeg n) (g : WithConv (A →ₐ[k] k)) : g * (n.1 * n.1) = n.1 * n.1 * g := by
  have hg : g ∈ Subgroup.closure ((killSubgroup (k := k) I : Set (WithConv (A →ₐ[k] k))) ∪ rootPtSet I hred hT) := by
    rw [closure_killSubgroup_union_rootPtSet_eq_top]; trivial
  have hz := sq_mem_of_neg hred hT hn
  suffices h : Subgroup.closure ((killSubgroup (k := k) I : Set (WithConv (A →ₐ[k] k))) ∪ rootPtSet I hred hT) ≤ Subgroup.centralizer {n.1 * n.1} from
    (Subgroup.mem_centralizer_iff.1 (h hg) _ rfl).symm
  rw [Subgroup.closure_le]
  rintro x (hx | ⟨α, hα, a, rfl⟩) <;> refine Subgroup.mem_centralizer_iff.2 fun z hz' => ?_ <;> rw [Set.mem_singleton_iff.1 hz']
  · have h5 := (mem_centraliserPoints_iff I _).1 (by
      rw [centraliserPoints_eq_killSubgroup_of_isReductive I hred hT]; exact hz) _ ((mem_killSubgroup_iff I _).1 hx)
    first
    | exact h5
    | exact h5.symm
    | exact mul_inv_eq_iff_eq_mul.1 h5
  · have h3 := torusPt_mul_rootPt_mul_inv I hred hT hα (n.1 * n.1) (kills_torusPts ⟨_, hz⟩) a
    have h4 : torusPtChar I (n.1 * n.1) (kills_torusPts ⟨_, hz⟩) (Multiplicative.ofAdd α) = 1 := torusVal_sq_root hred hT hn hα
    rw [h4, one_mul] at h3
    exact mul_inv_eq_iff_eq_mul.1 h3

end GroupScheme
end AlgebraicGeometry
