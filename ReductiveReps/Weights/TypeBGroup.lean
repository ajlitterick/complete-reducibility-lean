/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.Weights.TypeB
import ReductiveReps.Weights.MinusOne
import AlgGroups.Structure.Cited.CitedIsogeny

/-!
# The element `-1` for groups of type `B_r` and `G_2`

Let `G = Spec A` be a semisimple group with maximal torus `T`, of type `B_r` or `G_2`. Then `-1` lies in the Weyl group; let `n ∈ N_G(T)(k)` be a representative.

* `exists_isTypeB`: the coordinates of `IsTypeB` for a group of type `B_r`.
* `exists_actsAsNeg_B`, `exists_actsAsNeg_G2`: `-1` lies in the Weyl group.
* `torusVal_sq_of_even`: a character with even coordinates takes the value `1` at `n ^ 2`.
* `torusVal_sq_G2`: for `G_2` every character takes the value `1` at `n ^ 2`, so `n ^ 2 = 1`. The same holds for `B_3`: see `TypeB3`.
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct RootPairing.TypeB ClassicalRoots Matrix

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)

/-- The reflections lie in the Weyl group. -/
theorem exists_weyl_refl (i : rootSet I hT.isTorus) : ∃ w : WeylGroup k I, ∀ x : CharLattice k I,
    w • x = x - (reductiveRootDatum I hred hT).coroot i x • (reductiveRootDatum I hred hT).root i :=
  ⟨(weylRootDatum I hred hT).s i.1, fun x => (weylRootDatum I hred hT).s_smul i.2 x⟩

theorem exists_isTypeB (hss : IsSemisimpleGroup I hred hT) {n : ℕ} (hB : IsOfDynkinType I hred hT (.B (n + 1))) :
    ∃ (b : (reductiveRootDatum I hred hT).Base) (α : Fin (n + 1) → rootSet I hT.isTorus),
      IsTypeB (WeylGroup k I) (reductiveRootDatum I hred hT) b α := by
  let := isReduced_reductiveRootDatum I hred hT
  let := finite_rootSet_subtype I hT
  obtain ⟨b, e, hK⟩ := hB
  refine ⟨b, fun i => (e i : rootSet I hT.isTorus), ⟨fun _ _ => rfl, fun i => ⟨fun hi => ?_, ?_⟩, fun i j => ?_, hss, exists_weyl_refl hred hT⟩⟩
  · obtain ⟨y, hy⟩ := e.surjective ⟨i, hi⟩
    exact ⟨y, congrArg Subtype.val hy⟩
  · rintro ⟨y, rfl⟩; exact (e y).2
  · have h1 := congrFun (congrFun hK i) j
    have h2 : b.cartanMatrix (e i) (e j) = CartanMatrix.B (n + 1) i j := h1
    rw [RootPairing.Base.cartanMatrix_eq_pairing] at h2
    exact h2

section TypeB

variable {n : ℕ} {b : (reductiveRootDatum I hred hT).Base} {α : Fin (n + 1) → rootSet I hT.isTorus}
  (h : IsTypeB (WeylGroup k I) (reductiveRootDatum I hred hT) b α)
include h

theorem exists_actsAsNeg_B : ∃ n : normaliserPoints k I, ActsAsNeg n := by
  let := isReduced_reductiveRootDatum I hred hT
  let := finite_rootSet_subtype I hT
  obtain ⟨w, hw⟩ := exists_smul_coord h (c := fun _ => -1) (fun _ => .inr rfl) 1
  obtain ⟨m, rfl⟩ := QuotientGroup.mk_surjective w
  refine ⟨m, fun x => coord_injective h ?_⟩
  rw [hw, map_neg]; funext i; simp [sp]

/-- The elements of `PhiB` come from roots. -/
theorem exists_root_coord {c : Fin (n + 1) → ℤ} (hc : ∀ i, IsSign (c i)) (σ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    ∃ j, coord (reductiveRootDatum I hred hT) α ((reductiveRootDatum I hred hT).root j) = (2 : ℤ) • sp c σ (sB n i) := by
  let := isReduced_reductiveRootDatum I hred hT
  let := finite_rootSet_subtype I hT
  exact exists_root_of_flip_perm h hc σ (fun w i => ⟨⟨w • i.1, (weylRootDatum I hred hT).smul_mem w i.2⟩, rfl⟩) i

theorem exists_root_eps (i : Fin (n + 1)) : ∃ j, coord (reductiveRootDatum I hred hT) α ((reductiveRootDatum I hred hT).root j) = (2 : ℤ) • eps i := by
  obtain ⟨j, hj⟩ := exists_root_coord hred hT h (c := fun _ => 1) (fun _ => .inl rfl) (Equiv.swap i (Fin.last n)) (Fin.last n)
  refine ⟨j, ?_⟩
  rw [hj, sB_last, sp_eps, Equiv.symm_swap, Equiv.swap_apply_right, one_smul]

/-- A character with even coordinates lies in the root lattice, so takes the value `1` at `n ^ 2`. -/
theorem torusVal_sq_of_even {m : normaliserPoints k I} (hm : ActsAsNeg m) {x : CharLattice k I}
    (hx : ∀ i, (2 : ℤ) ∣ coord (reductiveRootDatum I hred hT) α x i) : torusVal x ⟨_, sq_mem_of_neg hred hT hm⟩ = 1 := by
  let := isReduced_reductiveRootDatum I hred hT
  let := finite_rootSet_subtype I hT
  set z : torusPts (k := k) I := ⟨_, sq_mem_of_neg hred hT hm⟩ with hz
  choose j hj using exists_root_eps hred hT h
  choose q hq using hx
  have h1 : x = ∑ i, q i • (reductiveRootDatum I hred hT).root (j i) := by
    refine coord_injective h ?_
    rw [map_sum]
    funext l
    rw [Finset.sum_apply, Finset.sum_eq_single l]
    · rw [map_zsmul, hj, hq]; simp [eps]; ring
    · intro i _ hi; rw [map_zsmul, hj]; simp [eps, hi.symm]
    · simp
  let F : Multiplicative (CharLattice k I) →* k := torusPtChar I z.1 (kills_torusPts z)
  have hF : ∀ i, F (Multiplicative.ofAdd ((reductiveRootDatum I hred hT).root (j i))) = 1 := fun i => torusVal_sq_root hred hT hm (j i).2
  change F (Multiplicative.ofAdd x) = 1
  rw [h1, ofAdd_sum, map_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  have hu := hF i
  -- pass to units, to use integer powers
  obtain ⟨u, hu'⟩ : ∃ u : kˣ, u = F.toHomUnits (Multiplicative.ofAdd ((reductiveRootDatum I hred hT).root (j i))) := ⟨_, rfl⟩
  have h2 : F.toHomUnits (Multiplicative.ofAdd ((reductiveRootDatum I hred hT).root (j i))) = 1 := Units.ext hu
  have h3 : F.toHomUnits (Multiplicative.ofAdd (q i • (reductiveRootDatum I hred hT).root (j i))) = 1 := by
    rw [ofAdd_zsmul, map_zpow, h2, _root_.one_zpow]
  exact congrArg Units.val h3

end TypeB

/-- Root elements for two strongly orthogonal roots commute, and so do the elements `n_α`, `n_β`. -/
theorem commute_steinM {α β : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) (hβ : β ∈ rootSet I hT.isTorus)
    (hno : ∀ i j : ℤ, i ≠ 0 → j ≠ 0 → i • α + j • β ∉ rootSet I hT.isTorus) (hne : β ≠ α) (hne' : β ≠ -α) (c d s t : k) :
    Commute (steinM I hred hT hα c s) (steinM I hred hT hβ d t) := by
  have key : ∀ {α β : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) (hβ : β ∈ rootSet I hT.isTorus)
      (_ : ∀ i j : ℤ, i ≠ 0 → j ≠ 0 → i • α + j • β ∉ rootSet I hT.isTorus) (_ : β ≠ α) (_ : β ≠ -α) (a b : k),
      Commute (rootPt I hred hT hα a) (rootPt I hred hT hβ b) := fun hα hβ hno hne hne' a b => by
    have h1 := commutator_rootPt_eq_one I hred hT hα hβ hne hne' (fun i j hi hj => hno i j (by omega) (by omega)) a b
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h1
    exact h1
  have hα' := neg_mem_rootSet I hred hT hα
  have hβ' := neg_mem_rootSet I hred hT hβ
  have h1 : ∀ a b, Commute (rootPt I hred hT hα a) (rootPt I hred hT hβ b) := key hα hβ hno hne hne'
  have h2 : ∀ a b, Commute (rootPt I hred hT hα' a) (rootPt I hred hT hβ b) := key hα' hβ
    (fun i j hi hj => by rw [zsmul_neg, ← neg_zsmul]; exact hno _ _ (neg_ne_zero.2 hi) hj) hne' (by rwa [neg_neg])
  have h3 : ∀ a b, Commute (rootPt I hred hT hα a) (rootPt I hred hT hβ' b) := key hα hβ'
    (fun i j hi hj => by rw [zsmul_neg, ← neg_zsmul]; exact hno _ _ hi (neg_ne_zero.2 hj)) (fun h => hne' (by rw [← h, neg_neg])) (fun h => hne (neg_injective h))
  have h4 : ∀ a b, Commute (rootPt I hred hT hα' a) (rootPt I hred hT hβ' b) := key hα' hβ'
    (fun i j hi hj => by rw [zsmul_neg, zsmul_neg, ← neg_zsmul, ← neg_zsmul]; exact hno _ _ (neg_ne_zero.2 hi) (neg_ne_zero.2 hj))
    (fun h => hne (neg_injective h)) (fun h => hne' (by rw [neg_neg] at h; rw [← h, neg_neg]))
  have h5 : ∀ (x : WithConv (A →ₐ[k] k)), (∀ b, Commute x (rootPt I hred hT hβ b)) → (∀ b, Commute x (rootPt I hred hT hβ' b)) →
      Commute x (steinM I hred hT hβ d t) := fun x hx hx' => ((hx _).mul_right (hx' _)).mul_right (hx _)
  have h6 := h5 _ (h1 s) (h3 s)
  exact (h6.mul_left (h5 _ (h2 _) (h4 _))).mul_left h6

section G2

variable (hss : IsSemisimpleGroup I hred hT) (hG : IsOfDynkinType I hred hT .G2)
include hss hG

theorem exists_G2_coords : ∃ i j : rootSet I hT.isTorus, (reductiveRootDatum I hred hT).coroot i j.1 = -3 ∧ (reductiveRootDatum I hred hT).coroot j i.1 = -1 ∧
    ∀ x : CharLattice k I, (reductiveRootDatum I hred hT).coroot i x = 0 → (reductiveRootDatum I hred hT).coroot j x = 0 → x = 0 := by
  obtain ⟨B, i, j, hB⟩ := hG.exists_isG2Base
  refine ⟨i, j, hB.pairing_long_short, hB.pairing_short_long, fun x h1 h2 => hss x fun l => ?_⟩
  suffices h' : ∀ z ∈ Submodule.span ℤ ((reductiveRootDatum I hred hT).coroot '' B.support), z x = 0 from h' _ (B.coroot_mem_span_int l)
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨l, hl, rfl⟩ := hz
    rcases (hB.mem_support_iff l).1 hl with rfl | rfl
    · exact h1
    · exact h2
  | zero => rfl
  | add a c _ _ ha hc => rw [AddMonoidHom.add_apply, ha, hc, add_zero]
  | smul n a _ ha => rw [AddMonoidHom.smul_apply, ha, smul_zero]

theorem exists_actsAsNeg_G2 : ∃ n : normaliserPoints k I, ActsAsNeg n := by
  obtain ⟨i, j, h1, h2, h3⟩ := exists_G2_coords hred hT hss hG
  set P := reductiveRootDatum I hred hT with hP
  obtain ⟨s, hs⟩ := exists_weyl_refl hred hT i
  obtain ⟨t, ht⟩ := exists_weyl_refl hred hT j
  have hii : P.coroot i i.1 = 2 := (weylRootDatum I hred hT).coroot_self i.2
  have hjj : P.coroot j j.1 = 2 := (weylRootDatum I hred hT).coroot_self j.2
  have e1 : ∀ x, P.coroot i (s • x) = -P.coroot i x := fun x => by
    rw [hs, map_sub, map_zsmul]; change _ - P.coroot i x • P.coroot i i.1 = _; rw [hii, smul_eq_mul]; ring
  have e2 : ∀ x, P.coroot j (s • x) = P.coroot j x + P.coroot i x := fun x => by
    rw [hs, map_sub, map_zsmul]; change _ - P.coroot i x • P.coroot j i.1 = _; rw [h2, smul_eq_mul]; ring
  have e3 : ∀ x, P.coroot i (t • x) = P.coroot i x + 3 * P.coroot j x := fun x => by
    rw [ht, map_sub, map_zsmul]; change _ - P.coroot j x • P.coroot i j.1 = _; rw [h1, smul_eq_mul]; ring
  have e4 : ∀ x, P.coroot j (t • x) = -P.coroot j x := fun x => by
    rw [ht, map_sub, map_zsmul]; change _ - P.coroot j x • P.coroot j j.1 = _; rw [hjj, smul_eq_mul]; ring
  obtain ⟨m, hm⟩ := QuotientGroup.mk_surjective (s * t * (s * t) * (s * t))
  refine ⟨m, fun x => ?_⟩
  rw [hm, ← sub_eq_zero, sub_neg_eq_add]
  simp only [mul_smul]
  refine h3 _ ?_ ?_ <;> rw [map_add] <;> simp only [e1, e2, e3, e4] <;> ring

theorem torusVal_sq_G2 {m : normaliserPoints k I} (hm : ActsAsNeg m) (x : CharLattice k I) : torusVal x ⟨_, sq_mem_of_neg hred hT hm⟩ = 1 := by
  obtain ⟨i, j, h1, h2, h3⟩ := exists_G2_coords hred hT hss hG
  set P := reductiveRootDatum I hred hT with hP
  have hii : P.coroot i i.1 = 2 := (weylRootDatum I hred hT).coroot_self i.2
  have hjj : P.coroot j j.1 = 2 := (weylRootDatum I hred hT).coroot_self j.2
  set z : torusPts (k := k) I := ⟨_, sq_mem_of_neg hred hT hm⟩ with hz
  let F : Multiplicative (CharLattice k I) →* k := torusPtChar I z.1 (kills_torusPts z)
  have hx : x = (2 * P.coroot i x + 3 * P.coroot j x) • i.1 + (P.coroot i x + 2 * P.coroot j x) • j.1 := by
    rw [← sub_eq_zero]
    refine h3 _ ?_ ?_ <;> rw [map_sub, map_add, map_zsmul, map_zsmul]
    · rw [hii, h1]; simp only [smul_eq_mul]; ring
    · rw [hjj, h2]; simp only [smul_eq_mul]; ring
  have hF : ∀ l : rootSet I hT.isTorus, F.toHomUnits (Multiplicative.ofAdd l.1) = 1 := fun l => Units.ext (torusVal_sq_root hred hT hm l.2)
  have h5 : F.toHomUnits (Multiplicative.ofAdd x) = 1 := by
    rw [hx, ofAdd_add, ofAdd_zsmul, ofAdd_zsmul, map_mul, map_zpow, map_zpow, hF, hF, _root_.one_zpow, _root_.one_zpow, one_mul]
  exact congrArg Units.val h5

end G2

end GroupScheme
end AlgebraicGeometry
