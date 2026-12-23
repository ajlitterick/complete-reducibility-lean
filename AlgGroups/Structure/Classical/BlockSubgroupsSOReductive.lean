/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Classical.BlockSubgroupsSO
import AlgGroups.Structure.Classical.BlockSubgroupsReductive
import AlgGroups.Structure.Classical.OrthogonalReductive

/-!
# `H = (SO(V_1) × SO(V_2))°` is reductive (`a, b ≥ 2`)

The orthogonal analogue of `BlockSubgroupsReductive.lean`.

* `isReductive_blockIdealD`: `H = Spec (GLHopf ⧸ blockIdealD a b k)` is reductive, in every
  characteristic, for `2 ≤ a`, `2 ≤ b`: the natural module `k^{2(a+b)} = V_1 ⊕ V_2` is semisimple
  for the points of `H`. Such a point is block diagonal; the torus and the long root elements
  `1 + t (E_{xy} - E_{y'x'})` (`x ≠ y`, `x ≠ y'`, same block) lie in `H`, so a stable subspace is
  spanned by basis vectors, and is closed under `e_y ↦ e_x` for such pairs. Inside a block with at
  least two coordinate indices every pair `x, y` is joined, through a third index if `x = y'`, so
  the subspace is a union of blocks. (For a block of size one, `SO_2` is a torus and the argument
  needs the identity-component information that `x ↦ x'` is not available: hence `2 ≤ a, b`.)
* `isReductive_blockIdealDA`: the same for `Spec (A ⧸ blockIdealDA a b k)`, `A = k[SO]`.
-/

open scoped Matrix
open Polynomial

universe u

namespace AlgebraicGeometry
namespace GroupScheme
namespace Orth

open ClassicalForms ClassicalRoots

variable (a b : ℕ) {k : Type u} [Field k] [IsAlgClosed k]

section Support

omit [IsAlgClosed k] in
/-- A long root matrix `E = E_{xy} - E_{y'x'}` has `E² = 0`, `E e_y = e_x` (for `x ≠ y'`), and its
nonzero entries lie inside one block. -/
lemma exists_blockED {x y : Fin (a + b) ⊕ Fin (a + b)} (hxy : x ≠ y) (hxy' : x ≠ y.swap)
    (hs : SameBlk a b x y) :
    (rootD x y : Matrix (Fin (a + b) ⊕ Fin (a + b)) (Fin (a + b) ⊕ Fin (a + b)) k) *
        rootD x y = 0 ∧
      (rootD x y : Matrix (Fin (a + b) ⊕ Fin (a + b)) (Fin (a + b) ⊕ Fin (a + b)) k).mulVec
        (Pi.single y 1) = Pi.single x 1 ∧
      ∀ c d, (rootD x y : Matrix (Fin (a + b) ⊕ Fin (a + b)) (Fin (a + b) ⊕ Fin (a + b)) k) c d
        ≠ 0 → SameBlk a b c d := by
  classical
  refine ⟨rootD_mul_self hxy, ?_, ?_⟩
  · rw [rootD_mulVec]
    have h1 : (Pi.single y (1 : k) : Fin (a + b) ⊕ Fin (a + b) → k) x.swap = 0 := by
      rw [Pi.single_apply, ite_eq_right]
      intro h; exact hxy' (by rw [← h]; simp)
    rw [h1]
    simp
  · intro c d hcd
    simp only [rootD, Matrix.sub_apply, Matrix.single_apply] at hcd
    by_cases h1 : x = c ∧ y = d
    · obtain ⟨rfl, rfl⟩ := h1; exact hs
    · by_cases h2 : y.swap = c ∧ x.swap = d
      · obtain ⟨rfl, rfl⟩ := h2; exact sameBlk_swap_swap a b hs
      · simp [h1, h2] at hcd

omit [IsAlgClosed k] in
lemma isCurveIn_blockD_rootD {x y : Fin (a + b) ⊕ Fin (a + b)} (hxy : x ≠ y)
    (hs : SameBlk a b x y) [IsAlgClosed k] :
    IsCurveIn (blockD a b k) (polyCurve (rootD x y)
      (0 : Matrix (Fin (a + b) ⊕ Fin (a + b)) (Fin (a + b) ⊕ Fin (a + b)) k)) := by
  have hO := isCurveIn_oGroup_rootD (k := k) (l := Fin (a + b)) hxy
  refine ⟨hO.at_zero, fun t => ?_⟩
  obtain ⟨g, hg, hge⟩ := hO.mem t
  refine ⟨g, (mem_blockD_iff a b g).2 ⟨hg, fun c d hcd => ?_⟩, hge⟩
  rw [hge, polyCurve_map]
  have hc : c ≠ d := fun h => hcd (by subst h; exact Iff.rfl)
  have hr : (rootD x y : Matrix _ _ k) c d = 0 := by
    simp only [rootD, Matrix.sub_apply, Matrix.single_apply]
    rw [ite_eq_right, ite_eq_right]
    · simp
    · rintro ⟨rfl, rfl⟩; exact hcd (sameBlk_swap_swap a b hs)
    · rintro ⟨rfl, rfl⟩; exact hcd hs
  simp [hc, hr]

/-- Long root elements of `so(V_1)`, `so(V_2)` are points of `H`. -/
theorem rootElem_kills_blockIdealD {x y : Fin (a + b) ⊕ Fin (a + b)} (hxy : x ≠ y)
    (hs : SameBlk a b x y) (h2 : (rootD x y : Matrix (Fin (a + b) ⊕ Fin (a + b))
      (Fin (a + b) ⊕ Fin (a + b)) k) * rootD x y = 0) (t : k)
    {f : GLHopf k (Fin (a + b) ⊕ Fin (a + b))} (hf : f ∈ blockIdealD a b k) :
    ((GLHopf.pointsEquiv k k (Fin (a + b) ⊕ Fin (a + b))).symm
      (rootElem (rootD x y) h2 t)).ofConv f = 0 := by
  have hc := isCurveIn_blockD_rootD a b hxy hs (k := k)
  have h0 := curveMap_eq_zero_of_mem_matrixIdentityIdeal hc hf
  have := eval_curveMap (hu := hc.isUnit_det) t (rootElem (rootD x y) h2 t) (by
    rw [polyCurve_map]; simp) f
  rw [h0] at this
  simpa using this.symm

omit [IsAlgClosed k] in
lemma exists_third_idx (ha : 2 ≤ a) (hb : 2 ≤ b) (i : Fin (a + b)) :
    ∃ j : Fin (a + b), (j.val < a ↔ i.val < a) ∧ j ≠ i := by
  by_cases h : i.val < a
  · refine ⟨⟨if i.val = 0 then 1 else 0, by split_ifs <;> omega⟩, ?_, ?_⟩
    · dsimp only
      split_ifs <;> omega
    · intro hz
      rw [Fin.ext_iff] at hz
      simp only at hz
      split_ifs at hz <;> omega
  · refine ⟨⟨if i.val = a then a + 1 else a, by split_ifs <;> omega⟩, ?_, ?_⟩
    · dsimp only
      split_ifs <;> omega
    · intro hz
      rw [Fin.ext_iff] at hz
      simp only at hz
      split_ifs at hz <;> omega

omit [IsAlgClosed k] in
/-- Any index has a third index in its block with a different coordinate number (needs both
blocks to have at least two coordinates). -/
lemma exists_third (ha : 2 ≤ a) (hb : 2 ≤ b) (y : Fin (a + b) ⊕ Fin (a + b)) :
    ∃ z : Fin (a + b) ⊕ Fin (a + b), SameBlk a b z y ∧ spIdx a b z ≠ spIdx a b y := by
  obtain ⟨j, hj1, hj2⟩ := exists_third_idx a b ha hb (spIdx a b y)
  exact ⟨Sum.inl j, hj1, hj2⟩

omit [IsAlgClosed k] in
lemma ne_swap_of_spIdx_ne {x y : Fin (a + b) ⊕ Fin (a + b)} (h : spIdx a b x ≠ spIdx a b y) :
    x ≠ y ∧ x ≠ y.swap := by
  refine ⟨fun e => h (by rw [e]), fun e => h ?_⟩
  rw [e, spIdx_swap]

variable (k) in
/-- **`H = (SO(V_1) × SO(V_2))°` is reductive** (in every characteristic, `a, b ≥ 2`): the natural
module `V_1 ⊕ V_2` is semisimple for the points of `H`. -/
theorem isReductive_blockIdealD (ha : 2 ≤ a) (hb : 2 ≤ b) :
    IsReductive k (Spec[k] (GLHopf k (Fin (a + b) ⊕ Fin (a + b)) ⧸ blockIdealD a b k)) := by
  refine isReductive_of_sameBlk a b (blockIdealD a b k) (fun g hg c d hcd => ?_) (fun u x hx => ?_) fun W hstab => ?_
  · exact hg _ (matrixGroupIdeal_le_matrixIdentityIdeal k _ (blockD a b k)
      (glX_mem_matrixGroupIdeal_blockD a b hcd))
  · exact kills_wtTorusIdeal_of_diagonal (spTorusDiag u) (fun a b hab => by simp [Matrix.diagonal_apply_ne _ hab])
      (fun i => by simp [spDiag]) x (blockIdealD_le_wtTorusIdeal a b hx)
  · have hsat : ∀ x y, SameBlk a b x y → x ≠ y.swap → (Pi.single y 1 : _ → k) ∈ W → (Pi.single x 1 : _ → k) ∈ W := by
      intro x y hxy hxs hy
      by_cases hx : x = y
      · subst hx; exact hy
      obtain ⟨h2, hEd, -⟩ := exists_blockED (k := k) a b hx hxs hxy
      have hk : KillsIdeal k (GLHopf k (Fin (a + b) ⊕ Fin (a + b))) (blockIdealD a b k)
          (GLHopf.glPoint (rootElem (rootD x y) h2 1)) := fun f hf =>
        rootElem_kills_blockIdealD a b hx hxy h2 1 hf
      have := hstab _ hk _ hy
      rw [coe_rootElem, one_smul, Matrix.add_mulVec, Matrix.one_mulVec, hEd] at this
      have h3 := W.sub_mem this hy
      have h4 : (Pi.single x 1 : _ → k) ∈ W := by simpa using h3
      exact h4
    have hfull : ∀ x y, SameBlk a b x y → (Pi.single y 1 : _ → k) ∈ W → (Pi.single x 1 : _ → k) ∈ W := by
      intro x y hxy hy
      by_cases hxs : x = y.swap
      · obtain ⟨z, hz, hzi⟩ := exists_third a b ha hb y
        have hzy := ne_swap_of_spIdx_ne a b hzi
        have hzS : (Pi.single z 1 : _ → k) ∈ W := hsat z y hz hzy.2 hy
        have hxi : spIdx a b x ≠ spIdx a b z := by
          rw [hxs, spIdx_swap]; exact fun e => hzi e.symm
        have hxz := ne_swap_of_spIdx_ne a b hxi
        have hxz' : SameBlk a b x z := by
          unfold SameBlk InFirstBlock at hxy hz ⊢
          exact hxy.trans hz.symm
        exact hsat x z hxz' hxz.2 hzS
      · exact hsat x y hxy hxs hy
    exact hfull

end Support

section InA

/-- The image of `blockIdealD` in `A = k[SO]` is a Hopf ideal. -/
instance isHopfIdeal_blockIdealDA (k : Type u) [Field k] [IsAlgClosed k] :
    (blockIdealDA a b k).IsHopfIdeal k :=
  isHopfIdeal_map_mk _ _

variable (k) in
/-- `GLHopf ⧸ blockIdealD ≃ A ⧸ blockIdealDA` as bialgebras, `A = k[SO_{2(a+b)}]`. -/
noncomputable def blockQuotEquivD :
    (GLHopf k (Fin (a + b) ⊕ Fin (a + b)) ⧸ blockIdealD a b k) ≃ₐc[k]
      ((GLHopf k (Fin (a + b) ⊕ Fin (a + b)) ⧸ soD k (a + b)) ⧸ blockIdealDA a b k) :=
  quotBialgEquivOfSurjective _
    ((Bialgebra.Quotient.mkBialgHom (R := k) (blockIdealDA a b k)).comp
      (Bialgebra.Quotient.mkBialgHom (R := k) (soD k (a + b))))
    (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective)
    (fun x => Ideal.Quotient.eq_zero_iff_mem.trans (by
      change x ∈ Ideal.comap (Ideal.Quotient.mk (soD k (a + b)))
        ((blockIdealD a b k).map (Ideal.Quotient.mk (soD k (a + b)))) ↔
          x ∈ blockIdealD a b k
      rw [comap_map_mk_of_le (soD_le_blockIdealD a b)]))

variable (k) in
/-- **`H = (SO(V_1) × SO(V_2))°`, as a subgroup of `SO_{2(a+b)}`, is reductive** (`a, b ≥ 2`). -/
theorem isReductive_blockIdealDA (ha : 2 ≤ a) (hb : 2 ≤ b) :
    IsReductive k (Spec[k] ((GLHopf k (Fin (a + b) ⊕ Fin (a + b)) ⧸
      soD k (a + b)) ⧸ blockIdealDA a b k)) := by
  have : _root_.IsReduced ((GLHopf k (Fin (a + b) ⊕ Fin (a + b)) ⧸
      soD k (a + b)) ⧸ blockIdealDA a b k) :=
    isReduced_of_injective (blockQuotEquivD a b k).symm.toAlgEquiv
      (blockQuotEquivD a b k).symm.toAlgEquiv.injective
  have hC : IsReductive k (Spec[k] (GLHopf k (Fin (a + b) ⊕ Fin (a + b)) ⧸
      blockIdealD a b k)) := isReductive_blockIdealD a b k ha hb
  exact isReductive_of_bialgEquiv (blockQuotEquivD a b k).symm hC

end InA

end Orth
end GroupScheme
end AlgebraicGeometry
