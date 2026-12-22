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
      rw [Pi.single_apply, if_neg]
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
    rw [if_neg, if_neg]
    · simp
    · rintro ⟨rfl, rfl⟩; exact hcd (sameBlk_swap_swap a b hs)
    · rintro ⟨rfl, rfl⟩; exact hcd hs
  simp [Matrix.one_apply, hc, hr]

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
    IsReductive k ((Spec ↧(GLHopf k (Fin (a + b) ⊕ Fin (a + b)) ⧸ blockIdealD a b k)).asOver
      (Spec ↧k)) := by
  classical
  refine isReductive_of_semisimple_natural (blockIdealD a b k) ?_
  intro W hW
  have hM : ∀ g : Matrix.GeneralLinearGroup (Fin (a + b) ⊕ Fin (a + b)) k,
      pointMatrix (GLHopf.glPoint g) =
        (g : Matrix (Fin (a + b) ⊕ Fin (a + b)) (Fin (a + b) ⊕ Fin (a + b)) k) := fun g => by
    have := congrArg (fun h : Matrix.GeneralLinearGroup (Fin (a + b) ⊕ Fin (a + b)) k =>
      (h : Matrix (Fin (a + b) ⊕ Fin (a + b)) (Fin (a + b) ⊕ Fin (a + b)) k))
      (GLHopf.pointsEquiv_glPoint g)
    exact this
  have hstab : ∀ g : Matrix.GeneralLinearGroup (Fin (a + b) ⊕ Fin (a + b)) k,
      KillsIdeal k (GLHopf k (Fin (a + b) ⊕ Fin (a + b))) (blockIdealD a b k)
        (GLHopf.glPoint g) →
      ∀ w ∈ W, (g : Matrix (Fin (a + b) ⊕ Fin (a + b)) (Fin (a + b) ⊕ Fin (a + b)) k).mulVec w
        ∈ W := by
    intro g hg w hw
    have h := hW _ hg w hw
    rwa [hM g] at h
  -- off-block entries of every point of `H` vanish
  have hoff : ∀ g : WithConv (GLHopf k (Fin (a + b) ⊕ Fin (a + b)) →ₐ[k] k),
      KillsIdeal k (GLHopf k (Fin (a + b) ⊕ Fin (a + b))) (blockIdealD a b k) g →
      ∀ c d, ¬ SameBlk a b c d → pointMatrix g c d = 0 := fun g hg c d hcd =>
    hg _ (matrixGroupIdeal_le_matrixIdentityIdeal k _ (blockD a b k)
      (glX_mem_matrixGroupIdeal_blockD a b hcd))
  -- the coordinate vectors in `W`
  let S : Set (Fin (a + b) ⊕ Fin (a + b)) := {c | (Pi.single c 1 : _ → k) ∈ W}
  have hT : ∀ (u : Fin (a + b) → kˣ), ∀ w ∈ W, (fun x => spDiag u x * w x) ∈ W := by
    intro u w hw
    have hk : KillsIdeal k (GLHopf k (Fin (a + b) ⊕ Fin (a + b))) (blockIdealD a b k)
        (GLHopf.glPoint (tdiag u)) := fun x hx =>
      kills_wtTorusIdeal_of_diagonal (tdiag u)
        (fun a b hab => by simp [Matrix.diagonal_apply_ne _ hab])
        (fun i => by simp [spDiag]) x (blockIdealD_le_wtTorusIdeal a b hx)
    have := hstab _ hk w hw
    have e : Matrix.diagonal (spDiag u) *ᵥ w = fun x => spDiag u x * w x := by
      ext x; simp [Matrix.mulVec_diagonal]
    rw [coe_tdiag, e] at this
    exact this
  -- closure of `S` under long root moves
  have hsat : ∀ x y, SameBlk a b x y → x ≠ y.swap → y ∈ S → x ∈ S := by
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
  have hfull : ∀ x y, SameBlk a b x y → y ∈ S → x ∈ S := by
    intro x y hxy hy
    by_cases hxs : x = y.swap
    · obtain ⟨z, hz, hzi⟩ := exists_third a b ha hb y
      have hzy := ne_swap_of_spIdx_ne a b hzi
      have hzS : z ∈ S := hsat z y hz hzy.2 hy
      have hxi : spIdx a b x ≠ spIdx a b z := by
        rw [hxs, spIdx_swap]; exact fun e => hzi e.symm
      have hxz := ne_swap_of_spIdx_ne a b hxi
      have hxz' : SameBlk a b x z := by
        unfold SameBlk InBlk1 at hxy hz ⊢
        exact hxy.trans hz.symm
      exact hsat x z hxz' hxz.2 hzS
    · exact hsat x y hxy hxs hy
  have hfull' : ∀ x y, SameBlk a b x y → y ∈ Sᶜ → x ∈ Sᶜ := fun x y hxy hy hx =>
    hy (hfull y x (show SameBlk a b y x from hxy.symm) hx)
  have hWeq : W = suppSub a b (k := k) S := by
    ext w
    constructor
    · intro hw x hx
      by_contra hne
      exact hx (single_mem_of_ne_zero W hT _ w hw le_rfl x hne)
    · intro hw
      have : w = ∑ c, w c • (Pi.single c 1 : Fin (a + b) ⊕ Fin (a + b) → k) := by
        ext x; simp [Pi.single_apply]
      rw [this]
      refine W.sum_mem fun c _ => ?_
      by_cases hc : c ∈ S
      · exact W.smul_mem _ hc
      · rw [hw c hc, zero_smul]; exact W.zero_mem
  refine ⟨suppSub a b (k := k) Sᶜ, ?_, fun g hg w hw => ?_⟩
  · rw [hWeq]
    constructor
    · rw [disjoint_iff, Submodule.eq_bot_iff]
      intro w ⟨h1, h2⟩
      ext x
      by_cases hx : x ∈ S
      · exact h2 x (fun h => h hx)
      · exact h1 x hx
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      rw [Submodule.mem_sup]
      refine ⟨fun x => if x ∈ S then v x else 0, fun x hx => by simp [hx],
        fun x => if x ∈ S then 0 else v x, fun x hx => by
          have hxS : x ∈ S := by simpa using hx
          simp [hxS], ?_⟩
      ext x
      by_cases hx : x ∈ S <;> simp [hx]
  · exact mulVec_mem_suppSub a b Sᶜ hfull' _ (hoff g hg) hw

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
    IsReductive k ((Spec ↧((GLHopf k (Fin (a + b) ⊕ Fin (a + b)) ⧸
      soD k (a + b)) ⧸ blockIdealDA a b k)).asOver (Spec ↧k)) := by
  haveI : _root_.IsReduced ((GLHopf k (Fin (a + b) ⊕ Fin (a + b)) ⧸
      soD k (a + b)) ⧸ blockIdealDA a b k) :=
    isReduced_of_injective (blockQuotEquivD a b k).symm.toAlgEquiv
      (blockQuotEquivD a b k).symm.toAlgEquiv.injective
  have hC : IsReductive k ((Spec ↧(GLHopf k (Fin (a + b) ⊕ Fin (a + b)) ⧸
      blockIdealD a b k)).asOver (Spec ↧k)) := isReductive_blockIdealD a b k ha hb
  exact isReductive_of_bialgEquiv (blockQuotEquivD a b k).symm hC

end InA

end Orth
end GroupScheme
end AlgebraicGeometry
