import AlgGroups.Structure.Classical.BlockSubgroups
import AlgGroups.Structure.Classical.SymplecticReductive

/-!
# `H = (Sp(V_1) × Sp(V_2))°` is reductive

* `isHopfIdeal_blockIdealA`: the image of `blockIdeal` in `A = k[Sp°]` is a Hopf ideal.
* `isReductive_blockIdeal`: `H = Spec (GLHopf ⧸ blockIdeal a b k)` is reductive, in every
  characteristic: the natural module `k^{2(a+b)} = V_1 ⊕ V_2` is semisimple for the points of `H`.
  Such a point is block diagonal, and the torus and the root elements `1 + tE` of `sp(V_1)`,
  `sp(V_2)` lie in `H`, so a stable subspace is spanned by basis vectors and is a union of blocks.
* `isReductive_blockIdealA`: the same for `Spec (A ⧸ blockIdealA a b k)`, `A = k[Sp°]`.
-/

open scoped Matrix
open Polynomial

universe u

namespace AlgebraicGeometry
namespace GroupScheme

open ClassicalForms

variable (a b : ℕ) {k : Type u} [Field k] [IsAlgClosed k]

section Support

omit [IsAlgClosed k] in
/-- A root matrix `E ∈ sp`, `E² = 0`, `E e_d = e_c`, supported inside one block. -/
lemma exists_blockE {c d : Fin (a + b) ⊕ Fin (a + b)} (hcd : c ≠ d) (hs : SameBlk a b c d) :
    ∃ E : Matrix (Fin (a + b) ⊕ Fin (a + b)) (Fin (a + b) ⊕ Fin (a + b)) k,
      IsSpMat E ∧ E * E = 0 ∧ E.mulVec (Pi.single d 1) = Pi.single c 1 ∧
      ∀ x y, E x y ≠ 0 → SameBlk a b x y := by
  classical
  have h0 : ∀ p q : Fin (a + b), p ≠ q →
      (Matrix.single p q (1 : k)) * Matrix.single p q 1 = 0 := fun p q hpq => by
    ext x y
    simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with h1 h2 <;> first | exact absurd (h2.1.trans h1.2.symm) hpq | simp
  have hSb : ∀ p q : Fin (a + b), (p.val < a ↔ q.val < a) ↔ (p.val < a ↔ q.val < a) :=
    fun _ _ => Iff.rfl
  rcases d with i | i <;> rcases c with j | j
  · have hij : j ≠ i := fun h => hcd (by rw [h])
    refine ⟨spMat (Matrix.single j i 1) 0 0, isSpMat_spMat _ _ _ (by simp) (by simp), ?_, ?_, ?_⟩
    · simp [spMat, Matrix.fromBlocks_multiply, h0 _ _ hij, h0 _ _ hij.symm]
    · rw [Matrix.mulVec_single_one]
      ext x
      rcases x with x | x <;>
        simp [spMat, Matrix.col, Matrix.single_apply, Pi.single_apply, eq_comm]
    · intro x y hxy
      rcases x with x | x <;> rcases y with y | y <;>
        simp [spMat, Matrix.single_apply, SameBlk, InBlk1, spIdx] at hxy hs ⊢ <;>
        first | (obtain ⟨rfl, rfl⟩ := hxy; exact Iff.rfl) | (simp_all; done) |
            (by_cases h1 : j = x ∧ i = y <;> by_cases h2 : i = x ∧ j = y <;>
              simp only [h1, h2, ite_true, ite_false] at hxy <;>
              (first
                | (obtain ⟨rfl, rfl⟩ := h1; exact hs)
                | (obtain ⟨rfl, rfl⟩ := h2; exact hs.symm)
                | simp_all))
  · refine ⟨spMat 0 0 (if i = j then Matrix.single i i 1 else
      Matrix.single j i 1 + Matrix.single i j 1), isSpMat_spMat _ _ _ (by simp) ?_, ?_, ?_, ?_⟩
    · split_ifs <;> simp [Matrix.transpose_add, add_comm]
    · simp [spMat, Matrix.fromBlocks_multiply]
    · rw [Matrix.mulVec_single_one]
      ext x
      rcases x with x | x
      · simp [spMat, Matrix.col]
      · by_cases hij : i = j
        · subst hij
          simp [spMat, Matrix.col, Matrix.single_apply, Pi.single_apply, eq_comm]
        · simp [spMat, Matrix.col, hij, Matrix.single_apply, Pi.single_apply, eq_comm]
    · intro x y hxy
      by_cases hij : i = j
      · subst hij
        rcases x with x | x <;> rcases y with y | y <;>
          simp [spMat, Matrix.single_apply, SameBlk, InBlk1, spIdx] at hxy hs ⊢ <;>
          first | (obtain ⟨rfl, rfl⟩ := hxy; exact Iff.rfl) | (simp_all; done) |
            (by_cases h1 : j = x ∧ i = y <;> by_cases h2 : i = x ∧ j = y <;>
              simp only [h1, h2, ite_true, ite_false] at hxy <;>
              (first
                | (obtain ⟨rfl, rfl⟩ := h1; exact hs)
                | (obtain ⟨rfl, rfl⟩ := h2; exact hs.symm)
                | simp_all))
      · rcases x with x | x <;> rcases y with y | y <;>
          simp [spMat, hij, Matrix.single_apply, SameBlk, InBlk1, spIdx] at hxy hs ⊢ <;>
          first | (obtain ⟨rfl, rfl⟩ := hxy; exact Iff.rfl) | (simp_all; done) |
            (by_cases h1 : j = x ∧ i = y <;> by_cases h2 : i = x ∧ j = y <;>
              simp only [h1, h2, ite_true, ite_false] at hxy <;>
              (first
                | (obtain ⟨rfl, rfl⟩ := h1; exact hs)
                | (obtain ⟨rfl, rfl⟩ := h2; exact hs.symm)
                | simp_all))
  · refine ⟨spMat 0 (if i = j then Matrix.single i i 1 else
      Matrix.single j i 1 + Matrix.single i j 1) 0, isSpMat_spMat _ _ _ ?_ (by simp), ?_, ?_, ?_⟩
    · split_ifs <;> simp [Matrix.transpose_add, add_comm]
    · simp [spMat, Matrix.fromBlocks_multiply]
    · rw [Matrix.mulVec_single_one]
      ext x
      rcases x with x | x
      · by_cases hij : i = j
        · subst hij
          simp [spMat, Matrix.col, Matrix.single_apply, Pi.single_apply, eq_comm]
        · simp [spMat, Matrix.col, hij, Matrix.single_apply, Pi.single_apply, eq_comm]
      · simp [spMat, Matrix.col]
    · intro x y hxy
      by_cases hij : i = j
      · subst hij
        rcases x with x | x <;> rcases y with y | y <;>
          simp [spMat, Matrix.single_apply, SameBlk, InBlk1, spIdx] at hxy hs ⊢ <;>
          first | (obtain ⟨rfl, rfl⟩ := hxy; exact Iff.rfl) | (simp_all; done) |
            (by_cases h1 : j = x ∧ i = y <;> by_cases h2 : i = x ∧ j = y <;>
              simp only [h1, h2, ite_true, ite_false] at hxy <;>
              (first
                | (obtain ⟨rfl, rfl⟩ := h1; exact hs)
                | (obtain ⟨rfl, rfl⟩ := h2; exact hs.symm)
                | simp_all))
      · rcases x with x | x <;> rcases y with y | y <;>
          simp [spMat, hij, Matrix.single_apply, SameBlk, InBlk1, spIdx] at hxy hs ⊢ <;>
          first | (obtain ⟨rfl, rfl⟩ := hxy; exact Iff.rfl) | (simp_all; done) |
            (by_cases h1 : j = x ∧ i = y <;> by_cases h2 : i = x ∧ j = y <;>
              simp only [h1, h2, ite_true, ite_false] at hxy <;>
              (first
                | (obtain ⟨rfl, rfl⟩ := h1; exact hs)
                | (obtain ⟨rfl, rfl⟩ := h2; exact hs.symm)
                | simp_all))
  · have hij : j ≠ i := fun h => hcd (by rw [h])
    refine ⟨spMat (-Matrix.single i j 1) 0 0, isSpMat_spMat _ _ _ (by simp) (by simp), ?_, ?_, ?_⟩
    · simp [spMat, Matrix.fromBlocks_multiply, h0 _ _ hij, h0 _ _ hij.symm]
    · rw [Matrix.mulVec_single_one]
      ext x
      rcases x with x | x <;>
        simp [spMat, Matrix.col, Matrix.single_apply, Pi.single_apply, eq_comm]
    · intro x y hxy
      rcases x with x | x <;> rcases y with y | y <;>
        simp [spMat, Matrix.single_apply, SameBlk, InBlk1, spIdx] at hxy hs ⊢ <;>
        first | (obtain ⟨rfl, rfl⟩ := hxy; exact Iff.rfl) | (simp_all; done) |
            (by_cases h1 : j = x ∧ i = y <;> by_cases h2 : i = x ∧ j = y <;>
              simp only [h1, h2, ite_true, ite_false] at hxy <;>
              (first
                | (obtain ⟨rfl, rfl⟩ := h1; exact hs)
                | (obtain ⟨rfl, rfl⟩ := h2; exact hs.symm)
                | simp_all))

omit [IsAlgClosed k] in
lemma isCurveIn_rootCurve_block [IsAlgClosed k]
    {E : Matrix (Fin (a + b) ⊕ Fin (a + b)) (Fin (a + b) ⊕ Fin (a + b)) k}
    (hE : IsSpMat E) (h2 : E * E = 0) (hb : ∀ x y, E x y ≠ 0 → SameBlk a b x y) :
    IsCurveIn (blockSp a b k) (rootCurve E) where
  at_zero := by
    ext x y
    by_cases hxy : x = y <;> simp [rootCurve, Matrix.one_apply, hxy]
  mem t := ⟨rootElem E h2 t, (mem_blockSp_iff a b _).2 ⟨rootElem_mem_spGroup hE h2 t,
    fun c d hcd => by
      have hne : c ≠ d := fun h => hcd (by subst h; exact Iff.rfl)
      have : E c d = 0 := by_contra fun h => hcd (hb c d h)
      simp [Matrix.one_apply, hne, this]⟩, by
    ext x y
    by_cases hxy : x = y <;> simp [rootCurve, Matrix.one_apply, hxy] <;> ring⟩

/-- Root elements of `sp(V_1)`, `sp(V_2)` are points of `H`. -/
theorem rootElem_kills_blockIdeal
    {E : Matrix (Fin (a + b) ⊕ Fin (a + b)) (Fin (a + b) ⊕ Fin (a + b)) k}
    (hE : IsSpMat E) (h2 : E * E = 0) (hb : ∀ x y, E x y ≠ 0 → SameBlk a b x y) (t : k)
    {f : GLHopf k (Fin (a + b) ⊕ Fin (a + b))} (hf : f ∈ blockIdeal a b k) :
    ((GLHopf.pointsEquiv k k (Fin (a + b) ⊕ Fin (a + b))).symm (rootElem E h2 t)).ofConv f = 0 := by
  have hc := isCurveIn_rootCurve_block a b hE h2 hb
  have h0 := curveMap_eq_zero_of_mem_matrixIdentityIdeal hc hf
  have := eval_curveMap (hu := hc.isUnit_det) t (rootElem E h2 t) (by
    ext x y
    by_cases hxy : x = y <;> simp [rootCurve, Matrix.one_apply, hxy] <;> ring) f
  rw [h0] at this
  simpa using this.symm

open Classical in
omit [IsAlgClosed k] in
/-- A subspace stable under the torus contains `e_x` as soon as it contains a vector with
`w x ≠ 0`. -/
lemma single_mem_of_ne_zero {n : ℕ} [IsAlgClosed k] (W : Submodule k (Fin n ⊕ Fin n → k))
    (hT : ∀ (u : Fin n → kˣ), ∀ w ∈ W, (fun x => spDiag u x * w x) ∈ W) :
    ∀ m : ℕ, ∀ w ∈ W, (Finset.univ.filter fun x => w x ≠ 0).card ≤ m →
      ∀ x, w x ≠ 0 → (Pi.single x 1 : Fin n ⊕ Fin n → k) ∈ W := by
  classical
  intro m
  induction m with
  | zero =>
    intro w _ hcard x hx
    exfalso
    have hx' : x ∈ Finset.univ.filter fun x => w x ≠ 0 := by simpa using hx
    have h0 := Finset.card_eq_zero.1 (Nat.le_zero.1 hcard)
    rw [h0] at hx'
    simp at hx'
  | succ m ih =>
    intro w hwW hcard x hx
    by_cases h : ∃ y, y ≠ x ∧ w y ≠ 0
    · obtain ⟨y, hyx, hy⟩ := h
      obtain ⟨u, hu⟩ := exists_tdiag_ne (k := k) hyx.symm
      have hw' : ((fun x => spDiag u x * w x) - spDiag u y • w) ∈ W :=
        W.sub_mem (hT u w hwW) (W.smul_mem _ hwW)
      have hsub : (Finset.univ.filter fun z => ((fun x => spDiag u x * w x) -
          spDiag u y • w) z ≠ 0) ⊆ (Finset.univ.filter fun x => w x ≠ 0) := by
        intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul] at hz ⊢
        intro h0; apply hz; rw [h0]; ring
      have hyn : y ∈ Finset.univ.filter fun x => w x ≠ 0 := by simpa using hy
      have hyn' : y ∉ Finset.univ.filter fun z => ((fun x => spDiag u x * w x) -
          spDiag u y • w) z ≠ 0 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, not_not]
        ring
      have hlt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2 ⟨y, hyn, hyn'⟩)
      refine ih _ hw' (by omega) x ?_
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have : spDiag u x * w x - spDiag u y * w x = (spDiag u x - spDiag u y) * w x := by ring
      rw [this]
      exact mul_ne_zero (sub_ne_zero.2 hu) hx
    · push Not at h
      have : (Pi.single x 1 : Fin n ⊕ Fin n → k) = (w x)⁻¹ • w := by
        ext z
        by_cases hz : z = x
        · subst hz; simp [hx]
        · have : w z = 0 := h z hz
          simp [hz, this]
      rw [this]; exact W.smul_mem _ hwW

/-- Vectors supported on a set of coordinates. -/
def suppSub (S : Set (Fin (a + b) ⊕ Fin (a + b))) :
    Submodule k (Fin (a + b) ⊕ Fin (a + b) → k) where
  carrier := {w | ∀ x, x ∉ S → w x = 0}
  add_mem' := fun {u v} hu hv x hx => by simp [hu x hx, hv x hx]
  zero_mem' := fun x _ => rfl
  smul_mem' := fun c {w} hw x hx => by simp [hw x hx]

/-- A matrix with zero off-block entries preserves the vectors supported on a union of blocks. -/
lemma mulVec_mem_suppSub (S : Set (Fin (a + b) ⊕ Fin (a + b)))
    (hS : ∀ x y, SameBlk a b x y → y ∈ S → x ∈ S)
    (M : Matrix (Fin (a + b) ⊕ Fin (a + b)) (Fin (a + b) ⊕ Fin (a + b)) k)
    (hM : ∀ c d, ¬ SameBlk a b c d → M c d = 0) {w : Fin (a + b) ⊕ Fin (a + b) → k}
    (hw : w ∈ suppSub a b (k := k) S) : M.mulVec w ∈ suppSub a b (k := k) S := by
  intro x hx
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases hy : y ∈ S
  · have : ¬ SameBlk a b x y := fun h => hx (hS x y h hy)
    rw [hM x y this, zero_mul]
  · rw [hw y hy, mul_zero]

variable (k) in
/-- **`H = (Sp(V_1) × Sp(V_2))°` is reductive** (in every characteristic): the natural module
`V_1 ⊕ V_2` is semisimple for the points of `H`. -/
theorem isReductive_blockIdeal :
    IsReductive k ((Spec ↧(GLHopf k (Fin (a + b) ⊕ Fin (a + b)) ⧸ blockIdeal a b k)).asOver
      (Spec ↧k)) := by
  classical
  refine isReductive_of_semisimple_natural (blockIdeal a b k) ?_
  intro W hW
  have hM : ∀ g : Matrix.GeneralLinearGroup (Fin (a + b) ⊕ Fin (a + b)) k,
      pointMatrix (GLHopf.glPoint g) =
        (g : Matrix (Fin (a + b) ⊕ Fin (a + b)) (Fin (a + b) ⊕ Fin (a + b)) k) := fun g => by
    have := congrArg (fun h : Matrix.GeneralLinearGroup (Fin (a + b) ⊕ Fin (a + b)) k =>
      (h : Matrix (Fin (a + b) ⊕ Fin (a + b)) (Fin (a + b) ⊕ Fin (a + b)) k))
      (GLHopf.pointsEquiv_glPoint g)
    exact this
  have hstab : ∀ g : Matrix.GeneralLinearGroup (Fin (a + b) ⊕ Fin (a + b)) k,
      KillsIdeal k (GLHopf k (Fin (a + b) ⊕ Fin (a + b))) (blockIdeal a b k)
        (GLHopf.glPoint g) →
      ∀ w ∈ W, (g : Matrix (Fin (a + b) ⊕ Fin (a + b)) (Fin (a + b) ⊕ Fin (a + b)) k).mulVec w
        ∈ W := by
    intro g hg w hw
    have h := hW _ hg w hw
    rwa [hM g] at h
  -- off-block entries of every point of `H` vanish
  have hoff : ∀ g : WithConv (GLHopf k (Fin (a + b) ⊕ Fin (a + b)) →ₐ[k] k),
      KillsIdeal k (GLHopf k (Fin (a + b) ⊕ Fin (a + b))) (blockIdeal a b k) g →
      ∀ c d, ¬ SameBlk a b c d → pointMatrix g c d = 0 := fun g hg c d hcd =>
    hg _ (matrixGroupIdeal_le_matrixIdentityIdeal k _ (blockSp a b k)
      (glX_mem_matrixGroupIdeal_blockSp a b hcd))
  -- the coordinate vectors in `W`
  let S : Set (Fin (a + b) ⊕ Fin (a + b)) := {c | (Pi.single c 1 : _ → k) ∈ W}
  have hT : ∀ (u : Fin (a + b) → kˣ), ∀ w ∈ W, (fun x => spDiag u x * w x) ∈ W := by
    intro u w hw
    have hk : KillsIdeal k (GLHopf k (Fin (a + b) ⊕ Fin (a + b))) (blockIdeal a b k)
        (GLHopf.glPoint (tdiag u)) := fun x hx =>
      kills_wtTorusIdeal_of_diagonal (tdiag u)
        (fun a b hab => by simp [Matrix.diagonal_apply_ne _ hab])
        (fun i => by simp [spDiag]) x (blockIdeal_le_spTorusIdeal a b hx)
    have := hstab _ hk w hw
    have e : Matrix.diagonal (spDiag u) *ᵥ w = fun x => spDiag u x * w x := by
      ext x; simp [Matrix.mulVec_diagonal]
    rw [coe_tdiag, e] at this
    exact this
  have hsat : ∀ x y, SameBlk a b x y → y ∈ S → x ∈ S := by
    intro x y hxy hy
    by_cases hx : x = y
    · subst hx; exact hy
    obtain ⟨E, hE, h2, hEd, hb⟩ := exists_blockE (k := k) a b hx hxy
    have hk : KillsIdeal k (GLHopf k (Fin (a + b) ⊕ Fin (a + b))) (blockIdeal a b k)
        (GLHopf.glPoint (rootElem E h2 1)) := fun f hf =>
      rootElem_kills_blockIdeal a b hE h2 hb 1 hf
    have := hstab _ hk _ hy
    rw [coe_rootElem, one_smul, Matrix.add_mulVec, Matrix.one_mulVec, hEd] at this
    have h3 := W.sub_mem this hy
    have h4 : (Pi.single x 1 : _ → k) ∈ W := by simpa using h3
    exact h4
  have hsat' : ∀ x y, SameBlk a b x y → y ∈ Sᶜ → x ∈ Sᶜ := fun x y hxy hy hx =>
    hy (hsat y x (show SameBlk a b y x from hxy.symm) hx)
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
  · rw [show pointMatrix g = pointMatrix g from rfl]
    exact mulVec_mem_suppSub a b Sᶜ hsat' _ (hoff g hg) hw

end Support

section InA

/-- The image of `blockIdeal` in `A = k[Sp°]` is a Hopf ideal. -/
instance isHopfIdeal_blockIdealA (k : Type u) [Field k] [IsAlgClosed k] :
    (blockIdealA a b k).IsHopfIdeal k :=
  isHopfIdeal_map_mk _ _

variable (k) in
/-- `GLHopf ⧸ blockIdeal ≃ A ⧸ blockIdealA` as bialgebras, `A = k[Sp°]`. -/
noncomputable def blockQuotEquiv :
    (GLHopf k (Fin (a + b) ⊕ Fin (a + b)) ⧸ blockIdeal a b k) ≃ₐc[k]
      ((GLHopf k (Fin (a + b) ⊕ Fin (a + b)) ⧸ spConnIdeal (Fin (a + b)) k) ⧸
        blockIdealA a b k) :=
  quotBialgEquivOfSurjective _
    ((Bialgebra.Quotient.mkBialgHom (R := k) (blockIdealA a b k)).comp
      (Bialgebra.Quotient.mkBialgHom (R := k) (spConnIdeal (Fin (a + b)) k)))
    (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective)
    (fun x => Ideal.Quotient.eq_zero_iff_mem.trans (by
      change x ∈ Ideal.comap (Ideal.Quotient.mk (spConnIdeal (Fin (a + b)) k))
        ((blockIdeal a b k).map (Ideal.Quotient.mk (spConnIdeal (Fin (a + b)) k))) ↔
          x ∈ blockIdeal a b k
      rw [comap_map_mk_of_le (spConnIdeal_le_blockIdeal a b)]))

variable (k) in
/-- **`H = (Sp(V_1) × Sp(V_2))°`, as a subgroup of `Sp°`, is reductive.** -/
theorem isReductive_blockIdealA :
    IsReductive k ((Spec ↧((GLHopf k (Fin (a + b) ⊕ Fin (a + b)) ⧸
      spConnIdeal (Fin (a + b)) k) ⧸ blockIdealA a b k)).asOver (Spec ↧k)) := by
  haveI : _root_.IsReduced ((GLHopf k (Fin (a + b) ⊕ Fin (a + b)) ⧸
      spConnIdeal (Fin (a + b)) k) ⧸ blockIdealA a b k) :=
    isReduced_of_injective (blockQuotEquiv a b k).symm.toAlgEquiv
      (blockQuotEquiv a b k).symm.toAlgEquiv.injective
  have hC : IsReductive k ((Spec ↧(GLHopf k (Fin (a + b) ⊕ Fin (a + b)) ⧸ blockIdeal a b k)).asOver
      (Spec ↧k)) := isReductive_blockIdeal a b k
  exact isReductive_of_bialgEquiv (blockQuotEquiv a b k).symm hC

end InA

end GroupScheme
end AlgebraicGeometry
