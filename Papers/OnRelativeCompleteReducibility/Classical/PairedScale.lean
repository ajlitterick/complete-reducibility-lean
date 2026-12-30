import AlgGroups.LinearAlgebra.Classical.ClassicalScaling
import Papers.OnRelativeCompleteReducibility.GL.Summands.BlockProjection
import Papers.OnRelativeCompleteReducibility.GL.Flags.Opposition

/-! # Hyperbolic cocharacters and their complementary thresholds -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open FlagParabolics

variable {k : Type u} [Field k] [IsAlgClosed k] {d : ℕ}
  {F D : Set (Submodule k (Fin d → k))} {U W : Submodule k (Fin d → k)}
  {K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin d)))}
  {H P Q : Subgroup (Pt k (Fin d))}

variable {c a : Cocharacter k (Spec[k] (GLHopf k (Fin d)))}
  {ρ σ : kˣ → Pt k (Fin d)} {x y : Pt k (Fin d)} {Z : Submodule k (Fin d → k)}

variable {J : ClassicalForm k (Fin d → k)} {m l : ℤ}
open Submodule

omit [IsAlgClosed k] in
lemma atUnit_neg (c : Cocharacter k (Spec[k] (GLHopf k (Fin d)))) (t : kˣ) :
    atUnit c.neg t = (atUnit c t)⁻¹ := by
  rw [atUnit, cocharEval_neg, map_inv, atUnit]

omit [IsAlgClosed k] in
lemma weightTail_anti (ρ : kˣ → Pt k (Fin d)) : Antitone (weightTail ρ) := by
  intro i j h
  exact span_mono fun _ ⟨p, hp, hv⟩ => ⟨p, h.trans hp, hv⟩

lemma weightTail_compl (c : Cocharacter k (Spec[k] (GLHopf k (Fin d)))) (m : ℤ) :
    IsCompl (weightTail (atUnit c) m) (weightTail (atUnit c.neg) (1-m)) := by
  obtain ⟨g, w, he⟩ := diagonalize c
  rw [(move (Spec.mapMulEquiv g)).isCompl_iff, move_weightTail, move_weightTail,
    ← cocharConj_neg, he, neg_cocharOfWeights, weightTail_weights, weightTail_weights]
  exact level_compl _ _

omit [IsAlgClosed k] in
lemma eq_of_compl_le {X Y : Submodule k (Fin d → k)}
    (hu : IsCompl U W) (hx : IsCompl X Y) (h1 : U ≤ X) (h2 : W ≤ Y) : X = U := by
  have h := Submodule.finrank_mono h2
  have h3 := finrank_add_eq_of_isCompl hu
  have h4 := finrank_add_eq_of_isCompl hx
  exact (eq_of_le_of_finrank_le h1 (by omega)).symm

def ScalesPair (J : ClassicalForm k (Fin d → k)) (U W : Submodule k (Fin d → k))
    (c : Cocharacter k (Spec[k] (GLHopf k (Fin d)))) : Prop :=
  ∀ t, J.Scales U W t (act (atUnit c t))

omit [IsAlgClosed k] in
lemma ScalesPair.neg (hs : ScalesPair J U W c) : ScalesPair J W U c.neg := by
  intro t
  rw [atUnit_neg]
  have hinv (v : Fin d → k) (a : kˣ) (h : act (atUnit c t) v = (a : k) • v) :
      act (atUnit c t)⁻¹ v = (a : k)⁻¹ • v := by
    apply (act (atUnit c t)).injective
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self,
      map_smul, h, inv_smul_smul₀ a.ne_zero]
  refine ⟨fun w hw => ?_, fun u hu => hinv u t ((hs t).1 _ hu), fun z hz => ?_⟩
  · simpa only [Units.val_inv_eq_inv_val, inv_inv] using
      hinv w t⁻¹ (by rw [Units.val_inv_eq_inv_val]; exact (hs t).2.1 w hw)
  · simpa using hinv z 1 (by simpa using (hs t).2.2 z ⟨hz.2, hz.1⟩)

omit [IsAlgClosed k] in
lemma exists_scale_cocharacter (hp : J.Paired U W) :
    ∃ c : Cocharacter k (Spec[k] (GLHopf k (Fin d))), ScalesPair J U W c := by
  let ρ (t : kˣ) : Pt k (Fin d) := act.symm (hp.scale t)
  have he (t : kˣ) : J.Scales U W t (act (ρ t)) := by
    unfold ρ
    rw [MulEquiv.apply_symm_apply]
    exact hp.scales t
  have hr : PowerSpanning ρ := by
    intro v _
    obtain ⟨u, hu, w, hw, z, hz, rfl⟩ := hp.decompose v
    apply add_mem
    · apply add_mem
      · exact subset_span ⟨1, fun t => by rw [zpow_one]; exact (he t).1 _ hu⟩
      · exact subset_span ⟨-1, fun t => by rw [zpow_neg_one]; exact (he t).2.1 _ hw⟩
    · exact subset_span ⟨0, fun t => by rw [zpow_zero, one_smul]; exact (he t).2.2 _ hz⟩
  obtain ⟨c, hc⟩ := hr.realize
  exact ⟨c, by unfold ScalesPair; rw [hc]; exact he⟩

omit [IsAlgClosed k] in
lemma ScalesPair.first_le (hs : ScalesPair J U W c) : U ≤ weightTail (atUnit c) 1 :=
  fun _ hv => subset_span ⟨1, le_rfl, fun t => by rw [zpow_one]; exact (hs t).1 _ hv⟩

omit [IsAlgClosed k] in
lemma ScalesPair.zero_le (hs : ScalesPair J U W c) (hp : J.Paired U W) :
    J.B.orthogonal U ≤ weightTail (atUnit c) 0 := by
  intro v hv
  obtain ⟨u, hu, z, hz, rfl⟩ := split_vector hp.comp v
  have hz' : z ∈ J.B.orthogonal U := by
    simpa only [add_sub_cancel_left] using (J.B.orthogonal U).sub_mem hv (hp.left.1 hu)
  exact add_mem (weightTail_anti _ (by decide : (0 : ℤ) ≤ 1) (hs.first_le hu))
    (subset_span ⟨0, le_rfl, fun t => by
      rw [zpow_zero, one_smul]; exact (hs t).2.2 _ ⟨hz', hz⟩⟩)

omit [IsAlgClosed k] in
lemma ScalesPair.last (hs : ScalesPair J U W c) (hp : J.Paired U W) (hm : m ≤ -1) :
    weightTail (atUnit c) m = ⊤ := by
  apply top_unique
  rw [← hp.comp'.sup_eq_top]
  refine sup_le ?_ ((hs.zero_le hp).trans (weightTail_anti _ (by omega)))
  exact fun _ hv => subset_span ⟨-1, hm, fun t => by
    rw [zpow_neg_one]; exact (hs t).2.1 _ hv⟩

lemma ScalesPair.steps (hs : ScalesPair J U W c) (hp : J.Paired U W) (hu : U ≠ ⊥) :
    steps (dynamicParabolic k _ c) = {U, J.B.orthogonal U} := by
  have h1 := eq_of_compl_le hp.comp (weightTail_compl c 1) hs.first_le
    (by simpa using hs.neg.zero_le hp.symm)
  have h0 := eq_of_compl_le hp.comp'.symm (weightTail_compl c 0) (hs.zero_le hp)
    (by simpa using hs.neg.first_le)
  have ht := hp.left.orthogonal_ne_top hu
  ext X
  rw [steps_weightTail]
  constructor
  · rintro ⟨hb, ht', i, rfl⟩
    by_cases h : i ≤ -1
    · exact (ht' (hs.last hp h)).elim
    by_cases h' : 1 < i
    · have hd := (weightTail_compl c i).inf_eq_bot
      rw [hs.neg.last hp.symm (by omega), inf_top_eq] at hd
      exact (hb hd).elim
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> simp [h0, h1]
  · rintro (rfl|he)
    · exact ⟨hu, fun he => ht (top_unique (he.ge.trans hp.left.1)), 1, h1.symm⟩
    · change X = J.B.orthogonal U at he
      subst X
      exact ⟨fun he => hu (bot_unique (hp.left.1.trans he.le)), ht, 0, h0.symm⟩

end AlgebraicGeometry.GroupScheme.«GL»
