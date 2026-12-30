import Papers.OnRelativeCompleteReducibility.GL.Summands.BlockAction
import Papers.OnRelativeCompleteReducibility.Diagonal.DiagonalSharp

/-! # Scaling either side of a prescribed splitting -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open FlagParabolics

variable {k : Type u} [Field k] {d : ℕ}
  {F D : Set (Submodule k (Fin d → k))} {U W : Submodule k (Fin d → k)}
  {K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin d)))}
  {H P Q : Subgroup (Pt k (Fin d))}

variable {X Z : Submodule k (Fin d → k)}

lemma BlockAction.mono {x : Pt k (Fin d)} (h : BlockAction W X x) (ha : W ≤ U) (hb : Z ≤ X) :
    BlockAction U Z x := ⟨fun z hz => h.1 z (hb hz), fun v => ha (h.2 v)⟩

lemma cut_action (w : Fin d → ℤ) (m : ℤ) (t : kˣ) :
    BlockAction (levelGE k w m) (levelGE k (-w) (1 - m))
      (Spec.mapMulEquiv (cocharEval (k := k)
        (cocharOfWeights k (fun i => if w i < m then 0 else 1)) t)) := by
  constructor
  · intro z hz
    ext i
    rw [act_eval]
    by_cases hi : w i < m
    · simp [hi]
    · rw [mem_levelGE.mp hz i (by simp only [Pi.neg_apply]; omega), mul_zero]
  · intro v i hi
    simp [act_eval, hi]

/-- Both singleton flags arise from the signs of a cocharacter which
scales W and fixes X. First choose simultaneous coordinates, then
replace the first weight by an indicator. -/
theorem scaling_pair (hb : W ≠ ⊥) (ht : W ≠ ⊤) (hc : IsCompl W X) :
    ∃ c : Cocharacter k (Spec[k] (GLHopf k (Fin d))),
      steps (dynamicParabolic k _ c) = {W} ∧ steps (dynamicParabolic k _ c.neg) = {X} ∧
      ∀ t : kˣ, BlockAction W X (Spec.mapMulEquiv (cocharEval (k := k) c t)) := by
  have hxb : X ≠ ⊥ := fun he => ht (by simpa only [he, sup_bot_eq] using hc.sup_eq_top)
  have hxt : X ≠ ⊤ := fun he => hb (by simpa only [he, inf_top_eq] using hc.inf_eq_bot)
  have hw := (flag_singleton hb ht).stabilizer
  have hx := (flag_singleton hxb hxt).stabilizer
  obtain ⟨g, w, v, hp, hq⟩ := pair_coordinates hw.1 hx.1
  let a := Spec.mapMulEquiv g
  have h1 := (move_mem_steps a).mpr (hw.2.ge (Set.mem_singleton W))
  have h2 := (move_mem_steps a).mpr (hx.2.ge (Set.mem_singleton X))
  unfold a at h1 h2
  rw [hp, steps_weights] at h1
  rw [hq, steps_weights] at h2
  obtain ⟨hwb, hwt, m, hm⟩ := h1
  obtain ⟨hvb, hvt, l, hl⟩ := h2
  have hc' := (move a).isCompl_iff.mp hc
  unfold a at hc'
  rw [hm, hl] at hc'
  have he := hl.trans (level_compl_unique w v m l hc')
  rw [hm] at hwb hwt
  rw [he] at hvb hvt
  let z (i) : ℤ := if w i < m then 0 else 1
  have changeBasis (u : Fin d → ℤ) (B : Submodule k (Fin d → k))
      (hs : steps (dynamicParabolic k _ (cocharOfWeights k u)) = {move a B}) :
      steps (dynamicParabolic k _ (cocharConj g⁻¹ (cocharOfWeights k u))) = {B} := by
    rw [← parabolic_conj, map_inv]
    ext V
    rw [← show move a⁻¹ (move a V) = V by rw [← move_mul, inv_mul_cancel, move_one],
      move_mem_steps, hs, Set.mem_singleton_iff, (move a).injective.eq_iff, ← move_mul,
      inv_mul_cancel, move_one, Set.mem_singleton_iff]
  refine ⟨cocharConj g⁻¹ (cocharOfWeights k z), changeBasis z W ?_, ?_, ?_⟩
  · unfold a
    rw [hm]
    exact steps_binary (a := 0) (b := 1) (by decide) (fun _ => rfl) hwb hwt
  · rw [cocharConj_neg, neg_cocharOfWeights]
    apply changeBasis
    unfold a
    rw [he]
    refine steps_binary (a := -1) (b := 0) (by decide) ?_ hvb hvt
    intro i
    simp only [Pi.neg_apply, z]
    split_ifs <;> omega
  · intro t
    simp only [cocharEval_cocharConj, map_mul, map_inv]
    have hh := cut_action (k := k) w m t
    rw [← hm, ← he] at hh
    have h' := (blockAction_conj (Spec.mapMulEquiv g)⁻¹ _).mpr hh
    rw [← move_mul, ← move_mul, inv_mul_cancel, move_one, move_one] at h'
    exact h'

end AlgebraicGeometry.GroupScheme.«GL»
