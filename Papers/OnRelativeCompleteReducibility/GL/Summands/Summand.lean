import Papers.OnRelativeCompleteReducibility.GL.Summands.Scaling

/-! # The flags of GL(U) embedded via a fixed complement, Lemma 4.5 -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open FlagParabolics

variable {k : Type u} [Field k] [IsAlgClosed k] {d : ℕ}
  {F D : Set (Submodule k (Fin d → k))} {U W : Submodule k (Fin d → k)}
  {K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin d)))}
  {H P Q : Subgroup (Pt k (Fin d))}

variable {X Z : Submodule k (Fin d → k)}

omit [IsAlgClosed k] in
lemma compl_containing (h : Disjoint W Z) : ∃ X, IsCompl W X ∧ Z ≤ X := by
  obtain ⟨C, hc⟩ := (W ⊔ Z).exists_isCompl
  refine ⟨Z ⊔ C, IsCompl.of_eq ?_ ?_, le_sup_left⟩
  · have he : (Z ⊔ C) ⊓ (W ⊔ Z) = Z := by
      rw [sup_inf_assoc_of_le C le_sup_right, hc.symm.inf_eq_bot, sup_bot_eq]
    apply le_bot_iff.mp
    calc
      _ ≤ W ⊓ ((Z ⊔ C) ⊓ (W ⊔ Z)) := le_inf inf_le_left (le_inf inf_le_right
        (inf_le_left.trans le_sup_left))
      _ = ⊥ := by rw [he, disjoint_iff.mp h]
  · rw [← sup_assoc, hc.sup_eq_top]

omit [IsAlgClosed k] in
lemma compl_inside (h : W ⊔ U = ⊤) : ∃ X, IsCompl X W ∧ X ≤ U := by
  obtain ⟨C, hc⟩ := (W ⊓ U).exists_isCompl
  refine ⟨C ⊓ U, IsCompl.of_eq ?_ ?_, inf_le_right⟩
  · rw [inf_assoc, inf_comm U W, hc.symm.inf_eq_bot]
  · have he : (W ⊓ U) ⊔ C ⊓ U = U := by
      rw [← sup_inf_assoc_of_le C inf_le_right, hc.sup_eq_top, top_inf_eq]
    apply top_unique
    rw [← h]
    apply sup_le le_sup_right
    exact he.ge.trans (sup_le (inf_le_left.trans le_sup_right) le_sup_left)

/-- A lower bound on K suffices to realise this pair of singleton flags. -/
lemma block_singletons (hk : ∀ x, BlockAction U Z x → x ∈ K.pointsSubgroup (baseSpec k))
    (hb : W ≠ ⊥) (ht : W ≠ ⊤) (hc : IsCompl W X) (hw : W ≤ U) (hx : Z ≤ X) :
    Allowed K {W} ∧ Allowed K {X} := by
  obtain ⟨c, he, hf, hh⟩ := scaling_pair hb ht hc
  obtain ⟨a, ha⟩ := K.exists_cocharacter_of_eval_mem c fun t => hk _ ((hh t).mono hw hx)
  exact ⟨⟨_, ⟨a, by rw [ha]⟩, he⟩, ⟨_, ⟨a.neg, by rw [K.cocharacter_neg, ha]⟩, hf⟩⟩

lemma block_singleton (hc : IsCompl U Z)
    (hk : ∀ x, BlockAction U Z x → x ∈ K.pointsSubgroup (baseSpec k))
    (hb : W ≠ ⊥) (ht : W ≠ ⊤) (hw : W ≤ U ∨ Z ≤ W) : Allowed K {W} := by
  rcases hw with hw|hw
  · obtain ⟨X, hx, hzx⟩ := compl_containing (hc.disjoint.mono_left hw)
    exact (block_singletons hk hb ht hx hw hzx).1
  · obtain ⟨X, hx, hxu⟩ := compl_inside (top_unique (hc.symm.sup_eq_top.ge.trans
      (sup_le_sup hw le_rfl)))
    have hxb : X ≠ ⊥ := fun he => ht (by simpa only [he, bot_sup_eq] using hx.sup_eq_top)
    have hxt : X ≠ ⊤ := fun he => hb (by simpa only [he, top_inf_eq] using hx.inf_eq_bot)
    exact (block_singletons hk hxb hxt hx hxu hw).2

/-- Lemma 4.5. The upper and lower bounds on K need only hold on points. -/
theorem lemma_4_5 (hc : IsCompl U Z)
    (hk : ∀ x, x ∈ K.pointsSubgroup (baseSpec k) ↔ BlockAction U Z x) :
    SingleSteps K := by
  intro W hw
  obtain ⟨F, hf, hu⟩ := hw
  obtain ⟨hb, ht⟩ := hf.flag.2 W hu
  exact block_singleton hc (fun x => (hk x).mpr) hb ht
    ((show Appears K W from ⟨_, hf, hu⟩).block fun x => (hk x).mp)

/-- Equation (4.6) with the endpoint convention made explicit. -/
theorem appears_block_iff (hc : IsCompl U Z)
    (hk : ∀ x, x ∈ K.pointsSubgroup (baseSpec k) ↔ BlockAction U Z x) :
    Appears K W ↔ W ≠ ⊥ ∧ W ≠ ⊤ ∧ (W ≤ U ∨ Z ≤ W) := by
  constructor
  · intro h
    have hw := h.block (fun x => (hk x).mp)
    obtain ⟨F, hf, hu⟩ := h
    exact ⟨(hf.flag.2 W hu).1, (hf.flag.2 W hu).2, hw⟩
  · rintro ⟨hb, ht, hw⟩
    exact (block_singleton hc (fun x => (hk x).mpr) hb ht hw).appears

/-- The entire flag description follows by gluing the singleton flags. -/
theorem allowed_block_iff (hc : IsCompl U Z)
    (hk : ∀ x, x ∈ K.pointsSubgroup (baseSpec k) ↔ BlockAction U Z x) :
    Allowed K F ↔ IsStepFlag F ∧ ∀ W ∈ F, W ≤ U ∨ Z ≤ W := by
  rw [(lemma_4_5 hc hk).allowed_iff]
  refine and_congr_right fun hf => forall_congr' fun W => forall_congr' fun hw => ?_
  rw [appears_block_iff hc hk]
  exact ⟨fun h => h.2.2, fun h => ⟨(hf.2 W hw).1, (hf.2 W hw).2, h⟩⟩

end AlgebraicGeometry.GroupScheme.«GL»
