import Papers.OnRelativeCompleteReducibility.GL.Flags.SingleSteps
import Papers.OnRelativeCompleteReducibility.GL.Flags.FlagTest

/-! # The complement test, its scope and its obstruction -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open FlagParabolics

variable {k : Type u} [Field k] {d : ℕ}
  {F D : Set (Submodule k (Fin d → k))} {U W : Submodule k (Fin d → k)}
  {K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin d)))}
  {H P Q : Subgroup (Pt k (Fin d))}

def ComplementTest (K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin d))))
    (H : Subgroup (Pt k (Fin d))) : Prop :=
  ∀ U, Appears K U → Stable H {U} → ∃ W, Appears K W ∧ Stable H {W} ∧ IsCompl U W

lemma Stable.subfamily (h : Stable H F) (hd : D ⊆ F) : Stable H D :=
  fun _ hw => h _ (hd hw)

lemma opposite_singleton : Opposite ({U} : Set (Submodule k (Fin d → k))) {W} ↔ IsCompl U W := by
  simp only [Opposite, Set.forall_mem_singleton, Set.exists_mem_singleton]
  exact ⟨And.left, fun h => ⟨h, h.symm⟩⟩

/-- Without assumptions on K, every step in a stable allowed flag
has an H-stable complement in a stable allowed flag. -/
theorem complement_of_stable_flag (h : IsRelativelyGCompletelyReducible k _ K H)
    (hf : Allowed K F) (hs : Stable H F) (hu : U ∈ F) :
    ∃ W, Appears K W ∧ Stable H {W} ∧ IsCompl U W := by
  obtain ⟨P, hp, rfl⟩ := hf
  obtain ⟨Q, hq, hh⟩ := isRelativelyGCompletelyReducible_iff_exists_partner.mp h P hp
    ((stable_steps_iff hp.isRParabolic).mp hs)
  have ho := (opposite_iff_commonLevi hp.isRParabolic hq.right.isRParabolic).mpr
    ⟨hq.isRLeviOf_left, hq.isRLeviOf_right⟩
  obtain ⟨W, hw, hc⟩ := ho.1 U hu
  exact ⟨W, ⟨_, ⟨Q, hq.right, rfl⟩, hw⟩,
    ((stable_steps_iff hq.right.isRParabolic).mpr hh).subfamily
      (Set.singleton_subset_iff.mpr hw), hc⟩

/-- The forward implication needs only the stable steps to occur in
stable flags. They need not occur alone. -/
theorem complementTest_of_lifts (h : IsRelativelyGCompletelyReducible k _ K H)
    (hl : ∀ U, Appears K U → Stable H {U} →
      ∃ F, Allowed K F ∧ Stable H F ∧ U ∈ F) : ComplementTest K H := by
  intro U hu hs
  obtain ⟨F, hf, hh, huf⟩ := hl U hu hs
  exact complement_of_stable_flag h hf hh huf

section Geometric

variable [IsAlgClosed k]

/-- Corollary 1.6 with the singleton hypothesis restricted to the
subspaces which H actually preserves. -/
theorem relativeCR_iff_complements_local (hk : K.IsReductive k)
    (hl : ∀ U, Appears K U → Stable H {U} → Allowed K {U}) :
    IsRelativelyGCompletelyReducible k _ K H ↔ ComplementTest K H := by
  refine ⟨fun h => complementTest_of_lifts h fun U hu hs => ⟨_, hl U hu hs, hs, rfl⟩, ?_⟩
  intro h
  apply (relativeCR_iff_minimal_flags hk).mpr
  intro F hf hs
  obtain ⟨U, hu⟩ := hf.1.2
  have hsub := Set.singleton_subset_iff.mpr hu
  have hau : Appears K U := ⟨F, hf.1.1, hu⟩
  have hsu := hs.subfamily hsub
  have he : F = {U} := Set.Subset.antisymm
    (hf.2 ⟨hl U hau hsu, Set.singleton_nonempty _⟩ hsub) hsub
  obtain ⟨W, hw, hsw, hc⟩ := h U hau hsu
  rw [he]
  exact ⟨_, (hl W hw hsw).minimal_singleton, hsw, opposite_singleton.mpr hc⟩

theorem corollary_1_6 (hk : K.IsReductive k)
    (hm : ∀ F, MinimalFlag K F →
      MinimalFlag (ClosedSubgroupScheme.top (Spec[k] (GLHopf k (Fin d)))) F) :
    IsRelativelyGCompletelyReducible k _ K H ↔ ComplementTest K H :=
  relativeCR_iff_complements_local hk fun U hu _ => singleSteps_iff.mpr hm U hu

end Geometric

/-- A missing singleton makes the full stabiliser relatively irreducible,
and it has no invariant complement at all. -/
theorem missing_singleton (hb : U ≠ ⊥) (ht : U ≠ ⊤) (hn : ¬ Allowed K {U}) :
    IsRelativelyGIrreducible k _ K (flagStab {U}) ∧
      ∀ W, Stable (flagStab {U}) {W} → ¬ IsCompl U W := by
  have hf := (flag_singleton hb ht).stabilizer
  constructor
  · intro c hc
    by_contra hne
    have he := le_antisymm ((maximal_ambient_singleton hb ht).2 ⟨⟨K.cocharacter k c, rfl⟩, hne⟩ hc) hc
    exact hn ⟨_, ⟨c, rfl⟩, by rw [he, hf.2]⟩
  · intro W hw hc
    have hwb : W ≠ ⊥ := fun he => ht (by simpa only [he, sup_bot_eq] using hc.sup_eq_top)
    have hwt : W ≠ ⊤ := fun he => hb (by simpa only [he, inf_top_eq] using hc.inf_eq_bot)
    have hm : W ∈ steps (flagStab {U}) := ⟨hwb, hwt, hw W rfl⟩
    rw [hf.2, Set.mem_singleton_iff] at hm
    exact hb (by simpa only [hm, inf_idem] using hc.inf_eq_bot)

/-- Remark 4.4 gives the sharp uniform hypothesis, also for nonreductive K. -/
theorem singleSteps_iff_uniform :
    SingleSteps K ↔ ∀ H, IsRelativelyGCompletelyReducible k _ K H → ComplementTest K H := by
  constructor
  · intro hs H h U hu hh
    exact complement_of_stable_flag h (hs U hu) hh rfl
  · intro h U hu
    by_contra hn
    obtain ⟨F, hf, hm⟩ := hu
    obtain ⟨hb, ht⟩ := hf.flag.2 _ hm
    obtain ⟨hi, hnc⟩ := missing_singleton hb ht hn
    obtain ⟨W, -, hw, hc⟩ := h _ hi.isRelativelyGCompletelyReducible U
      ⟨F, hf, hm⟩ (stable_iff.mpr le_rfl)
    exact hnc W hw hc

end AlgebraicGeometry.GroupScheme.«GL»
