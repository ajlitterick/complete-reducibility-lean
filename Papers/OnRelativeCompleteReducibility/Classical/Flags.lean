import Papers.OnRelativeCompleteReducibility.Classical.IsometricCuts
import Papers.OnRelativeCompleteReducibility.GL.Flags.FlagTest

/-! # All allowed flags and minimal flags for classical groups -/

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

/-- Only two conditions on cocharacters are used. They must preserve
the form and must include the scalings of opposite null pairs. -/
structure ClassicalActions (J : ClassicalForm k (Fin d → k))
    (K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin d)))) : Prop where
  respects : ∀ a, PreservesForm J (K.cocharacter k a)
  lifts : ∀ U W, J.Paired U W → ∀ c, ScalesPair J U W c →
    ∃ a, K.cocharacter k a = c

omit [IsAlgClosed k] in
lemma paired_opposite_iff {X Y : Submodule k (Fin d → k)}
    (hu : U ≤ X) (hw : W ≤ Y) :
    Opposite {U, X} {W, Y} ↔ IsCompl U Y ∧ IsCompl W X := by
  have aux {U X W Y : Submodule k (Fin d → k)} (hu : U ≤ X) (hw : W ≤ Y)
      (h : Opposite {U, X} {W, Y}) : IsCompl U Y := by
    obtain ⟨A, ha, h1⟩ := h.1 U (Set.mem_insert _ _)
    obtain ⟨B, hb, h2⟩ := h.2 Y (.inr rfl)
    have ha' : A ≤ Y := by rcases ha with rfl|he; exact hw; exact Eq.le he
    have hb' : U ≤ B := by rcases hb with rfl|he; exact le_rfl; exact hu.trans (Eq.ge he)
    exact ⟨h2.disjoint.symm.mono_left hb', h1.codisjoint.mono_right ha'⟩
  refine ⟨fun h => ⟨aux hu hw h, aux hw hu h.symm⟩, ?_⟩
  rintro ⟨h1, h2⟩
  constructor
  · rintro A (rfl|he)
    · exact ⟨Y, .inr rfl, h1⟩
    · exact ⟨W, .inl rfl, (show A = X from he).symm ▸ h2.symm⟩
  · rintro A (rfl|he)
    · exact ⟨X, .inr rfl, h2⟩
    · exact ⟨U, .inl rfl, (show A = Y from he).symm ▸ h1.symm⟩

namespace ClassicalActions
variable (h : ClassicalActions J K)
include h

lemma partner (hp : J.Paired U W) (hu : U ≠ ⊥) :
    IsRelativeParabolicPartner k _ K (flagStab {U, J.B.orthogonal U})
      (flagStab {W, J.B.orthogonal W}) := by
  have hw : W ≠ ⊥ := fun he => hp.left.orthogonal_ne_top hu
    (by simpa only [he, bot_sup_eq] using hp.comp'.sup_eq_top)
  obtain ⟨c, hs⟩ := exists_scale_cocharacter hp
  obtain ⟨a, ha⟩ := h.lifts _ _ hp _ hs
  refine ⟨a, ?_, ?_⟩
  · rw [ha, ← hs.steps hp hu, flagStab_steps ⟨c, rfl⟩]
  · rw [ha, ← hs.neg.steps hp.symm hw, flagStab_steps ⟨c.neg, rfl⟩]

lemma pair_allowed (hs : J.Null U) (hu : U ≠ ⊥) : Allowed K {U, J.B.orthogonal U} := by
  obtain ⟨W, hp⟩ := hs.paired
  obtain ⟨c, hc⟩ := exists_scale_cocharacter hp
  obtain ⟨a, ha⟩ := h.lifts _ _ hp _ hc
  exact ⟨_, ⟨a, congrArg (dynamicParabolic k _) ha.symm⟩, hc.steps hp hu⟩

lemma cover (hf : Allowed K F) (hw : W ∈ F) :
    ∃ U, J.Null U ∧ U ≠ ⊥ ∧ W ∈ ({U, J.B.orthogonal U} : Set _) ∧
      ({U, J.B.orthogonal U} : Set _) ⊆ F := by
  obtain ⟨P, ⟨a, rfl⟩, rfl⟩ := hf
  exact (h.respects a).pair_at hw

/-- Minima are the paired flags. Repeated middle steps occur once. -/
theorem minimal_iff :
    MinimalFlag K F ↔ ∃ U, J.Null U ∧ U ≠ ⊥ ∧ F = {U, J.B.orthogonal U} := by
  constructor
  · intro hf
    obtain ⟨W, hw⟩ := hf.1.2
    obtain ⟨U, hs, hu, -, he⟩ := h.cover hf.1.1 hw
    exact ⟨U, hs, hu, le_antisymm
      (hf.2 ⟨h.pair_allowed hs hu, ⟨U, Set.mem_insert _ _⟩⟩ he) he⟩
  · rintro ⟨U, hs, hu, rfl⟩
    refine ⟨⟨h.pair_allowed hs hu, ⟨U, Set.mem_insert _ _⟩⟩, ?_⟩
    rintro E ⟨he, ⟨A, ha⟩⟩ hsub
    obtain ⟨W, hw, -, -, hle⟩ := h.cover he ha
    suffices W = U by rwa [this] at hle
    rcases hsub (hle (Set.mem_insert _ _)) with heq|heq
    · exact heq
    · change W = J.B.orthogonal U at heq
      rcases hsub (hle (.inr rfl)) with hh|hh
      · exact le_antisymm (hw.1.trans (Eq.le hh)) (hs.1.trans heq.ge)
      · exact hw.orthogonal_injective hs hh

/-- This also proves the converse flag description, by gluing. -/
theorem allowed_iff_pairs :
    Allowed K F ↔ IsStepFlag F ∧ ∀ W ∈ F, ∃ U, J.Null U ∧ U ≠ ⊥ ∧
      W ∈ ({U, J.B.orthogonal U} : Set _) ∧ ({U, J.B.orthogonal U} : Set _) ⊆ F := by
  refine ⟨fun hf => ⟨hf.flag, fun _ => h.cover hf⟩, fun hf => hf.1.glue ?_⟩
  intro W hw
  obtain ⟨U, hs, hu, hm, he⟩ := hf.2 W hw
  exact ⟨_, h.pair_allowed hs hu, he, hm⟩

end ClassicalActions

end AlgebraicGeometry.GroupScheme.«GL»
