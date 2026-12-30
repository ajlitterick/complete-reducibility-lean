import Papers.OnRelativeCompleteReducibility.GL.Flags.Family
import Papers.OnRelativeCompleteReducibility.Parabolics.Maximal.ParabolicFaces

/-! # Single steps, Corollaries 4.1 and 4.2 -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open FlagParabolics

variable {k : Type u} [Field k] {d : ℕ}
  {F D : Set (Submodule k (Fin d → k))} {U W : Submodule k (Fin d → k)}
  {K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin d)))}
  {H P Q : Subgroup (Pt k (Fin d))}

def Appears (K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin d))))
    (U : Submodule k (Fin d → k)) : Prop :=
  ∃ F, Allowed K F ∧ U ∈ F

def SingleSteps (K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin d)))) : Prop :=
  ∀ U, Appears K U → Allowed K {U}

lemma flag_singleton (hb : U ≠ ⊥) (ht : U ≠ ⊤) :
    IsStepFlag ({U} : Set (Submodule k (Fin d → k))) :=
  ⟨by simp, by simpa only [Set.forall_mem_singleton] using And.intro hb ht⟩

lemma Allowed.appears (h : Allowed K {U}) : Appears K U := ⟨_, h, rfl⟩

lemma Allowed.minimal_singleton (h : Allowed K {U}) : MinimalFlag K {U} := by
  refine ⟨⟨h, Set.singleton_nonempty _⟩, ?_⟩
  rintro D ⟨-, W, hw⟩ hd
  exact Set.singleton_subset_iff.mpr ((Set.mem_singleton_iff.mp (hd hw)) ▸ hw)

lemma minimalFlag_top_iff :
    MinimalFlag (ClosedSubgroupScheme.top (Spec[k] (GLHopf k (Fin d)))) F ↔
      IsStepFlag F ∧ ∃ U, F = {U} := by
  constructor
  · intro h
    obtain ⟨U, hu⟩ := h.1.2
    have hs := Set.singleton_subset_iff.mpr hu
    exact ⟨h.1.1.flag, U, Set.Subset.antisymm
      (h.2 ⟨allowed_top.mpr (h.1.1.flag.subflag hs), Set.singleton_nonempty U⟩ hs) hs⟩
  · rintro ⟨h, U, rfl⟩
    exact (allowed_top.mpr h).minimal_singleton

lemma maximal_ambient_singleton (hb : U ≠ ⊥) (ht : U ≠ ⊤) :
    Maximal (fun P : Subgroup (Pt k (Fin d)) => IsRParabolic k _ P ∧ P ≠ ⊤)
      (flagStab {U}) := by
  have hf := flag_singleton hb ht
  have hm := (allowed_top.mpr hf).minimal_singleton
  obtain ⟨P, hp, he⟩ := minimalFlag_iff.mp hm
  rw [← he, flagStab_steps hp.isRelativeRParabolic.isRParabolic]
  simpa only [IsMaximalRelativeRParabolic, isRelativeRParabolic_top_iff] using hp

variable [IsAlgClosed k]

/-- Corollary 4.1 without a reductivity assumption on K. -/
theorem Allowed.minimal_through (hf : Allowed K F) (hu : U ∈ F) :
    ∃ D, MinimalFlag K D ∧ D ⊆ F ∧ U ∈ D := by
  have := isDomain_glHopf k d
  obtain ⟨hb, ht⟩ := hf.flag.2 _ hu
  have hq := (flag_singleton hb ht).stabilizer
  obtain ⟨M, hm, hle, hm'⟩ := hf.stab.exists_maximal_le_of_maximal_ambient
    (glHopf_isReductive k d) (maximal_ambient_singleton hb ht)
    (flagStab_anti (Set.singleton_subset_iff.mpr hu))
  refine ⟨steps M, minimalFlag_iff.mpr ⟨M, hm, rfl⟩,
    (steps_anti hle).trans hf.flag.stabilizer.2.le, ?_⟩
  exact steps_anti hm' (hq.2.ge (Set.mem_singleton U))

theorem appears_iff_minimal : Appears K U ↔ ∃ F, MinimalFlag K F ∧ U ∈ F := by
  constructor
  · rintro ⟨F, hf, hu⟩
    obtain ⟨D, hd, -, hu'⟩ := hf.minimal_through hu
    exact ⟨D, hd, hu'⟩
  · rintro ⟨F, hf, hu⟩
    exact ⟨F, hf.1.1, hu⟩

omit [IsAlgClosed k] in
lemma SingleSteps.singleton (hs : SingleSteps K) (hf : MinimalFlag K F) :
    ∃ U, F = {U} := by
  obtain ⟨U, hu⟩ := hf.1.2
  have h := (Set.singleton_subset_iff.mpr hu)
  exact ⟨U, Set.Subset.antisymm (hf.2 ⟨hs U ⟨F, hf.1.1, hu⟩, Set.singleton_nonempty _⟩ h) h⟩

/-- Corollary 4.2 for arbitrary closed K. -/
theorem singleSteps_iff : SingleSteps K ↔
    ∀ F, MinimalFlag K F →
      MinimalFlag (ClosedSubgroupScheme.top (Spec[k] (GLHopf k (Fin d)))) F := by
  constructor
  · exact fun hs _ hf => minimalFlag_top_iff.mpr ⟨hf.1.1.flag, hs.singleton hf⟩
  · intro h U hu
    obtain ⟨F, hf, hu'⟩ := appears_iff_minimal.mp hu
    obtain ⟨-, W, rfl⟩ := minimalFlag_top_iff.mp (h F hf)
    obtain rfl := Set.mem_singleton_iff.mp hu'
    exact hf.1.1

end AlgebraicGeometry.GroupScheme.«GL»
