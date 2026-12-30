import Papers.OnRelativeCompleteReducibility.GL.Flags.SingleSteps
import Papers.OnRelativeCompleteReducibility.Parabolics.Compatibility

/-! # Gluing compatible allowed flags -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open FlagParabolics

variable {k : Type u} [Field k] [IsAlgClosed k] {d : ℕ}
  {F D : Set (Submodule k (Fin d → k))} {U W : Submodule k (Fin d → k)}
  {K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin d)))}
  {H P Q : Subgroup (Pt k (Fin d))}

/-- Any family of allowed subflags covering a flag realises it.
No reductivity of the acting group is needed. -/
theorem IsStepFlag.glue (hf : IsStepFlag F)
    (h : ∀ U ∈ F, ∃ D, Allowed K D ∧ D ⊆ F ∧ U ∈ D) : Allowed K F := by
  let B := {P : Subgroup (Pt k (Fin d)) | IsRelativeRParabolic k _ K P ∧ flagStab F ≤ P}
  have hg := glHopf_isReductive k d
  have he : flagStab F = sInf B := by
    refine le_antisymm (le_sInf fun _ hp => hp.2) ?_
    intro x hx U hu
    obtain ⟨D, hd, hsub, hud⟩ := h U hu
    exact Subgroup.mem_sInf.mp hx (flagStab D) ⟨hd.stab, flagStab_anti hsub⟩ U hud
  apply allowed_iff.mpr
  refine ⟨hf, ?_⟩
  rw [he]
  exact (isRelativeRParabolic_sInf_iff_pairwise hg (D := B) fun _ hp => hp.1).mpr
    fun _ hp _ hq => (hp.1.inf_of_ambient_le hg hq.1 hf.stabilizer.1 hp.2 hq.2).isRParabolic

theorem allowed_iff_minimal_cover :
    Allowed K F ↔ IsStepFlag F ∧ ∀ U ∈ F, ∃ D, MinimalFlag K D ∧ D ⊆ F ∧ U ∈ D := by
  refine ⟨fun h => ⟨h.flag, fun _ => h.minimal_through⟩, fun h => h.1.glue ?_⟩
  intro U hu
  obtain ⟨D, hd, hle, hud⟩ := h.2 U hu
  exact ⟨D, hd.1.1, hle, hud⟩

theorem SingleSteps.allowed_iff (h : SingleSteps K) :
    Allowed K F ↔ IsStepFlag F ∧ ∀ W ∈ F, Appears K W := by
  refine ⟨fun hf => ⟨hf.flag, fun _ hw => ⟨F, hf, hw⟩⟩, fun hf => hf.1.glue ?_⟩
  exact fun W hw => ⟨_, h W (hf.2 W hw), Set.singleton_subset_iff.mpr hw, rfl⟩

theorem singleSteps_iff_hereditary :
    SingleSteps K ↔ ∀ F, Allowed K F → ∀ D, D ⊆ F → Allowed K D := by
  constructor
  · intro h F hf D hd
    exact h.allowed_iff.mpr ⟨hf.flag.subflag hd, fun W hw => ⟨F, hf, hd hw⟩⟩
  · rintro h U ⟨F, hf, hu⟩
    exact h F hf {U} (Set.singleton_subset_iff.mpr hu)

end AlgebraicGeometry.GroupScheme.«GL»
