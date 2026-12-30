import Papers.OnRelativeCompleteReducibility.GL.Flags.Family
import Papers.OnRelativeCompleteReducibility.GL.Flags.Opposition
import Papers.OnRelativeCompleteReducibility.Parabolics.Levis.MinimalPairs

/-! # Corollary 1.5, the minimal flag test -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open FlagParabolics

variable {k : Type u} [Field k] [IsAlgClosed k] {d : ℕ}
  {F D : Set (Submodule k (Fin d → k))} {U W : Submodule k (Fin d → k)}
  {K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin d)))}
  {H P Q : Subgroup (Pt k (Fin d))}

/-- With K arbitrary, also ask that the stabilisers share a maximal torus of K°. -/
theorem relativeCR_iff_minimal_flags_torus :
    IsRelativelyGCompletelyReducible k _ K H ↔
      ∀ F, MinimalFlag K F → Stable H F →
        ∃ D, MinimalFlag K D ∧ Stable H D ∧ Opposite F D ∧
          ContainsMaxTorusOf k _ K (flagStab F ⊓ flagStab D) := by
  have := isDomain_glHopf k d
  have hg := glHopf_isReductive k d
  rw [isRelativelyGCompletelyReducible_iff_maximal_partner hg]
  constructor
  · intro h F hf hs
    obtain ⟨P, hp, rfl⟩ := minimalFlag_iff.mp hf
    have hp' := hp.isRelativeRParabolic.isRParabolic
    obtain ⟨Q, hq, hh⟩ := h P hp ((stable_steps_iff hp').mp hs)
    have hq' := hq.right.isRParabolic
    refine ⟨_, minimalFlag_iff.mpr ⟨Q, hq.isMaximal hg hp, rfl⟩,
      (stable_steps_iff hq').mpr hh, (opposite_iff_commonLevi hp' hq').mpr
        ⟨hq.isRLeviOf_left, hq.isRLeviOf_right⟩, ?_⟩
    rw [flagStab_steps hp', flagStab_steps hq']
    exact hq.containsMaxTorusOf
  · intro h P hp hh
    have hp' := hp.isRelativeRParabolic.isRParabolic
    obtain ⟨D, hd, hs, ho, ht⟩ := h _ (minimalFlag_iff.mpr ⟨P, hp, rfl⟩)
      ((stable_steps_iff hp').mpr hh)
    obtain ⟨Q, hq, rfl⟩ := minimalFlag_iff.mp hd
    have hq' := hq.isRelativeRParabolic.isRParabolic
    rw [flagStab_steps hp', flagStab_steps hq'] at ht
    obtain ⟨hl, hr⟩ := (opposite_iff_commonLevi hp' hq').mp ho
    exact ⟨Q, (isRelativeParabolicPartner_iff_common_levi_and_maxTorus hg
      hp.isRelativeRParabolic).mpr ⟨hl, hr, ht⟩, (stable_steps_iff hq').mp hs⟩

/-- Corollary 1.5(i) ↔ (ii). No closedness of H or containment in K. -/
theorem relativeCR_iff_minimal_flags (hk : K.IsReductive k) :
    IsRelativelyGCompletelyReducible k _ K H ↔
      ∀ F, MinimalFlag K F → Stable H F →
        ∃ D, MinimalFlag K D ∧ Stable H D ∧ Opposite F D := by
  rw [relativeCR_iff_minimal_flags_torus]
  constructor
  · intro h F hf hs
    obtain ⟨D, hd, hh, ho, -⟩ := h F hf hs
    exact ⟨D, hd, hh, ho⟩
  · intro h F hf hs
    obtain ⟨D, hd, hh, ho⟩ := h F hf hs
    exact ⟨D, hd, hh, ho, hf.1.1.stab.containsMaxTorusOf_inf hk hd.1.1.stab⟩

/-- Alternatively take any one maximal H-stable flag and test it alone. -/
theorem MaximalStable.relativeCR_iff (hf : MaximalStable K H F) (hk : K.IsReductive k) :
    IsRelativelyGCompletelyReducible k _ K H ↔
      ∃ D, MaximalStable K H D ∧ Opposite F D := by
  obtain ⟨P, hp, rfl⟩ := maximalStable_iff.mp hf
  have hg := glHopf_isReductive k d
  constructor
  · intro h
    obtain ⟨Q, hq, hh⟩ := isRelativelyGCompletelyReducible_iff_exists_partner.mp h P hp.1.1 hp.1.2
    exact ⟨_, maximalStable_iff.mpr ⟨Q, hq.isMinimalOvergroup hg hp hh, rfl⟩,
      (opposite_iff_partner hk hp.1.1 hq.right).mpr hq⟩
  · rintro ⟨D, hd, ho⟩
    obtain ⟨Q, hq, rfl⟩ := maximalStable_iff.mp hd
    exact (isRelativelyGCompletelyReducible_iff_exists_minimal_partner hg hk).mpr
      ⟨P, hp, Q, (opposite_iff_partner hk hp.1.1 hq.1.1).mp ho, hq.1.2⟩

end AlgebraicGeometry.GroupScheme.«GL»
