import Papers.OnRelativeCompleteReducibility.GL.Flags.FlagTest
import Papers.OnRelativeCompleteReducibility.GL.Flags.EigenFlag
import Papers.OnRelativeCompleteReducibility.Parabolics.Levis.LeviWitness
import Papers.OnRelativeCompleteReducibility.Parabolics.Tori.MinimalTori

/-! # Corollary 1.5, including the simultaneous eigenspace criterion -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open FlagParabolics

variable {k : Type u} [Field k] [IsAlgClosed k] {d : ℕ}
  {F D : Set (Submodule k (Fin d → k))} {U W : Submodule k (Fin d → k)}
  {K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin d)))}
  {H P Q : Subgroup (Pt k (Fin d))}

variable {S : Subgroup (Pt k (Fin d))}

lemma eigen_stable_of_maxTorus
    (hs : IsMaxTorusOf k _ (K.centralizerOfPoints H) S) : Stable H (eigenBlocks S) :=
  stable_eigenBlocks (isMinimalRelativeLevi_iff_centralizer_maxTorus.mpr
    ⟨S, hs, rfl⟩).1.2

/-- At a maximal stable flag, the local Levi test is exactly the
eigenspace condition, even if K is not reductive. -/
theorem MaximalStable.torus_iff (hf : MaximalStable K H F) :
    (∃ S, IsMaxTorusOf k _ (K.centralizerOfPoints H) S ∧ GivesFlag (eigenBlocks S) F) ↔
      HasRelativeLeviContaining k _ K (flagStab F) H := by
  constructor
  · rintro ⟨S, hs, he⟩
    exact (hf.1.1.stab.witness_iff_centralizer (glHopf_isReductive k d)).mpr
      ⟨S, hs, stable_iff.mp (he.stable (stable_eigenBlocks le_rfl))⟩
  · intro h
    obtain ⟨P, hp, rfl⟩ := maximalStable_iff.mp hf
    rw [flagStab_steps hp.1.1.isRParabolic] at h
    obtain ⟨c, rfl, hh⟩ := h
    obtain ⟨S, hs, he⟩ := isMinimalRelativeLevi_iff_centralizer_maxTorus.mp
      ((hp.irreducibleInLevi hh).minimal hh)
    exact ⟨S, hs, givesFlag_of_centralizer _ he.symm⟩

/-- In the absence of reductivity test every maximal stable flag. -/
theorem relativeCR_iff_all_maximal_tori_flags :
    IsRelativelyGCompletelyReducible k _ K H ↔
      ∀ F, MaximalStable K H F →
        ∃ S, IsMaxTorusOf k _ (K.centralizerOfPoints H) S ∧ GivesFlag (eigenBlocks S) F := by
  rw [isRelativelyGCompletelyReducible_iff_forall_minimal (glHopf_isReductive k d)]
  constructor
  · intro h F hf
    apply hf.torus_iff.mpr
    obtain ⟨P, hp, rfl⟩ := maximalStable_iff.mp hf
    rw [flagStab_steps hp.1.1.isRParabolic]
    exact h P hp
  · intro h P hp
    have hf := maximalStable_iff.mpr ⟨P, hp, rfl⟩
    simpa only [flagStab_steps hp.1.1.isRParabolic] using hf.torus_iff.mp (h _ hf)

/-- Any prescribed maximal torus of the centraliser works when H is
relatively completely reducible and K is reductive. -/
theorem relativeCR_givesFlag (hk : K.IsReductive k)
    (h : IsRelativelyGCompletelyReducible k _ K H)
    (hs : IsMaxTorusOf k _ (K.centralizerOfPoints H) S) :
    ∃ F, MaximalStable K H F ∧ GivesFlag (eigenBlocks S) F := by
  have hm := isMinimalRelativeLevi_iff_centralizer_maxTorus.mpr ⟨S, hs, rfl⟩
  obtain ⟨c, hc⟩ := hm.1.1
  rw [hc] at hm
  have hg := glHopf_isReductive k d
  have hi := (hm.relativeCR_iff_irreducibleInLevi hg hk).mp h
  have hp := (isRelativelyIrreducibleInLevi_iff_minimal hg c hm.1.2).mp hi
  exact ⟨_, maximalStable_iff.mpr ⟨_, hp, rfl⟩, givesFlag_of_centralizer _ hc⟩

/-- Corollary 1.5(i) ↔ (iii). In the reverse direction the ordering
of the blocks need not be induced by a cocharacter of S. -/
theorem relativeCR_iff_eigenflag (hk : K.IsReductive k) :
    IsRelativelyGCompletelyReducible k _ K H ↔
      ∃ S, IsMaxTorusOf k _ (K.centralizerOfPoints H) S ∧ Stable H (eigenBlocks S) ∧
        ∃ F, GivesFlag (eigenBlocks S) F ∧ MaximalStable K H F := by
  have hg := glHopf_isReductive k d
  rw [isRelativelyGCompletelyReducible_iff_exists_minimal_partner hg hk]
  constructor
  · rintro ⟨P, hp, hq⟩
    have hf := maximalStable_iff.mpr ⟨P, hp, rfl⟩
    have hl := (hasRelativeLeviContaining_iff_exists_partner hp.1.2).mpr hq
    obtain ⟨S, hs, he⟩ := hf.torus_iff.mpr (by
      rw [flagStab_steps hp.1.1.isRParabolic]; exact hl)
    exact ⟨S, hs, eigen_stable_of_maxTorus hs, _, he, hf⟩
  · rintro ⟨S, hs, -, F, he, hf⟩
    have hl := hf.torus_iff.mp ⟨S, hs, he⟩
    obtain ⟨P, hp, rfl⟩ := maximalStable_iff.mp hf
    rw [flagStab_steps hp.1.1.isRParabolic] at hl
    exact ⟨_, hp, (hasRelativeLeviContaining_iff_exists_partner hp.1.2).mp hl⟩

/-- On relative complete reducibility, Corollary 1.5. -/
theorem corollary_1_5 (hk : K.IsReductive k) :
    List.TFAE [
      IsRelativelyGCompletelyReducible k _ K H,
      ∀ F, MinimalFlag K F → Stable H F →
        ∃ D, MinimalFlag K D ∧ Stable H D ∧ Opposite F D,
      ∃ S, IsMaxTorusOf k _ (K.centralizerOfPoints H) S ∧ Stable H (eigenBlocks S) ∧
        ∃ F, GivesFlag (eigenBlocks S) F ∧ MaximalStable K H F] := by
  tfae_have 1 ↔ 2 := relativeCR_iff_minimal_flags hk
  tfae_have 1 ↔ 3 := relativeCR_iff_eigenflag hk
  tfae_finish

end AlgebraicGeometry.GroupScheme.«GL»
