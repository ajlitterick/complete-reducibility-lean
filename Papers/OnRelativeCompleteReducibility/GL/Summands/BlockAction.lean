import AlgGroups.Structure.Classical.BlockAction
import Papers.OnRelativeCompleteReducibility.GL.Flags.Glue
import Papers.OnRelativeCompleteReducibility.Parabolics.Units.UnitSeparation

/-! # Cocharacters supported on one summand -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open FlagParabolics

variable {k : Type u} [Field k] [IsAlgClosed k] {d : ℕ}
  {F D : Set (Submodule k (Fin d → k))} {U W : Submodule k (Fin d → k)}
  {K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin d)))}
  {H P Q : Subgroup (Pt k (Fin d))}

variable {Z : Submodule k (Fin d → k)}

/-- Upper bound on the possible steps. It needs only one inclusion
of point groups, without assuming complementarity. -/
lemma Appears.block (h : Appears K W)
    (hk : ∀ x ∈ K.pointsSubgroup (baseSpec k), BlockAction U Z x) : W ≤ U ∨ Z ≤ W := by
  obtain ⟨_, ⟨_, ⟨c, rfl⟩, rfl⟩, hw⟩ := h
  obtain ⟨g, w, he⟩ := diagonalize (K.cocharacter k c)
  let x := Spec.mapMulEquiv g
  have hm := (move_mem_steps x).mpr hw
  unfold x at hm
  rw [parabolic_conj, he, steps_weights] at hm
  obtain ⟨-, -, m, hm⟩ := hm
  rw [← (move x).le_iff_le, ← (move x).le_iff_le (x := Z)]
  unfold x
  rw [hm]
  apply block_cut
  intro t
  rw [← he, cocharEval_cocharConj, map_mul, map_mul, map_inv, blockAction_conj]
  exact hk _ (mapMulEquiv_cocharEval_mem K c t)

end AlgebraicGeometry.GroupScheme.«GL»
