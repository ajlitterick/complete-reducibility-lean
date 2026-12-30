import Papers.OnRelativeCompleteReducibility.GL.Flags.AllDimensions
import AlgGroups.Structure.Borel.BorelMinimal
import AlgGroups.Structure.Classical.Linear

/-! # Borel ideals of GL and complete flags -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open FlagParabolics

variable {k : Type u} [Field k] [IsAlgClosed k] {d : ℕ}
  {F D : Set (Submodule k (Fin d → k))} {U W : Submodule k (Fin d → k)}
  {K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin d)))}
  {H P Q : Subgroup (Pt k (Fin d))}

theorem borel_iff_complete (c : Cocharacter k (Spec[k] (GLHopf k (Fin d)))) :
    IsBorelIdeal k _ (dynamicParabolicIdeal k _ c) ↔
      AllDimensions (steps (dynamicParabolic k _ c)) :=
  (borel_iff_minimal_parabolic (glHopf_isReductive k d) c).trans
    (minimal_parabolic_field ⟨c,rfl⟩)

end AlgebraicGeometry.GroupScheme.«GL»
