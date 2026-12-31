import AlgGroups.Structure.MatrixGroup.ParameterMorphism
import AlgGroups.Structure.Radical.ConnectedImage

/-! # Closed connected reductive subgroups from regular matrix parametrisations -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix TensorProduct
universe u
namespace AlgebraicGeometry.GroupScheme.MatrixGroups

variable {k Γ : Type u} [Field k] [IsAlgClosed k] [Group Γ]
  {n : Type} [Fintype n] [DecidableEq n]
local notation:max "A" => GLHopf k n
local notation:max "pull" f:max => kPointsPullHom (k := k) f

/-- The matrix subgroup is closed on k-points, with connected reductive
reduced subgroup scheme. -/
structure ConnectedReductive (H : Subgroup (Matrix.GeneralLinearGroup n k)) : Prop where
  domain : IsDomain (A ⧸ matrixGroupIdeal k n H)
  reductive : IsReductive k (Spec[k] (A ⧸ matrixGroupIdeal k n H))
  closed : ∀ g, KillsIdeal k A (matrixGroupIdeal k n H) (GLHopf.glPoint g) → g ∈ H

namespace Parameter

theorem connected_reductive (P : Parameter k Γ) (ρ : Γ →* Matrix.GeneralLinearGroup n k)
    (hρ : ∀ i j, P.Regular fun x => (ρ x).val i j) :
    ConnectedReductive ρ.range := by
  obtain ⟨f,hf⟩ := P.morphism ρ hρ
  have hh : matrixPoints k n ρ.range = (pull f).range := by
    ext y
    constructor
    · rintro ⟨_,⟨a,rfl⟩,rfl⟩
      obtain ⟨g,rfl⟩ := P.surjective a
      exact ⟨g,hf g⟩
    · rintro ⟨x,rfl⟩
      exact ⟨_,⟨P.pt x,rfl⟩,(hf x).symm⟩
  obtain ⟨hd,hr,hp⟩ := connected_reductive_image P.reductive f hh
  refine ⟨hd,hr,fun g hg => ?_⟩
  obtain ⟨t,ht,he⟩ := hp.le ((mem_killSubgroup_iff _ _).mpr hg)
  exact (show t = g from GLHopf.glPoint_injective he) ▸ ht

end Parameter

end AlgebraicGeometry.GroupScheme.MatrixGroups
