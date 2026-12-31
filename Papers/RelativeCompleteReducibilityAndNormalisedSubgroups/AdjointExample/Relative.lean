import CompleteReducibility.Relative.DiagonalWeights
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.AdjointExample.Vanishing

/-! # Relative irreducibility of the product of adjoint copies -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix TensorProduct
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.AdjointExample

open AlgebraicGeometry.GroupScheme.MatrixGroups

open «GL»

variable {k : Type u} [Field k] [IsAlgClosed k]
local notation "A₆" => GLHopf k IX
local notation "G₆" => Matrix.GeneralLinearGroup IX k
local notation "I" => matrixGroupIdeal k IX (actor k)
local notation "K" => ClosedSubgroupScheme.ofHopfIdeal k A₆ I

/-- View a concrete matrix subgroup as a subgroup of the scheme points. -/
noncomputable def geom (H : Subgroup G₆) : Subgroup (Pt k IX) :=
  H.map (ofMatrix k).toMonoidHom

omit [IsAlgClosed k] in
theorem geom_eq {H : Subgroup G₆} (hH : ConnectedReductive H) :
    geom H = (ClosedSubgroupScheme.ofHopfIdeal k A₆
      (matrixGroupIdeal k IX H)).pointsSubgroup (baseSpec k) := by
  ext x
  obtain ⟨g,rfl⟩ := (ofMatrix k).surjective x
  have he : ofMatrix k g ∈ geom H ↔ g ∈ H :=
    Subgroup.mem_map_iff_mem (ofMatrix k).injective
  rw [he]
  change g ∈ H ↔ affinePointsEquiv (GLHopf.glPoint g) ∈ _
  rw [mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal]
  exact ⟨fun h => killsIdeal_matrixGroupIdeal_of_mem h,hH.closed g⟩

variable [CharP k 2]

/-- Any cocharacter of the actor defining a parabolic containing the
whole product must be trivial. -/
theorem both_irreducible : IsRelativelyGIrreducible k A₆ K (geom (both k)) := by
  have : IsDomain (A₆ ⧸ I) := actor_reductive.domain
  apply isRelativelyGIrreducible_of_weight_test generates I actor_torus actor_maximal
  intro x hx y hp
  let g := GLHopf.pointsEquiv k k IX x
  have hg := actor_reductive.closed g (by rwa [glPoint_pointsEquiv])
  apply profile_vanishes y hg
  intro m hm
  apply (mem_dynamicParabolic_cocharOfWeights_iff k (profile y) _).mp
  have he : ofMatrix k g = Spec.mapMulEquiv x := by
    change Spec.mapMulEquiv (GLHopf.glPoint g) = _
    rw [glPoint_pointsEquiv]
  rw [map_mul,map_mul,map_inv,he]
  exact hp ⟨ofMatrix k m,⟨m,hm,rfl⟩,rfl⟩

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.AdjointExample
