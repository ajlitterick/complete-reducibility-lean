import Papers.OnRelativeCompleteReducibility.G2.GroundField.GroundIdeal
import Papers.OnRelativeCompleteReducibility.Rationality.Descent.ExtendedIdeal
import Papers.OnRelativeCompleteReducibility.G2.GroundField.Representatives
import Papers.OnRelativeCompleteReducibility.G2.Roots.Dynkin

/-! # Points, cocharacters and the geometric fibre of the ground model -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme AlgebraicGeometry.GroupScheme.«GL»
open WithConv Polynomial
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace SplitG2

variable {F k : Type u} [Field F] [Field k] [Algebra F k]

theorem extends_ground [Infinite k] :
    ExtendsIdeal (scalarEquiv F k (Fin 7)) (groundIdeal F) (formIdeal k) :=
  extend_groundIdeal

variable (F k) in
noncomputable def groundEquiv [Infinite k] :
    (GLHopf k (Fin 7) ⧸ formIdeal k) ≃ₐc[k] k ⊗[F] (GLHopf F (Fin 7) ⧸ groundIdeal F) :=
  (extends_ground (F := F) (k := k)).equiv

variable (F) in
theorem ground_domain [IsAlgClosed k] :
    IsDomain (k ⊗[F] (GLHopf F (Fin 7) ⧸ groundIdeal F)) := by
  have : Infinite k := IsAlgClosed.instInfinite
  exact (groundEquiv F k).symm.toAlgEquiv.toMulEquiv.isDomain _

variable (F) in
theorem ground_reductive [IsAlgClosed k] :
    IsReductive k (Spec[k] (k ⊗[F] (GLHopf F (Fin 7) ⧸ groundIdeal F))) := by
  have : Infinite k := IsAlgClosed.instInfinite
  have := ground_domain (k := k) F
  exact isReductive_of_bialgEquiv (groundEquiv F k).symm reductive

theorem extendPoint_ground [Infinite k] (g : Pt F (Fin 7)) :
    extendPoint k g ∈ (splitGroup k).pointsSubgroup (baseSpec k) ↔
      g ∈ (groundGroup F).pointsSubgroup (baseSpec F) := by
  obtain ⟨p,rfl⟩ := (Spec.mapMulEquiv (R := F) (S := GLHopf F (Fin 7)) (T := F)).surjective g
  rw [extendPoint_apply,splitGroup,groundGroup,mem_pointsSubgroup_ofHopfIdeal_mapMulEquiv_iff,
    mem_pointsSubgroup_ofHopfIdeal_mapMulEquiv_iff]
  exact (extends_ground (F := F) (k := k)).point p

/-- Includes finite ground fields, where the ideal of the ground
points alone could lose the cocharacters. -/
theorem groundGroup_points (F : Type u) [Field F] : FormStabilizer (groundGroup F) := by
  have : Infinite (AlgebraicClosure F) := IsAlgClosed.instInfinite
  intro g
  rw [← extendPoint_ground (k := AlgebraicClosure F)]
  exact (splitGroup_points _).extended_mem g

theorem extendChar_ground [Infinite k] (c : Cocharacter F (Spec[F] (GLHopf F (Fin 7)))) :
    (extendChar k c).hom ∈ (splitGroup k).pointsSubgroup (Gm k) ↔
      ∃ d, (groundGroup F).cocharacter F d = c := by
  rw [← ClosedSubgroupScheme.exists_cocharacter_iff_hom_mem,splitGroup,groundGroup,
    ClosedSubgroupScheme.exists_cocharacter_ofHopfIdeal_iff,
    ClosedSubgroupScheme.exists_cocharacter_ofHopfIdeal_iff]
  exact (extends_ground (F := F) (k := k)).cocharacter c

theorem ground_allowed {D : Set (Space F)} :
    Allowed (groundGroup F) D ↔ IsSplitFlag D := by
  let k := AlgebraicClosure F
  have : Infinite k := IsAlgClosed.instInfinite
  rw [← (splitGroup_points k).realized_iff]
  constructor
  · rintro ⟨_,⟨c,rfl⟩,rfl⟩
    exact ⟨_,rfl,(extendChar_ground _).mpr ⟨c,rfl⟩⟩
  · rintro ⟨c,rfl,hc⟩
    obtain ⟨d,rfl⟩ := (extendChar_ground _).mp hc
    exact ⟨_,⟨d,rfl⟩,rfl⟩

end SplitG2
