import Papers.OnRelativeCompleteReducibility.G2.GroundField.Representatives
import Papers.OnRelativeCompleteReducibility.G2.GroundField.ComplementaryWalls

/-! # Remark A.2 over an arbitrary field -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme AlgebraicGeometry.GroupScheme.«GL»
open scoped MonoidalCategory MonObj

universe u

namespace SplitG2

variable {k : Type u} [Field k]

open AlgebraicGeometry.GroupScheme.«GL».Model

variable {F : Type u} [Field F] [Algebra F k]
  {K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin 7)))}
  {H : Subgroup (Pt k (Fin 7))}
  {U W : Space F} {D E : Set (Space F)}

variable (F) in
/-- The flag is over F. The group is allowed to have geometric points
with entries outside F, and acts on the extended flag. -/
def StableOver (H : Subgroup (Pt k (Fin 7))) (D : Set (Space F)) : Prop :=
  Stable H (extendSpace k '' D)

variable [IsAlgClosed k]

theorem FormStabilizer.relativeCR_over_iff (h : FormStabilizer K) :
    RelativeCR F K H ↔ PairingCriterion (StableOver F H) := by
  rw [relativeCR_iff_minimal_signed (h.representatives F),pairing_iff_walls]
  simp only [h.minimalTest_iff,StableOver]
  refine forall_congr' fun D => forall_congr' fun hd => forall_congr' fun _ => ?_
  refine exists_congr fun E => and_congr_right fun he => and_congr_right fun _ => ?_
  refine ⟨fun hs => (extendSpace_opposite_iff k).mp hs.opposite,fun ho => ?_⟩
  exact Wall.opp_signed h ((extend_wall_iff k).mpr hd) ((extend_wall_iff k).mpr he)
    ((extendSpace_opposite_iff k).mpr ho)

/-- Remark A.2 in the split seven-dimensional model. Both flags
and all six direct sums are over the ground field. The subgroup
is arbitrary in the geometric GL. -/
theorem remark_A_2 :
    RelativeCR F (splitGroup k) H ↔
      PlaneCriterion (StableOver F H) ∧ LineCriterion (StableOver F H) :=
  (splitGroup_points k).relativeCR_over_iff.trans pairing_iff

theorem remark_A_2_short :
    RelativeCR F (splitGroup k) H ↔ PairingCriterion (StableOver F H) :=
  (splitGroup_points k).relativeCR_over_iff

omit [IsAlgClosed k] in
lemma stableOver_points (A : Subgroup (Pt F (Fin 7))) :
    StableOver F (A.map (extendPoint (F := F) (n := Fin 7) k)) = Stable A :=
  funext fun _ => propext (stable_extendPoint_iff k A)

variable (k) in
/-- For a subgroup of GL₇(F) the test is entirely in F⁷. -/
theorem remark_A_2_points (A : Subgroup (Pt F (Fin 7))) :
    RelativeCR F (splitGroup k) (A.map (extendPoint (F := F) (n := Fin 7) k)) ↔
      PlaneCriterion (Stable A) ∧ LineCriterion (Stable A) := by
  rw [remark_A_2,stableOver_points]

/-- For subgroups of GL₇(F), the answer does not depend on the
choice of geometric extension used in Definition 5.1. -/
theorem independent_of_extension {L : Type u} [Field L] [Algebra F L] [IsAlgClosed L]
    (A : Subgroup (Pt F (Fin 7))) :
    RelativeCR F (splitGroup k) (A.map (extendPoint (F := F) (n := Fin 7) k)) ↔
      RelativeCR F (splitGroup L) (A.map (extendPoint (F := F) (n := Fin 7) L)) :=
  (remark_A_2_points k A).trans (remark_A_2_points L A).symm

end SplitG2
