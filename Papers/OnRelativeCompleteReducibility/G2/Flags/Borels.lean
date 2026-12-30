import Papers.OnRelativeCompleteReducibility.G2.Flags.FieldFlags
import Papers.OnRelativeCompleteReducibility.GL.Flags.BorelFlag

/-! # The Borel assertions of Appendix A and their scope -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme AlgebraicGeometry.GroupScheme.«GL»
open scoped MonoidalCategory MonObj

universe u

namespace SplitG2

variable {k : Type u} [Field k] [IsAlgClosed k]

local instance : IsDomain (geometricModel k).Coord :=
  (formIdeal_isDomain (k := k))

variable (c : Cocharacter k (Spec[k] (geometricModel k).Coord))

theorem borel_iff_chamber : IsBorelIdeal k _ (dynamicParabolicIdeal k _ c) ↔
    Chamber (steps (dynamicParabolic k _ ((geometricModel k).ambientChar c))) :=
  (borel_iff_minimal_parabolic (k := k) (A := (geometricModel k).Coord) reductive c).trans
    ((geometricModel k).minimal_iff_chamber c)

theorem borel_iff_ambient :
    IsBorelIdeal k _ (dynamicParabolicIdeal k _ c) ↔
      IsBorelIdeal k _ (dynamicParabolicIdeal k _ ((geometricModel k).ambientChar c)) := by
  rw [borel_iff_chamber,((geometricModel k).ambient_split c).chamber_iff_complete,borel_iff_complete]

theorem borel_iff_incident :
    IsBorelIdeal k _ (dynamicParabolicIdeal k _ c) ↔
      ∃ U W, IsLine U ∧ IsPlane W ∧ U ≤ W ∧
        dynamicParabolic k _ c = (geometricModel k).intrinsic {U} ⊓ (geometricModel k).intrinsic {W} :=
  (borel_iff_minimal_parabolic (k := k) (A := (geometricModel k).Coord) reductive c).trans (geometricModel k).minimal_iff

variable (k) in
/-- The cocharacter with weights (3,2,1,0,−1,−2,−3) exhibits the
missing incident-pair case in the opening description of Appendix A. -/
theorem borel_not_single :
    ∃ c : Cocharacter k (Spec[k] (geometricModel k).Coord), (geometricModel k).ambientChar c = cocharOfWeights k (weights 3 2) ∧
      IsBorelIdeal k _ (dynamicParabolicIdeal k _ c) ∧
      dynamicParabolic k _ c = (geometricModel k).intrinsic {front k 1} ⊓ (geometricModel k).intrinsic {front k 2} ∧
      ∀ U, IsLine U ∨ IsPlane U → dynamicParabolic k _ c ≠ (geometricModel k).intrinsic {U} := by
  obtain ⟨b,hb⟩ := (geometricModel k).points.cochar 3 2
  change Cocharacter k (Spec[k] (geometricModel k).Coord) at b
  have he : (geometricModel k).ambientChar b = cocharOfWeights k (weights 3 2) := hb
  have he' : dynamicParabolic k _ b = (geometricModel k).intrinsic {front k 1} ⊓ (geometricModel k).intrinsic {front k 2} := by
    rw [(geometricModel k).parabolic_as_intrinsic,he,chamber_steps,(geometricModel k).intrinsic_incident]
  have hh := (borel_iff_incident b).mpr
    ⟨_,_,first_line,first_plane,Submodule.coordinatePrefix_mono (by decide),he'⟩
  exact ⟨b,he,hh,he',fun U hU hx =>
    (geometricModel k).minimal_not_maximal (((geometricModel k).minimal_iff_chamber b).mpr ((borel_iff_chamber b).mp hh))
      ((geometricModel k).maximal_iff.mpr ⟨U,hU,hx⟩)⟩

end SplitG2
