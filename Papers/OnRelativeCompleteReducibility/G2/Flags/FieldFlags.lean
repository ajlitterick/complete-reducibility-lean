import Papers.OnRelativeCompleteReducibility.G2.Flags.Parabolics

/-! # The two parabolic orders for the seven-dimensional embedding -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme AlgebraicGeometry.GroupScheme.«GL»
open scoped MonoidalCategory MonObj

universe u

namespace SplitG2

variable {k : Type u} [Field k] {F D : Set (Space k)}

lemma IsSplitFlag.step (hf : IsSplitFlag F) : IsStepFlag F := by
  obtain ⟨Q,hq,rfl⟩ := (fieldModel k).flags.mpr hf
  exact steps_flag_field hq.isRParabolic

lemma IsSplitFlag.chamber_iff_complete (hf : IsSplitFlag F) :
    Chamber F ↔ AllDimensions F := by
  refine ⟨Chamber.dimensions,fun hd => ?_⟩
  obtain ⟨D,hc,hle⟩ := hf.in_chamber
  have hh : IsSplitFlag D := .inr (.inr hc)
  have he : D = F := le_antisymm (hd.maximal hh.step hle) hle
  exact he ▸ hc

namespace Presentation

variable (M : Presentation k) (c d : Cocharacter k (Spec[k] M.Coord))

noncomputable abbrev ambientChar : Cocharacter k (Spec[k] (GLHopf k (Fin 7))) :=
  M.group.cocharacter k c

lemma ambient_relative :
    IsRelativeRParabolic k _ M.group (dynamicParabolic k _ (M.ambientChar c)) :=
  ⟨c,rfl⟩

lemma ambient_split : IsSplitFlag (steps (dynamicParabolic k _ (M.ambientChar c))) :=
  M.flags.mp ⟨_,M.ambient_relative c,rfl⟩

theorem parabolic_as_intrinsic :
    dynamicParabolic k _ c = M.intrinsic (steps (dynamicParabolic k _ (M.ambientChar c))) := by
  rw [intrinsic,flagStab_steps_field ⟨M.ambientChar c,rfl⟩]
  exact (comap_parabolic_ofHopfIdeal M.ideal c).symm

theorem maximal_iff_wall :
    M.MaximalProper (dynamicParabolic k _ c) ↔
      Wall (steps (dynamicParabolic k _ (M.ambientChar c))) := by
  rw [M.parabolic_as_intrinsic,M.maximal_intrinsic (M.ambient_split c)]

theorem minimal_iff_chamber :
    Minimal (IsRParabolic k M.Coord) (dynamicParabolic k _ c) ↔
      Chamber (steps (dynamicParabolic k _ (M.ambientChar c))) := by
  rw [M.parabolic_as_intrinsic,M.minimal_intrinsic (M.ambient_split c)]

/-- Minimality among *all* parabolics is preserved and reflected. -/
theorem minimal_iff_ambient :
    Minimal (IsRParabolic k M.Coord) (dynamicParabolic k _ c) ↔
      Minimal (IsRParabolic k (GLHopf k (Fin 7))) (dynamicParabolic k _ (M.ambientChar c)) := by
  rw [M.minimal_iff_chamber,(M.ambient_split c).chamber_iff_complete,
    minimal_parabolic_field (M.ambient_relative c).isRParabolic]

theorem parabolic_le_ambient :
    dynamicParabolic k _ c ≤ dynamicParabolic k _ d ↔
      dynamicParabolic k _ (M.ambientChar c) ≤ dynamicParabolic k _ (M.ambientChar d) := by
  rw [M.parabolic_as_intrinsic c,M.parabolic_as_intrinsic d,
    M.intrinsic_le (M.ambient_split c) (M.ambient_split d)]
  refine ⟨fun h => ?_,steps_anti⟩
  have he := flagStab_anti h
  rwa [flagStab_steps_field (M.ambient_relative c).isRParabolic,
    flagStab_steps_field (M.ambient_relative d).isRParabolic] at he

theorem parabolic_top_ambient :
    dynamicParabolic k _ c = ⊤ ↔ dynamicParabolic k _ (M.ambientChar c) = ⊤ := by
  obtain ⟨a,ha⟩ := (show IsRelativeRParabolic k _ M.group ⊤ from top_isRelativeRParabolic)
  change Cocharacter k (Spec[k] M.Coord) at a
  change ⊤ = dynamicParabolic k _ (M.ambientChar a) at ha
  have hb : ⊤ = dynamicParabolic k _ a := by
    rw [← comap_parabolic_ofHopfIdeal M.ideal a]
    change _ = (dynamicParabolic k _ (M.ambientChar a)).comap _
    rw [← ha,Subgroup.comap_top]
  rw [← top_le_iff,← top_le_iff,hb,ha]
  exact M.parabolic_le_ambient a c

/-- Maximality in the intrinsic group corresponds to relative
maximality in GL₇. -/
theorem maximal_iff_ambient :
    M.MaximalProper (dynamicParabolic k _ c) ↔
      IsMaximalRelativeRParabolic k _ M.group (dynamicParabolic k _ (M.ambientChar c)) := by
  constructor
  · intro h
    refine ⟨⟨M.ambient_relative c,mt (M.parabolic_top_ambient c).mpr h.1.2⟩,?_⟩
    rintro _ ⟨⟨d,rfl⟩,hn⟩ hle
    exact (M.parabolic_le_ambient d c).mp
      (h.2 ⟨⟨d,rfl⟩,mt (M.parabolic_top_ambient d).mp hn⟩ ((M.parabolic_le_ambient _ _).mpr hle))
  · intro h
    refine ⟨⟨⟨c,rfl⟩,mt (M.parabolic_top_ambient c).mp h.1.2⟩,?_⟩
    rintro _ ⟨⟨d,rfl⟩,hn⟩ hle
    exact (M.parabolic_le_ambient d c).mpr
      (h.2 ⟨M.ambient_relative d,mt (M.parabolic_top_ambient d).mpr hn⟩
        ((M.parabolic_le_ambient _ _).mp hle))

end Presentation

end SplitG2
