import Papers.OnRelativeCompleteReducibility.G2.Flags.FlagExtrema
import Papers.OnRelativeCompleteReducibility.G2.Flags.Intrinsic

/-! # The two kinds of maximal parabolic and the minimal parabolics -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme AlgebraicGeometry.GroupScheme.«GL»
open scoped MonoidalCategory MonObj

universe u

namespace SplitG2

variable {k : Type u} [Field k]

namespace Presentation

variable (M : Presentation k) {F D : Set (Space k)} {P Q : Subgroup M.Point} {U W : Space k}

def MaximalProper (P : Subgroup M.Point) : Prop :=
  Maximal (fun Q => IsRParabolic k M.Coord Q ∧ Q ≠ ⊤) P

theorem maximal_intrinsic (hf : IsSplitFlag F) :
    M.MaximalProper (M.intrinsic F) ↔ Wall F := by
  rw [← IsSplitFlag.minimal_iff]
  constructor
  · intro hp
    refine ⟨⟨hf,(M.intrinsic_ne_top hf).mp hp.1.2⟩,?_⟩
    rintro D ⟨hd,hn⟩ hle
    exact (M.intrinsic_le hd hf).mp (hp.2 ⟨M.parabolic hd,(M.intrinsic_ne_top hd).mpr hn⟩
      ((M.intrinsic_le hf hd).mpr hle))
  · intro hm
    refine ⟨⟨M.parabolic hf,(M.intrinsic_ne_top hf).mpr hm.1.2⟩,?_⟩
    rintro Q ⟨hq,hn⟩ hle
    obtain ⟨D,hd,rfl⟩ := M.intrinsic_iff.mp hq
    exact (M.intrinsic_le hd hf).mpr (hm.2 ⟨hd,(M.intrinsic_ne_top hd).mp hn⟩
      ((M.intrinsic_le hf hd).mp hle))

theorem minimal_intrinsic (hf : IsSplitFlag F) :
    Minimal (IsRParabolic k M.Coord) (M.intrinsic F) ↔ Chamber F := by
  rw [← IsSplitFlag.maximal_iff]
  constructor
  · intro h
    exact ⟨hf,fun _ hd hle =>
      (M.intrinsic_le hf hd).mp (h.2 (M.parabolic hd) ((M.intrinsic_le hd hf).mpr hle))⟩
  · intro h
    refine ⟨M.parabolic hf,?_⟩
    intro Q hq hle
    obtain ⟨D,hd,rfl⟩ := M.intrinsic_iff.mp hq
    exact (M.intrinsic_le hf hd).mpr (h.2 hd ((M.intrinsic_le hd hf).mp hle))

/-- A single singular line or plane gives precisely a maximal proper
parabolic. -/
theorem maximal_iff :
    M.MaximalProper P ↔ ∃ U, (IsLine U ∨ IsPlane U) ∧ P = M.intrinsic {U} := by
  constructor
  · intro h
    obtain ⟨F,hf,rfl⟩ := M.intrinsic_iff.mp h.1.1
    rcases (M.maximal_intrinsic hf).mp h with ⟨U,hu,rfl⟩|⟨U,hu,rfl⟩
    · exact ⟨U,.inl hu,M.intrinsic_line U⟩
    · exact ⟨U,.inr hu,M.intrinsic_plane U⟩
  · rintro ⟨U,hu|hu,rfl⟩
    · rw [← M.intrinsic_line]
      have hw : Wall (lineFlag U) := .inl ⟨U,hu,rfl⟩
      exact (M.maximal_intrinsic (.inr (.inl hw))).mpr hw
    · rw [← M.intrinsic_plane]
      have hw : Wall (planeFlag U) := .inr ⟨U,hu,rfl⟩
      exact (M.maximal_intrinsic (.inr (.inl hw))).mpr hw

theorem intrinsic_incident (U W : Space k) :
    M.intrinsic (lineFlag U ∪ planeFlag W) = M.intrinsic {U} ⊓ M.intrinsic {W} := by
  rw [M.intrinsic_union,M.intrinsic_line,M.intrinsic_plane]

/-- Minimal parabolics are precisely the incident-pair stabilisers. -/
theorem minimal_iff :
    Minimal (IsRParabolic k M.Coord) P ↔
      ∃ U W, IsLine U ∧ IsPlane W ∧ U ≤ W ∧ P = M.intrinsic {U} ⊓ M.intrinsic {W} := by
  constructor
  · intro h
    obtain ⟨F,hf,rfl⟩ := M.intrinsic_iff.mp h.1
    obtain ⟨U,W,hu,hw,hle,rfl⟩ := (M.minimal_intrinsic hf).mp h
    exact ⟨U,W,hu,hw,hle,M.intrinsic_incident U W⟩
  · rintro ⟨U,W,hu,hw,hle,rfl⟩
    rw [← M.intrinsic_incident]
    have hc : Chamber (lineFlag U ∪ planeFlag W) := ⟨_,_,hu,hw,hle,rfl⟩
    exact (M.minimal_intrinsic (.inr (.inr hc))).mpr hc

/-- The three possible cases, including the zero cocharacter. -/
theorem parabolic_cases :
    IsRParabolic k M.Coord P ↔
      P = ⊤ ∨ M.MaximalProper P ∨ Minimal (IsRParabolic k M.Coord) P := by
  constructor
  · intro h
    obtain ⟨F,hf,rfl⟩ := M.intrinsic_iff.mp h
    rcases hf with rfl|hw|hc
    · exact .inl M.intrinsic_empty
    · exact .inr (.inl ((M.maximal_intrinsic (.inr (.inl hw))).mpr hw))
    · exact .inr (.inr ((M.minimal_intrinsic (.inr (.inr hc))).mpr hc))
  · rintro (rfl|hm|hm)
    · exact M.intrinsic_iff.mpr ⟨∅,.inl rfl,M.intrinsic_empty.symm⟩
    · exact hm.1.1
    · exact hm.1

theorem minimal_not_maximal (hm : Minimal (IsRParabolic k M.Coord) P) :
    ¬ M.MaximalProper P := by
  obtain ⟨F,hf,rfl⟩ := M.intrinsic_iff.mp hm.1
  rw [M.maximal_intrinsic hf]
  exact ((M.minimal_intrinsic hf).mp hm).not_wall

end Presentation

end SplitG2
