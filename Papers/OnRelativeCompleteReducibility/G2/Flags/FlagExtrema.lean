import Papers.OnRelativeCompleteReducibility.G2.Flags.FlagRecovery
import Papers.OnRelativeCompleteReducibility.GL.Flags.AllDimensions

/-! # Maximal and minimal split flags -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme AlgebraicGeometry.GroupScheme.«GL»
open scoped MonoidalCategory MonObj

universe u

namespace SplitG2

variable {k : Type u} [Field k] {F D : Set (Space k)} {U W : Space k}

lemma IsLine.in_plane (hu : IsLine U) : ∃ W, IsPlane W ∧ U ≤ W := by
  obtain ⟨g,hg,he⟩ := singular_line hu.1 hu.2
  refine ⟨_,first_plane.send_by hg.symm,?_⟩
  rw [← (send g).le_iff_le,he,send_send_symm]
  exact Submodule.coordinatePrefix_mono (by decide)

lemma IsPlane.has_line (hw : IsPlane W) : ∃ U, IsLine U ∧ U ≤ W := by
  obtain ⟨g,hg,he⟩ := singular_plane hw.1 hw.2
  refine ⟨_,first_line.send_by hg.symm,?_⟩
  rw [← (send g).le_iff_le,he,send_send_symm]
  exact Submodule.coordinatePrefix_mono (by decide)

theorem IsSplitFlag.in_chamber (hf : IsSplitFlag F) : ∃ D, Chamber D ∧ F ⊆ D := by
  rcases hf with rfl | (⟨U,hu,rfl⟩|⟨W,hw,rfl⟩) | hc
  · exact ⟨_,⟨_,_,first_line,first_plane,Submodule.coordinatePrefix_mono (by decide),rfl⟩,
      Set.empty_subset _⟩
  · obtain ⟨W,hw,hle⟩ := hu.in_plane
    exact ⟨_,⟨_,_,hu,hw,hle,rfl⟩,Set.subset_union_left⟩
  · obtain ⟨U,hu,hle⟩ := hw.has_line
    exact ⟨_,⟨_,_,hu,hw,hle,rfl⟩,Set.subset_union_right⟩
  · exact ⟨_,hc,le_rfl⟩

lemma Chamber.dimensions (hc : Chamber F) : AllDimensions F := by
  obtain ⟨U,W,hu,hw,_,rfl⟩ := hc
  intro i hi ht
  rw [Fintype.card_fin] at ht
  have he : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,.inl (line_mem _),hu.2⟩
  · exact ⟨_,.inr (plane_mem _),hw.2⟩
  · exact ⟨_,.inl (by simp [lineFlag]),hu.dims.1⟩
  · exact ⟨_,.inl (by simp [lineFlag]),hu.dims.2.1⟩
  · exact ⟨_,.inr (by simp [planeFlag]),hw.dim_perp⟩
  · exact ⟨_,.inl (by simp [lineFlag]),hu.dims.2.2⟩

lemma Chamber.not_wall (hc : Chamber F) : ¬ Wall F := by
  have hh := hc.dimensions
  rintro (⟨U,hu,rfl⟩|⟨W,hw,rfl⟩)
  · obtain ⟨X,hx,he⟩ := hh 2 (by decide) (by decide)
    have hh' := hu.step hx
    rw [he] at hh'
    omega
  · obtain ⟨X,hx,he⟩ := hh 1 (by decide) (by decide)
    have hh' := hw.step hx
    rw [he] at hh'
    omega

lemma IsSplitFlag.minimal_iff :
    Minimal (fun D : Set (Space k) => IsSplitFlag D ∧ D.Nonempty) F ↔ Wall F := by
  constructor
  · intro h
    obtain ⟨D,hd,hle⟩ := h.1.1.contains_wall h.1.2
    have he : F = D := le_antisymm (h.2 ⟨.inr (.inl hd),hd.nonempty⟩ hle) hle
    exact he.symm ▸ hd
  · intro hf
    refine ⟨⟨.inr (.inl hf),hf.nonempty⟩,?_⟩
    rintro D ⟨hd,hn⟩ hle
    obtain ⟨Z,hz,hz'⟩ := hd.contains_wall hn
    exact (hz.eq_of_le hf (hz'.trans hle)).ge.trans hz'

theorem IsSplitFlag.maximal_iff : Maximal IsSplitFlag F ↔ Chamber F := by
  constructor
  · intro h
    obtain ⟨D,hd,hle⟩ := h.1.in_chamber
    have he : F = D := le_antisymm hle (h.2 (.inr (.inr hd)) hle)
    exact he.symm ▸ hd
  · intro hc
    refine ⟨.inr (.inr hc),?_⟩
    intro D hd hle
    obtain ⟨U,W,hu,hw,hs,rfl⟩ := hc
    obtain ⟨C,⟨A,B,ha,hb,hab,rfl⟩,hsub⟩ := hd.in_chamber
    have hl : Forced (lineFlag A ∪ planeFlag B) U :=
      fun _ _ hf => hf U (hsub (hle (.inl (line_mem _))))
    have hp : Forced (lineFlag A ∪ planeFlag B) W :=
      fun _ _ hf => hf W (hsub (hle (.inr (plane_mem _))))
    rw [(Chamber.unique_singular ha hb hab hl).1 hu,(Chamber.unique_singular ha hb hab hp).2 hw]
    exact hsub

end SplitG2
