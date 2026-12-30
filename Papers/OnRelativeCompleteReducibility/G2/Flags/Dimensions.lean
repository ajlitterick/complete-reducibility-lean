import Papers.OnRelativeCompleteReducibility.G2.Flags.FlagTypes

/-! # Wall types and the dimension argument for opposition -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme AlgebraicGeometry.GroupScheme.«GL»
open scoped MonoidalCategory MonObj

universe u

namespace SplitG2

variable {k : Type u} [Field k]
  {K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin 7)))}
  {H P : Subgroup (Pt k (Fin 7))} {U W : Space k} {x : V k}
  {F D : Set (Space k)} {g : Pt k (Fin 7)}
  {Z : Space k}

theorem IsLine.dims (hu : IsLine U) :
    Module.finrank k (delta U) = 3 ∧ Module.finrank k (perp (delta U)) = 4 ∧
      Module.finrank k (perp U) = 6 := by
  obtain ⟨g,hg,he⟩ := singular_line hu.1 hu.2
  rw [← finrank_send g (delta U), ← finrank_send g (perp (delta U)),
    ← finrank_send g (perp U), hg.send_perp, hg.send_perp, hg.send_delta, he,
    delta_front_one, perp_front_3, perp_front_1]
  exact ⟨dim_front (by decide), dim_front (by decide), dim_front (by decide)⟩

lemma IsPlane.dim_perp (hu : IsPlane U) : Module.finrank k (perp U) = 5 := by
  obtain ⟨g,hg,he⟩ := singular_plane hu.1 hu.2
  rw [← finrank_send g (perp U), hg.send_perp, he, perp_front_2]
  exact dim_front (by decide)

lemma IsLine.step (hu : IsLine U) (hz : Z ∈ lineFlag U) :
    Z = U ∧ Module.finrank k Z = 1 ∨ Z = delta U ∧ Module.finrank k Z = 3 ∨
    Z = perp (delta U) ∧ Module.finrank k Z = 4 ∨ Z = perp U ∧ Module.finrank k Z = 6 := by
  simp only [lineFlag, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact .inl ⟨rfl,hu.2⟩
  · exact .inr (.inl ⟨rfl,hu.dims.1⟩)
  · exact .inr (.inr (.inl ⟨rfl,hu.dims.2.1⟩))
  · exact .inr (.inr (.inr ⟨rfl,hu.dims.2.2⟩))

lemma IsPlane.step (hu : IsPlane U) (hz : Z ∈ planeFlag U) :
    Z = U ∧ Module.finrank k Z = 2 ∨ Z = perp U ∧ Module.finrank k Z = 5 := by
  simp only [planeFlag, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl|rfl
  · exact .inl ⟨rfl,hu.2⟩
  · exact .inr ⟨rfl,hu.dim_perp⟩

lemma line_mem (U : Space k) : U ∈ lineFlag U := Set.mem_insert _ _
lemma plane_mem (U : Space k) : U ∈ planeFlag U := Set.mem_insert _ _

lemma Wall.nonempty (h : Wall F) : F.Nonempty := by
  rcases h with ⟨U,-,rfl⟩ | ⟨U,-,rfl⟩
  · exact ⟨_,line_mem U⟩
  · exact ⟨_,plane_mem U⟩

lemma Wall.eq_of_le (hf : Wall F) (hd : Wall D) (hle : F ⊆ D) : F = D := by
  rcases hf with ⟨U,hu,rfl⟩ | ⟨U,hu,rfl⟩ <;> rcases hd with ⟨W,hw,rfl⟩ | ⟨W,hw,rfl⟩
  · have hs := hw.step (hle (line_mem U))
    have := hu.2
    exact congrArg lineFlag (show U = W by grind)
  · have hs := hw.step (hle (line_mem U))
    have := hu.2
    omega
  · have hs := hw.step (hle (plane_mem U))
    have := hu.2
    omega
  · have hs := hw.step (hle (plane_mem U))
    have := hu.2
    exact congrArg planeFlag (show U = W by grind)

lemma compl_dim_sum (h : IsCompl U W) :
    Module.finrank k U + Module.finrank k W = 7 := by
  rw [Submodule.finrank_add_eq_of_isCompl h, Module.finrank_pi, Fintype.card_fin]

/-- For opposite walls it is enough to use a complement for
one step, the original singular space. -/
theorem IsLine.opposite (hu : IsLine U) (hd : Wall D) (ho : Opposite (lineFlag U) D) :
    ∃ W, IsLine W ∧ D = lineFlag W ∧ IsCompl U (perp W) := by
  obtain ⟨Z,hz,hc⟩ := ho.1 _ (line_mem U)
  have h6 := compl_dim_sum hc
  rw [hu.2] at h6
  rcases hd with ⟨W,hw,rfl⟩|⟨W,hw,rfl⟩
  · have hs := hw.step hz
    have he : Z = perp W := by grind
    exact ⟨_,hw,rfl,he ▸ hc⟩
  · have hs := hw.step hz
    omega

theorem IsPlane.opposite (hu : IsPlane U) (hd : Wall D) (ho : Opposite (planeFlag U) D) :
    ∃ W, IsPlane W ∧ D = planeFlag W ∧ IsCompl U (perp W) := by
  obtain ⟨Z,hz,hc⟩ := ho.1 _ (plane_mem U)
  have h5 := compl_dim_sum hc
  rw [hu.2] at h5
  rcases hd with ⟨W,hw,rfl⟩|⟨W,hw,rfl⟩
  · have hs := hw.step hz
    omega
  · have hs := hw.step hz
    have he : Z = perp W := by grind
    exact ⟨_,hw,rfl,he ▸ hc⟩

end SplitG2
