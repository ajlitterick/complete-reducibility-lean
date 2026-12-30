import Papers.OnRelativeCompleteReducibility.G2.Flags.Criterion

/-! # Complementary wall flags over a field, with arbitrary tests of stability -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme AlgebraicGeometry.GroupScheme.«GL»
open scoped MonoidalCategory MonObj

universe u

namespace SplitG2

variable {k : Type u} [Field k]
  {K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin 7)))}
  {H P : Subgroup (Pt k (Fin 7))} {U W : Space k} {x : V k}
  {F D : Set (Space k)} {g : Pt k (Fin 7)}

theorem line_opposite_iff (hu : IsLine U) (hw : IsLine W) :
    Opposite (lineFlag U) (lineFlag W) ↔ Disjoint U (perp W) := by
  constructor
  · intro h
    obtain ⟨Z,hz,hc⟩ := h.1 U (line_mem U)
    have hs := compl_dim_sum hc
    rw [hu.2] at hs
    have ht := hw.step hz
    have he : Z = perp W := by grind
    exact he ▸ hc.disjoint
  · intro hc
    obtain ⟨ha,hb,hd,he⟩ := sums_line hu.1 hu.2 hw.1 hw.2 hc
    have dir {A C : Space k} (h1 : IsCompl A (perp C)) (h2 : IsCompl C (perp A))
        (h3 : IsCompl (delta A) (perp (delta C))) (h4 : IsCompl (delta C) (perp (delta A))) :
        ∀ Z ∈ lineFlag A, ∃ T ∈ lineFlag C, IsCompl Z T := by
      intro Z hz
      simp only [lineFlag,Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl|rfl|rfl|rfl
      · exact ⟨_,by simp [lineFlag],h1⟩
      · exact ⟨_,by simp [lineFlag],h3⟩
      · exact ⟨_,by simp [lineFlag],h4.symm⟩
      · exact ⟨_,line_mem C,h2.symm⟩
    exact ⟨dir ha hb hd he, dir hb ha he hd⟩

theorem plane_opposite_iff (hu : IsPlane U) (hw : IsPlane W) :
    Opposite (planeFlag U) (planeFlag W) ↔ Disjoint U (perp W) := by
  constructor
  · intro h
    obtain ⟨Z,hz,hc⟩ := h.1 U (plane_mem U)
    have hs := compl_dim_sum hc
    rw [hu.2] at hs
    have ht := hw.step hz
    have he : Z = perp W := by grind
    exact he ▸ hc.disjoint
  · intro hc
    obtain ⟨ha,hb⟩ := sums_plane hu.1 hu.2 hw.1 hw.2 hc
    have dir {A C : Space k} (h1 : IsCompl A (perp C)) (h2 : IsCompl C (perp A)) :
        ∀ Z ∈ planeFlag A, ∃ T ∈ planeFlag C, IsCompl Z T := by
      intro Z hz
      simp only [planeFlag,Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl|rfl
      · exact ⟨_,by simp [planeFlag],h1⟩
      · exact ⟨_,plane_mem C,h2.symm⟩
    exact ⟨dir ha hb, dir hb ha⟩

theorem pairing_iff_walls {stable : Set (Space k) → Prop} :
    PairingCriterion stable ↔
      ∀ D, Wall D → stable D → ∃ E, Wall E ∧ stable E ∧ Opposite D E := by
  constructor
  · rintro ⟨hp,hl⟩ _ (⟨U,hu,rfl⟩|⟨U,hu,rfl⟩) hs
    · obtain ⟨W,hw,ht,hc⟩ := hl U hu hs
      exact ⟨_,.inl ⟨W,hw,rfl⟩,ht,(line_opposite_iff hu hw).mpr hc⟩
    · obtain ⟨W,hw,ht,hc⟩ := hp U hu hs
      exact ⟨_,.inr ⟨W,hw,rfl⟩,ht,(plane_opposite_iff hu hw).mpr hc⟩
  · intro h
    constructor
    · intro U hu hs
      obtain ⟨E,he,ht,ho⟩ := h _ (.inr ⟨U,hu,rfl⟩) hs
      obtain ⟨W,hw,rfl,hc⟩ := hu.opposite he ho
      exact ⟨W,hw,ht,hc.disjoint⟩
    · intro U hu hs
      obtain ⟨E,he,ht,ho⟩ := h _ (.inl ⟨U,hu,rfl⟩) hs
      obtain ⟨W,hw,rfl,hc⟩ := hu.opposite he ho
      exact ⟨W,hw,ht,hc.disjoint⟩

end SplitG2
