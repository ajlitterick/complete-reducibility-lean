import Papers.OnRelativeCompleteReducibility.G2.Flags.ChamberFixed

/-! # Recovering a split flag from its stabiliser among form isometries -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme AlgebraicGeometry.GroupScheme.«GL»
open scoped MonoidalCategory MonObj

universe u

namespace SplitG2

variable {k : Type u} [Field k] {F D : Set (Space k)} {U W : Space k}

lemma not_forced_plane : ¬ Forced (lineFlag (front k 1)) (front k 2) := by
  intro h
  have hp := preserves_down (1 : k)
  have he : Fixes (down (1 : k)) (lineFlag (front k 1)) := by
    rw [hp.fixes_lineFlag]
    apply send_eq_of_le
    rw [send_le_iff]
    intro x hx
    obtain ⟨a,b,c,d,e,f⟩ := mem_front_1.mp hx
    simp [mem_front_1,down_apply,a,b,c,d,e,f]
  have h2 := (mem_front_2.mp (h.mem hp he (axis_mem_front (i := 1) (by decide)))).1
  simp [down_apply] at h2

lemma not_forced_line : ¬ Forced (planeFlag (front k 2)) (front k 1) := by
  intro h
  have hp := (preserves_shortC (1 : k)).reverseOp
  have he : Fixes (reverseOp (shortC (1 : k))) (planeFlag (front k 2)) := by
    rw [hp.fixes_planeFlag]
    apply send_eq_of_le
    rw [send_le_iff]
    intro x hx
    obtain ⟨a,b,c,d,e⟩ := mem_front_2.mp hx
    simp [mem_front_2,reverseOp_apply,swapAB_apply,shortC_apply,a,b,c,d,e]
  have h1 := (mem_front_1.mp (h.mem hp he (axis_mem_front (i := 0) (by decide)))).1
  simp [reverseOp_apply,swapAB_apply,shortC_apply] at h1

lemma Forced.plane_of_first (h : Forced (lineFlag (front k 1)) U) (hu : IsPlane U) : False := by
  have he : Forced (standardChamber k) U := h.mono Set.subset_union_left
  exact not_forced_plane (he.standard_plane hu ▸ h)

lemma Forced.line_of_second (h : Forced (planeFlag (front k 2)) U) (hu : IsLine U) : False := by
  have he : Forced (standardChamber k) U := h.mono Set.subset_union_right
  exact not_forced_line (he.standard_line hu ▸ h)

lemma Forced.by_line (h : Forced (lineFlag U) W) (hu : IsLine U) :
    (IsLine W → W = U) ∧ ¬ IsPlane W := by
  obtain ⟨v,hp,he⟩ := singular_line hu.1 hu.2
  have hf := h.send_by hp
  rw [hp.send_lineFlag,he] at hf
  have hc : Forced (standardChamber k) (send v W) := hf.mono Set.subset_union_left
  exact ⟨fun hw => (send v).injective ((hc.standard_line (hw.send_by hp)).trans he.symm),
    fun hw => hf.plane_of_first (hw.send_by hp)⟩

lemma Forced.by_plane (h : Forced (planeFlag U) W) (hu : IsPlane U) :
    ¬ IsLine W ∧ (IsPlane W → W = U) := by
  obtain ⟨v,hp,he⟩ := singular_plane hu.1 hu.2
  have hf := h.send_by hp
  rw [hp.send_planeFlag,he] at hf
  have hc : Forced (standardChamber k) (send v W) := hf.mono Set.subset_union_right
  exact ⟨fun hw => hf.line_of_second (hw.send_by hp),
    fun hw => (send v).injective ((hc.standard_plane (hw.send_by hp)).trans he.symm)⟩

theorem Forced.line (h : Forced F W) (hf : IsSplitFlag F) (hw : IsLine W) :
    lineFlag W ⊆ F := by
  rcases hf with rfl | (⟨U,hu,rfl⟩|⟨U,hu,rfl⟩) | ⟨U,V,hu,hv,hle,rfl⟩
  · exact ((h.mono (Set.empty_subset (planeFlag (front k 2)))).line_of_second hw).elim
  · rw [(h.by_line hu).1 hw]
  · exact ((h.by_plane hu).1 hw).elim
  · rw [(Chamber.unique_singular hu hv hle h).1 hw]
    exact Set.subset_union_left

theorem Forced.plane (h : Forced F W) (hf : IsSplitFlag F) (hw : IsPlane W) :
    planeFlag W ⊆ F := by
  rcases hf with rfl | (⟨U,hu,rfl⟩|⟨U,hu,rfl⟩) | ⟨U,V,hu,hv,hle,rfl⟩
  · exact ((h.mono (Set.empty_subset (lineFlag (front k 1)))).plane_of_first hw).elim
  · exact ((h.by_line hu).2 hw).elim
  · rw [(h.by_plane hu).2 hw]
  · rw [(Chamber.unique_singular hu hv hle h).2 hw]
    exact Set.subset_union_right

theorem IsSplitFlag.subset_iff (hf : IsSplitFlag F) (hd : IsSplitFlag D) :
    D ⊆ F ↔ ∀ u : Transform k, Preserves u → Fixes u F → Fixes u D := by
  refine ⟨fun h _ _ hu U hU => hu _ (h hU),?_⟩
  intro h
  have hh (U : Space k) (hu : U ∈ D) : Forced F U :=
    fun u hp hs => h u hp hs _ hu
  rcases hd with rfl | (⟨U,hu,rfl⟩|⟨U,hu,rfl⟩) | ⟨U,V,hu,hv,_,rfl⟩
  · exact Set.empty_subset _
  · exact (hh _ (line_mem _)).line hf hu
  · exact (hh _ (plane_mem _)).plane hf hu
  · exact Set.union_subset ((hh _ (.inl (line_mem _))).line hf hu)
      ((hh _ (.inr (plane_mem _))).plane hf hv)

end SplitG2
