import Papers.OnRelativeCompleteReducibility.G2.Flags.Dimensions

/-! # The minimal nonempty flags in the split example -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme AlgebraicGeometry.GroupScheme.«GL»
open scoped MonoidalCategory MonObj

universe u

namespace SplitG2

variable {k : Type u} [Field k]
  {K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin 7)))}
  {H P : Subgroup (Pt k (Fin 7))} {U W : Space k} {x : V k}
  {F D : Set (Space k)} {g : Pt k (Fin 7)}

lemma IsSplitFlag.contains_wall (h : IsSplitFlag F) (hn : F.Nonempty) :
    ∃ D, Wall D ∧ D ⊆ F := by
  rcases h with rfl | h | ⟨U,_,hu,-,-,rfl⟩
  · exact (Set.not_nonempty_empty hn).elim
  · exact ⟨F,h,le_rfl⟩
  · exact ⟨_,.inl ⟨U,hu,rfl⟩,Set.subset_union_left⟩

lemma Wall.opp_signed [IsAlgClosed k] (hk : FormStabilizer K) (hf : Wall F) (hd : Wall D)
    (ho : Opposite F D) : SignedFlags K F D := by
  rcases hf with ⟨U,hu,rfl⟩ | ⟨U,hu,rfl⟩
  · obtain ⟨W,hw,rfl,hc⟩ := hu.opposite hd ho
    exact hk.signed_lines hu.1 hu.2 hw.1 hw.2 hc.disjoint
  · obtain ⟨W,hw,rfl,hc⟩ := hu.opposite hd ho
    exact hk.signed_planes hu.1 hu.2 hw.1 hw.2 hc.disjoint

theorem FormStabilizer.minimal_iff [IsAlgClosed k] (h : FormStabilizer K) :
    MinimalFlag K F ↔ Wall F := by
  constructor
  · intro hf
    obtain ⟨D,hd,hle⟩ := (h.splitFlag hf.1.1).contains_wall hf.1.2
    have he : F = D := le_antisymm (hf.2 ⟨h.allow_wall hd,hd.nonempty⟩ hle) hle
    exact he.symm ▸ hd
  · intro hf
    refine ⟨⟨h.allow_wall hf,hf.nonempty⟩, ?_⟩
    intro D hd hle
    obtain ⟨Z,hz,hzd⟩ := (h.splitFlag hd.1).contains_wall hd.2
    exact (hz.eq_of_le hf (hzd.trans hle)).ge.trans hzd

end SplitG2
