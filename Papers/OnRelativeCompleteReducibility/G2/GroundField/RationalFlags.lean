import AlgGroups.Structure.G2.Forms.Extension
import Papers.OnRelativeCompleteReducibility.G2.Flags.Criterion
import Papers.OnRelativeCompleteReducibility.GL.GroundField.GroundMinimal

/-! # The rational flags of the split form stabiliser -/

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

variable (k)

lemma extend_lineFlag (U : Space F) :
    extendSpace k '' lineFlag U = lineFlag (extendSpace k U) := by
  simp only [lineFlag,Set.image_insert_eq,Set.image_singleton,extend_perp,extend_delta]

lemma extend_planeFlag (U : Space F) :
    extendSpace k '' planeFlag U = planeFlag (extendSpace k U) := by
  simp only [planeFlag,Set.image_insert_eq,Set.image_singleton,extend_perp]

lemma extend_line_iff : IsLine (extendSpace k U) ↔ IsLine U := by
  rw [IsLine,IsLine,singular_extend_iff,finrank_extendSpace]

lemma extend_plane_iff : IsPlane (extendSpace k U) ↔ IsPlane U := by
  rw [IsPlane,IsPlane,singular_extend_iff,finrank_extendSpace]

theorem extend_wall_iff : Wall (extendSpace k '' D) ↔ Wall D := by
  constructor
  · rintro (⟨U,hu,he⟩|⟨W,hw,he⟩)
    · obtain ⟨U,-,rfl⟩ : U ∈ extendSpace k '' D := he.symm ▸ line_mem U
      rw [← extend_lineFlag] at he
      exact .inl ⟨_,(extend_line_iff k).mp hu,(extendSpace_injective k).image_injective he⟩
    · obtain ⟨W,-,rfl⟩ : W ∈ extendSpace k '' D := he.symm ▸ plane_mem W
      rw [← extend_planeFlag] at he
      exact .inr ⟨_,(extend_plane_iff k).mp hw,(extendSpace_injective k).image_injective he⟩
  · rintro (⟨U,hu,rfl⟩|⟨W,hw,rfl⟩)
    · exact .inl ⟨_,(extend_line_iff k).mpr hu,extend_lineFlag k U⟩
    · exact .inr ⟨_,(extend_plane_iff k).mpr hw,extend_planeFlag k W⟩

theorem extend_chamber_iff : Chamber (extendSpace k '' D) ↔ Chamber D := by
  constructor
  · rintro ⟨U,W,hu,hw,hle,he⟩
    obtain ⟨U,-,rfl⟩ : U ∈ extendSpace k '' D := by rw [he]; exact .inl (line_mem U)
    obtain ⟨W,-,rfl⟩ : W ∈ extendSpace k '' D := by rw [he]; exact .inr (plane_mem W)
    rw [← extend_lineFlag,← extend_planeFlag,← Set.image_union] at he
    exact ⟨_,_,(extend_line_iff k).mp hu,(extend_plane_iff k).mp hw,
      (extendSpace_le_iff k).mp hle,(extendSpace_injective k).image_injective he⟩
  · rintro ⟨U,W,hu,hw,hle,rfl⟩
    exact ⟨_,_,(extend_line_iff k).mpr hu,(extend_plane_iff k).mpr hw,
      extendSpace_mono k hle,by rw [Set.image_union,extend_lineFlag,extend_planeFlag]⟩

theorem extend_splitFlag_iff : IsSplitFlag (extendSpace k '' D) ↔ IsSplitFlag D := by
  rw [IsSplitFlag,IsSplitFlag,extend_wall_iff,extend_chamber_iff,Set.image_eq_empty]

variable {k} [IsAlgClosed k]

theorem FormStabilizer.tested_iff (h : FormStabilizer K) : Tested K D ↔ IsSplitFlag D :=
  h.allowed_iff.trans (extend_splitFlag_iff k)

theorem FormStabilizer.minimalTest_iff (h : FormStabilizer K) : MinimalTest K D ↔ Wall D := by
  constructor
  · intro ht
    obtain ⟨E,he,hle⟩ := (h.tested_iff.mp ht.tested).contains_wall ht.prop.2
    have eq : D = E := le_antisymm (ht.2 ⟨h.tested_iff.mpr (.inr (.inl he)),he.nonempty⟩ hle) hle
    exact eq.symm ▸ he
  · intro hw
    refine ⟨⟨h.tested_iff.mpr (.inr (.inl hw)),hw.nonempty⟩,?_⟩
    rintro E ⟨he,hn⟩ hle
    obtain ⟨A,ha,hsub⟩ := (h.tested_iff.mp he).contains_wall hn
    exact (ha.eq_of_le hw (hsub.trans hle)).ge.trans hsub

end SplitG2
