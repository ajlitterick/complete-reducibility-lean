import Papers.OnRelativeCompleteReducibility.G2.Flags.FlagRecovery
import Papers.OnRelativeCompleteReducibility.Parabolics.IntrinsicParabolics
import Papers.OnRelativeCompleteReducibility.G2.GroundField.GroundModel

/-! # The parabolic order inside the split group over any field -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme AlgebraicGeometry.GroupScheme.«GL»
open scoped MonoidalCategory MonObj

universe u

namespace SplitG2

variable {k : Type u} [Field k]

def Presents (I : Ideal (GLHopf k (Fin 7))) : Prop :=
  ∃ _ : I.IsHopfIdeal k,
    FormStabilizer (ClosedSubgroupScheme.ofHopfIdeal k _ I) ∧
      ∀ {D : Set (Space k)}, Allowed (ClosedSubgroupScheme.ofHopfIdeal k _ I) D ↔ IsSplitFlag D

/-- Over a finite field the point group alone does not determine the cocharacters. -/
def Presentation (k : Type u) [Field k] := {I : Ideal (GLHopf k (Fin 7)) // Presents I}

noncomputable def geometricModel (k : Type u) [Field k] [IsAlgClosed k] : Presentation k :=
  ⟨formIdeal k,inferInstance,splitGroup_points k,(splitGroup_points k).allowed_iff⟩

noncomputable def fieldModel (k : Type u) [Field k] : Presentation k :=
  ⟨groundIdeal k,inferInstance,groundGroup_points k,ground_allowed⟩

namespace Presentation

variable (M : Presentation k) {F D : Set (Space k)}

abbrev ideal : Ideal (GLHopf k (Fin 7)) := M.val

lemma valid : Presents M.ideal := M.property

instance hopf : M.ideal.IsHopfIdeal k := M.valid.choose

abbrev Coord := GLHopf k (Fin 7) ⧸ M.ideal
abbrev Point := Points (Spec[k] M.Coord) (baseSpec k)
noncomputable abbrev group := ClosedSubgroupScheme.ofHopfIdeal k _ M.ideal

lemma points : FormStabilizer M.group := M.valid.choose_spec.1

lemma flags : Allowed M.group D ↔ IsSplitFlag D := M.valid.choose_spec.2

variable {P Q : Subgroup M.Point}

noncomputable def intrinsic (F : Set (Space k)) : Subgroup M.Point :=
  (flagStab F).comap (hopfQuotientPoints (k := k) M.ideal)

lemma intrinsic_empty : M.intrinsic (∅ : Set (Space k)) = ⊤ := by
  rw [intrinsic,flagStab_empty,Subgroup.comap_top]

lemma intrinsic_le (hf : IsSplitFlag F) (hd : IsSplitFlag D) :
    M.intrinsic F ≤ M.intrinsic D ↔ D ⊆ F := by
  rw [hf.subset_iff hd,intrinsic,intrinsic,← Subgroup.map_le_iff_le_comap,
    Subgroup.map_comap_eq,hopfQuotientPoints_range]
  constructor
  · intro h u hp hu
    obtain ⟨x,rfl⟩ := (act (k := k) (n := Fin 7)).surjective u
    exact h ⟨(M.points _).mpr hp,hu⟩
  · intro h x hx
    exact h (act x) ((M.points _).mp hx.1) hx.2

lemma intrinsic_eq (hf : IsSplitFlag F) (hd : IsSplitFlag D) :
    M.intrinsic F = M.intrinsic D ↔ F = D := by
  rw [le_antisymm_iff,M.intrinsic_le hf hd,M.intrinsic_le hd hf]
  exact ⟨fun h => le_antisymm h.2 h.1,by rintro rfl; exact ⟨le_rfl,le_rfl⟩⟩

lemma intrinsic_ne_top (hf : IsSplitFlag F) : M.intrinsic F ≠ ⊤ ↔ F.Nonempty := by
  rw [← M.intrinsic_empty,ne_eq,M.intrinsic_eq hf (.inl rfl),← ne_eq,Set.ne_empty_iff_nonempty]

lemma intrinsic_line (U : Space k) : M.intrinsic (lineFlag U) = M.intrinsic {U} := by
  ext g
  have hg : hopfQuotientPoints (k := k) M.ideal g ∈
      M.group.pointsSubgroup (baseSpec k) := by
    rw [group,← hopfQuotientPoints_range]
    exact ⟨g,rfl⟩
  change Fixes _ (lineFlag U) ↔ Fixes _ {U}
  rw [((M.points _).mp hg).fixes_lineFlag,Fixes,Set.forall_mem_singleton]

lemma intrinsic_plane (U : Space k) : M.intrinsic (planeFlag U) = M.intrinsic {U} := by
  ext g
  have hg : hopfQuotientPoints (k := k) M.ideal g ∈
      M.group.pointsSubgroup (baseSpec k) := by
    rw [group,← hopfQuotientPoints_range]
    exact ⟨g,rfl⟩
  change Fixes _ (planeFlag U) ↔ Fixes _ {U}
  rw [((M.points _).mp hg).fixes_planeFlag,Fixes,Set.forall_mem_singleton]

lemma intrinsic_union (F D : Set (Space k)) : M.intrinsic (F ∪ D) = M.intrinsic F ⊓ M.intrinsic D := by
  ext g
  exact fixes_union (u := act (hopfQuotientPoints (k := k) M.ideal g))


theorem intrinsic_iff :
    IsRParabolic k M.Coord P ↔ ∃ F, IsSplitFlag F ∧ P = M.intrinsic F := by
  rw [isRParabolic_iff_comap_relative]
  constructor
  · rintro ⟨Q,hq,rfl⟩
    have ha : Allowed M.group (steps Q) := ⟨_,hq,rfl⟩
    exact ⟨_,M.flags.mp ha,by rw [intrinsic,flagStab_steps_field hq.isRParabolic]⟩
  · rintro ⟨F,hf,rfl⟩
    obtain ⟨Q,hq,rfl⟩ := M.flags.mpr hf
    rw [intrinsic,flagStab_steps_field hq.isRParabolic]
    exact ⟨Q,hq,rfl⟩

theorem parabolic (hf : IsSplitFlag F) :
    IsRParabolic k M.Coord (M.intrinsic F) := M.intrinsic_iff.mpr ⟨F,hf,rfl⟩

/-- The inclusion in GL₇ induces an order anti-isomorphism from the split
flags to the intrinsic parabolics. -/
noncomputable def intrinsicOrderIso :
    {F : Set (Space k) // IsSplitFlag F} ≃o OrderDual {P // IsRParabolic k M.Coord P} := by
  let f : {F : Set (Space k) // IsSplitFlag F} → OrderDual {P // IsRParabolic k M.Coord P} :=
    fun F => OrderDual.toDual ⟨M.intrinsic F.val,M.parabolic F.property⟩
  have hinj : Function.Injective f := fun a b h => Subtype.ext
    ((M.intrinsic_eq a.property b.property).mp (congrArg (fun P => (OrderDual.ofDual P).val) h))
  have hsurj : Function.Surjective f := by
    intro Q
    obtain ⟨F,hF,he⟩ := M.intrinsic_iff.mp (OrderDual.ofDual Q).property
    exact ⟨⟨F,hF⟩,congrArg OrderDual.toDual (Subtype.ext he.symm)⟩
  exact ⟨Equiv.ofBijective f ⟨hinj,hsurj⟩,fun {a b} => M.intrinsic_le b.property a.property⟩

end Presentation

end SplitG2
