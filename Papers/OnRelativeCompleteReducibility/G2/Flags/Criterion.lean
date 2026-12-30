import Papers.OnRelativeCompleteReducibility.G2.Flags.Minimal

/-! # Theorem A.1 for the concrete split stabiliser, in all characteristics -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme AlgebraicGeometry.GroupScheme.«GL»
open scoped MonoidalCategory MonObj

universe u

namespace SplitG2

variable {k : Type u} [Field k]
  {K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin 7)))}
  {H P : Subgroup (Pt k (Fin 7))} {U W : Space k} {x : V k}
  {F D : Set (Space k)} {g : Pt k (Fin 7)}

/-- The double direct sum of A.1(i), for a given notion of flag stability. -/
def PlaneCriterion (stable : Set (Space k) → Prop) : Prop :=
  ∀ U, IsPlane U → stable (planeFlag U) → ∃ W, IsPlane W ∧ stable (planeFlag W) ∧
    IsCompl U (perp W) ∧ IsCompl W (perp U)

/-- The four direct sums of A.1(ii). -/
def LineCriterion (stable : Set (Space k) → Prop) : Prop :=
  ∀ U, IsLine U → stable (lineFlag U) → ∃ W, IsLine W ∧ stable (lineFlag W) ∧
    IsCompl U (perp W) ∧ IsCompl W (perp U) ∧
    IsCompl (delta U) (perp (delta W)) ∧ IsCompl (delta W) (perp (delta U))

/-- Just one disjointness condition on the original singular spaces. -/
def PairingCriterion (stable : Set (Space k) → Prop) : Prop :=
  (∀ U, IsPlane U → stable (planeFlag U) → ∃ W, IsPlane W ∧ stable (planeFlag W) ∧
    Disjoint U (perp W)) ∧
  (∀ U, IsLine U → stable (lineFlag U) → ∃ W, IsLine W ∧ stable (lineFlag W) ∧
    Disjoint U (perp W))

theorem pairing_iff {stable : Set (Space k) → Prop} :
    PairingCriterion stable ↔ PlaneCriterion stable ∧ LineCriterion stable := by
  constructor
  · rintro ⟨hp,hl⟩
    constructor
    · intro U hu hs
      obtain ⟨W,hw,ht,hc⟩ := hp U hu hs
      exact ⟨W,hw,ht,sums_plane hu.1 hu.2 hw.1 hw.2 hc⟩
    · intro U hu hs
      obtain ⟨W,hw,ht,hc⟩ := hl U hu hs
      exact ⟨W,hw,ht,sums_line hu.1 hu.2 hw.1 hw.2 hc⟩
  · rintro ⟨hp,hl⟩
    constructor
    · intro U hu hs
      obtain ⟨W,hw,ht,hc,-⟩ := hp U hu hs
      exact ⟨W,hw,ht,hc.disjoint⟩
    · intro U hu hs
      obtain ⟨W,hw,ht,hc,-⟩ := hl U hu hs
      exact ⟨W,hw,ht,hc.disjoint⟩

variable [IsAlgClosed k]

/-- The geometric theorem needs only a point description of K.
No smoothness or reductivity hypothesis is imposed. -/
theorem FormStabilizer.relativeCR_iff (h : FormStabilizer K) :
    IsRelativelyGCompletelyReducible k _ K H ↔ PairingCriterion (Stable H) := by
  rw [relativeCR_iff_minimal_flags_torus]
  constructor
  · intro ht
    constructor
    · intro U hu hs
      obtain ⟨D,hd,hs',ho,-⟩ := ht _ (h.minimal_iff.mpr (.inr ⟨U,hu,rfl⟩)) hs
      obtain ⟨W,hw,rfl,hc⟩ := hu.opposite (h.minimal_iff.mp hd) ho
      exact ⟨W,hw,hs',hc.disjoint⟩
    · intro U hu hs
      obtain ⟨D,hd,hs',ho,-⟩ := ht _ (h.minimal_iff.mpr (.inl ⟨U,hu,rfl⟩)) hs
      obtain ⟨W,hw,rfl,hc⟩ := hu.opposite (h.minimal_iff.mp hd) ho
      exact ⟨W,hw,hs',hc.disjoint⟩
  · rintro ⟨hp,hl⟩ F hf hs
    rcases h.minimal_iff.mp hf with ⟨U,hu,rfl⟩ | ⟨U,hu,rfl⟩
    · obtain ⟨W,hw,ht,hc⟩ := hl U hu hs
      have hsigned := h.signed_lines hu.1 hu.2 hw.1 hw.2 hc
      exact ⟨_,h.minimal_iff.mpr (.inl ⟨W,hw,rfl⟩),ht,hsigned.opposite,
        hsigned.partner.containsMaxTorusOf⟩
    · obtain ⟨W,hw,ht,hc⟩ := hp U hu hs
      have hsigned := h.signed_planes hu.1 hu.2 hw.1 hw.2 hc
      exact ⟨_,h.minimal_iff.mpr (.inr ⟨W,hw,rfl⟩),ht,hsigned.opposite,
        hsigned.partner.containsMaxTorusOf⟩

theorem theorem_A_1 :
    IsRelativelyGCompletelyReducible k _ (splitGroup k) H ↔
      PlaneCriterion (Stable H) ∧ LineCriterion (Stable H) :=
  (splitGroup_points k).relativeCR_iff.trans pairing_iff

theorem theorem_A_1_short :
    IsRelativelyGCompletelyReducible k _ (splitGroup k) H ↔ PairingCriterion (Stable H) :=
  (splitGroup_points k).relativeCR_iff

end SplitG2
