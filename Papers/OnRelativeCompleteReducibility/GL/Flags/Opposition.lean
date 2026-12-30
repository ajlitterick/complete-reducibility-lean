import Papers.OnRelativeCompleteReducibility.GL.Flags.IntersectionCuts

/-! # Flag opposition and the common-Levi criterion -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open FlagParabolics

variable {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]
  {F D : Set (Submodule k (n → k))} {U W : Submodule k (n → k)}
  {H P Q : Subgroup (Pt k n)}

/-- The two lists of cuts can be tested separately. -/
theorem opposite_iff_split (hp : IsRParabolic k _ P) (hq : IsRParabolic k _ Q) :
    Opposite (steps P) (steps Q) ↔
      ∀ U ∈ steps P ∪ steps Q, ∃ W ∈ steps (P ⊓ Q), IsCompl U W := by
  constructor
  · rintro h U (hu|hu)
    · exact (complement_inf_iff hp hq hu).mpr (h.1 U hu)
    · rw [inf_comm]
      exact (complement_inf_iff hq hp hu).mpr (h.2 U hu)
  · intro h
    refine ⟨fun U hu => (complement_inf_iff hp hq hu).mp (h U (.inl hu)),?_⟩
    intro U hu
    rw [inf_comm] at h
    exact (complement_inf_iff hq hp hu).mp (h U (.inr hu))

lemma complement_of_le_levi (hl : IsRLeviOf k _ H P) (hle : Q ≤ H) (hu : U ∈ steps P) :
    ∃ W ∈ steps Q, IsCompl U W := by
  obtain ⟨c,rfl,rfl⟩ := hl
  obtain ⟨W,hw,hc⟩ := (opposite_neg c).1 U hu
  rw [← dynamicParabolic_inter_neg] at hle
  exact ⟨_,steps_anti (hle.trans inf_le_right) hw,hc⟩

/-- Containment in some Levi on each side already implies opposition. -/
theorem opposite_iff_le_levi (hp : IsRParabolic k _ P) (hq : IsRParabolic k _ Q) :
    Opposite (steps P) (steps Q) ↔
      (∃ L, IsRLeviOf k _ L P ∧ P ⊓ Q ≤ L) ∧ (∃ L, IsRLeviOf k _ L Q ∧ P ⊓ Q ≤ L) := by
  constructor
  · intro h
    obtain ⟨c,rfl,rfl⟩ := (opposite_iff_signed hp hq).mp h
    rw [dynamicParabolic_inter_neg]
    exact ⟨⟨_,⟨c,rfl,rfl⟩,le_rfl⟩,⟨_,⟨c.neg,rfl,(dynamicLevi_neg c).symm⟩,le_rfl⟩⟩
  · rintro ⟨⟨L,hL,hl⟩,⟨M,hM,hm⟩⟩
    apply (opposite_iff_split hp hq).mpr
    rintro U (hu|hu)
    · exact complement_of_le_levi hL hl hu
    · exact complement_of_le_levi hM hm hu

theorem opposite_iff_commonLevi (hp : IsRParabolic k _ P) (hq : IsRParabolic k _ Q) :
    Opposite (steps P) (steps Q) ↔ IsRLeviOf k _ (P ⊓ Q) P ∧ IsRLeviOf k _ (P ⊓ Q) Q := by
  constructor
  · intro h
    obtain ⟨c,rfl,rfl⟩ := (opposite_iff_signed hp hq).mp h
    rw [dynamicParabolic_inter_neg]
    exact ⟨⟨c, rfl, rfl⟩, ⟨c.neg, rfl, (dynamicLevi_neg c).symm⟩⟩
  · rintro ⟨hl,hr⟩
    exact (opposite_iff_le_levi hp hq).mpr ⟨⟨_,hl,le_rfl⟩,⟨_,hr,le_rfl⟩⟩

section Relative

variable [IsAlgClosed k] {d : ℕ} {K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin d)))}
  {A B : Subgroup (Pt k (Fin d))}

theorem opposite_iff_partner (hk : K.IsReductive k)
    (hp : IsRelativeRParabolic k _ K A) (hq : IsRelativeRParabolic k _ K B) :
    Opposite (steps A) (steps B) ↔ IsRelativeParabolicPartner k _ K A B :=
  (opposite_iff_commonLevi hp.isRParabolic hq.isRParabolic).trans
    (isRelativeParabolicPartner_iff_common_levi (glHopf_isReductive k d) hk hp hq).symm

end Relative

end AlgebraicGeometry.GroupScheme.«GL»
