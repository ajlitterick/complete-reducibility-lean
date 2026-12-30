import Papers.OnRelativeCompleteReducibility.GL.GroundField.GroundRealization

/-! # The minimal nonempty ground-field flags -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

namespace Model

variable {F k : Type u} [Field F] [Field k] [Algebra F k] {n : ℕ}

variable {K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin n)))}
  {P Q : Subgroup (Point F k n)} {H : Subgroup (Pt k (Fin n))}
  {c : Cocharacter k (Spec[k] (Coord F k n))}
  {D E : Set (Submodule F (Fin n → F))}

/-- Minimality among F-flags whose extensions are allowed. -/
def MinimalTest (K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin n))))
    (D : Set (Submodule F (Fin n → F))) : Prop :=
  Minimal (fun E => Tested K E ∧ E.Nonempty) D

lemma MinimalTest.tested (h : MinimalTest K D) : Tested K D := h.prop.1

lemma groundStab_le (hd : IsStepFlag D) (he : IsStepFlag E) :
    groundStab k D ≤ groundStab k E ↔ E ⊆ D := by
  rw [← flag_le (groundStab_parabolic he),flag_groundStab hd,flag_groundStab he]
  exact ⟨fun h _ hx => (extendSpace_injective k).mem_set_image.mp (h (Set.mem_image_of_mem _ hx)),
    Set.image_mono⟩

lemma groundStab_eq_top (hd : IsStepFlag D) :
    groundStab k D = ⊤ ↔ D = ∅ := by
  have h0 : IsStepFlag (∅ : Set (Submodule F (Fin n → F))) := ⟨by simp,by simp⟩
  have he : groundStab k (∅ : Set (Submodule F (Fin n → F))) = ⊤ := by
    rw [groundStab,Set.image_empty,flagStab_empty,Subgroup.comap_top]
  rw [← he, le_antisymm_iff, groundStab_le hd h0, groundStab_le h0 hd]
  simp

variable [IsAlgClosed k]

lemma maximal_groundStab_iff (hd : Tested K D) :
    IsMaximalDefinedParabolic F (acting F K) (groundStab k D) ↔ MinimalTest K D := by
  constructor
  · intro hp
    refine ⟨⟨hd,Set.ne_empty_iff_nonempty.mp (mt (groundStab_eq_top (k := k) hd.step).mpr
      hp.prop.2)⟩,?_⟩
    rintro E ⟨he,hn⟩ hs
    exact (groundStab_le (k := k) he.step hd.step).mp (hp.2 ⟨he.defined,
      mt (groundStab_eq_top he.step).mp hn.ne_empty⟩
        ((groundStab_le hd.step he.step).mpr hs))
  · intro h
    refine ⟨⟨hd.defined,mt (groundStab_eq_top hd.step).mp h.prop.2.ne_empty⟩,?_⟩
    rintro Q ⟨hq,hn⟩ hle
    obtain ⟨E,he,rfl⟩ := defined_relative_iff.mp hq
    exact (groundStab_le he.step hd.step).mpr (h.2 ⟨he,
      Set.ne_empty_iff_nonempty.mp (mt (groundStab_eq_top (k := k) he.step).mpr hn)⟩
        ((groundStab_le hd.step he.step).mp hle))

theorem maximal_iff :
    IsMaximalDefinedParabolic F (acting F K) P ↔ ∃ D, MinimalTest K D ∧ P = groundStab k D := by
  constructor
  · intro hp
    obtain ⟨D,hd,rfl⟩ := defined_relative_iff.mp hp.prop.1
    exact ⟨D,(maximal_groundStab_iff hd).mp hp,rfl⟩
  · rintro ⟨_,h,rfl⟩
    exact (maximal_groundStab_iff h.tested).mpr h

/-- The signed form of the minimal flag test. The two flags are over F.
The cocharacter providing the signs can then also be chosen over F. -/
theorem relativeCR_iff_minimal_signed (hr : HasRationalRepresentatives F (acting F K)) :
    RelativeCR F K H ↔
      ∀ D : Set (Submodule F (Fin n → F)), MinimalTest K D → Stable H (extendSpace k '' D) →
        ∃ E : Set (Submodule F (Fin n → F)), MinimalTest K E ∧
          Stable H (extendSpace k '' E) ∧ SignedFlags K (extendSpace k '' D) (extendSpace k '' E) := by
  have := domain F k n
  rw [RelativeCR,hr.maximal (reductive F k n)]
  constructor
  · intro h D hd hs
    obtain ⟨Q,hq,hp,hh⟩ := h _ ((maximal_groundStab_iff hd.tested).mpr hd)
      (stable_groundStab.mp hs)
    obtain ⟨E,he,rfl⟩ := maximal_iff.mp hq
    exact ⟨E,he,stable_groundStab.mpr hh,
      (definedPartner_iff_signed hd.tested he.tested).mp hp⟩
  · intro h P hp hh
    obtain ⟨D,hd,rfl⟩ := maximal_iff.mp hp
    obtain ⟨E,he,hs,ho⟩ := h D hd (stable_groundStab.mpr hh)
    exact ⟨_,(maximal_groundStab_iff he.tested).mpr he,
      (definedPartner_iff_signed hd.tested he.tested).mpr ho,stable_groundStab.mp hs⟩

theorem relativeCR_iff_minimal (hr : HasRationalRepresentatives F (acting F K)) (hk : K.IsReductive k) :
    RelativeCR F K H ↔
      ∀ D : Set (Submodule F (Fin n → F)), MinimalTest K D → Stable H (extendSpace k '' D) →
        ∃ E : Set (Submodule F (Fin n → F)), MinimalTest K E ∧
          Stable H (extendSpace k '' E) ∧ Opposite D E := by
  rw [relativeCR_iff_minimal_signed hr]
  refine forall_congr' fun D => forall_congr' fun hd => forall_congr' fun _ => ?_
  exact exists_congr fun E => and_congr_right fun he =>
    and_congr_right fun _ => signed_iff_opposite hk hd.tested he.tested

end Model

end AlgebraicGeometry.GroupScheme.«GL»
