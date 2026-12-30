import Papers.OnRelativeCompleteReducibility.GL.GroundField.GroundFamily
import Papers.OnRelativeCompleteReducibility.Rationality.Defined.Theorems

/-! # The flag criterion over F with a geometric acting subgroup -/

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

variable [IsAlgClosed k]

theorem definedPartner_iff_signed (hd : Tested K D) (he : Tested K E) :
    DefinedPartner F (acting F K) (groundStab k D) (groundStab k E) ↔
      SignedFlags K (extendSpace k '' D) (extendSpace k '' E) := by
  constructor
  · intro h
    obtain ⟨a,hp,hq⟩ := partner_iff.mp h.1
    exact ⟨a,by rw [← hp]; exact flag_groundStab hd.step,
      by rw [← hq]; exact flag_groundStab he.step⟩
  · intro h
    refine ⟨partner_iff.mpr ?_,hd.defined.2,he.defined.2⟩
    rw [geometric_groundStab,geometric_groundStab]
    exact h.partner

/-- The full flag test only requires K to be a closed subgroup scheme.
No F-model of K is needed. Both flags are over F and the common
cocharacter exhibiting the two signs may be geometric. -/
theorem relativeCR_iff_tested :
    RelativeCR F K H ↔
      ∀ D : Set (Submodule F (Fin n → F)), Tested K D → Stable H (extendSpace k '' D) →
        ∃ E : Set (Submodule F (Fin n → F)), Tested K E ∧ Stable H (extendSpace k '' E) ∧
          SignedFlags K (extendSpace k '' D) (extendSpace k '' E) := by
  have hg := reductive F k n
  constructor
  · intro h D hd hs
    have hh := stable_groundStab.mp hs
    obtain ⟨Q,hq,ht⟩ := (definedWitness_iff_exists_partner hg hd.defined.2 hh).mp
      (h _ hd.defined.1 hd.defined.2 hh)
    obtain ⟨E,he,rfl⟩ := defined_relative_iff.mp hq.right
    exact ⟨E,he,stable_groundStab.mpr ht,(definedPartner_iff_signed hd he).mp hq⟩
  · intro h P hp hf hh
    obtain ⟨D,hd,rfl⟩ := defined_relative_iff.mp ⟨hp,hf⟩
    obtain ⟨E,he,hs,ho⟩ := h D hd (stable_groundStab.mpr hh)
    exact (definedWitness_iff_exists_partner hg hf hh).mpr
      ⟨_,(definedPartner_iff_signed hd he).mpr ho,stable_groundStab.mp hs⟩

lemma signed_iff_opposite (hk : K.IsReductive k) (hd : Tested K D) (he : Tested K E) :
    SignedFlags K (extendSpace k '' D) (extendSpace k '' E) ↔ Opposite D E := by
  refine ⟨fun h => (extendSpace_opposite_iff k).mp h.opposite,fun h => ?_⟩
  have ho := (extendSpace_opposite_iff k).mpr h
  rw [← (Allowed.flag hd).stabilizer.2, ← (Allowed.flag he).stabilizer.2] at ho
  obtain ⟨a,hp,hq⟩ := (opposite_iff_partner hk (Allowed.stab hd) (Allowed.stab he)).mp ho
  exact ⟨a,by rw [← hp,(Allowed.flag hd).stabilizer.2],
    by rw [← hq,(Allowed.flag he).stabilizer.2]⟩

theorem relativeCR_iff_opposite (hk : K.IsReductive k) :
    RelativeCR F K H ↔
      ∀ D : Set (Submodule F (Fin n → F)), Tested K D → Stable H (extendSpace k '' D) →
        ∃ E : Set (Submodule F (Fin n → F)), Tested K E ∧
          Stable H (extendSpace k '' E) ∧ Opposite D E := by
  rw [relativeCR_iff_tested]
  refine forall_congr' fun D => forall_congr' fun hd => forall_congr' fun _ => ?_
  exact exists_congr fun E => and_congr_right fun he =>
    and_congr_right fun _ => signed_iff_opposite hk hd he

end Model

end AlgebraicGeometry.GroupScheme.«GL»
