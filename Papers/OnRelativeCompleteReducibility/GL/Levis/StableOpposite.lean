import Papers.OnRelativeCompleteReducibility.GL.Weights.FlagTransport
import Papers.OnRelativeCompleteReducibility.GL.Levis.FlagRadical
import Papers.OnRelativeCompleteReducibility.GL.Levis.LeviTransport

/-! # The unique complementary flag stabilised by an ambient Levi -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

variable {k : Type u} [Field k] {d : ℕ}
  {K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin d)))}
  {F D : Set (Submodule k (Fin d → k))} {H : Subgroup (Pt k (Fin d))}

/-- D is a complementary flag to F stabilised by H. -/
def StableOpposite (H : Subgroup (Pt k (Fin d))) (F D : Set (Submodule k (Fin d → k))) : Prop :=
  IsStepFlag D ∧ Opposite F D ∧ Stable H D

lemma StableOpposite.common (hf : IsStepFlag F) (hd : StableOpposite H F D) :
    IsRLeviOf k _ (flagStab F ⊓ flagStab D) (flagStab F) ∧
    IsRLeviOf k _ (flagStab F ⊓ flagStab D) (flagStab D) := by
  rw [← opposite_iff_commonLevi hf.stabilizer.1 hd.1.stabilizer.1,
    hf.stabilizer.2,hd.1.stabilizer.2]
  exact hd.2.1

lemma StableOpposite.inf_eq (hf : IsStepFlag F) (hl : IsRLeviOf k _ H (flagStab F))
    (hd : StableOpposite H F D) : flagStab F ⊓ flagStab D = H := by
  have hle : H ≤ flagStab F := by
    obtain ⟨c,hp,rfl⟩ := hl
    rw [hp]
    exact dynamicLevi_le_dynamicParabolic _ _ _
  obtain ⟨c,hp,he⟩ := (hd.common hf).1
  have hi := (le_inf hle (stable_iff.mp hd.2.2)).trans he.le
  rw [hp] at hl
  exact he.trans (levi_eq_of_le hl hi).symm

lemma stableOpposite_iff : StableOpposite H F D ↔
    IsStepFlag D ∧ Opposite F D ∧ D ⊆ steps H := by
  refine and_congr_right fun hd => and_congr_right fun _ => ?_
  exact ⟨fun h U hu => ⟨(hd.2 _ hu).1,(hd.2 _ hu).2,h U hu⟩,
    fun h _ hu => (h hu).2.2⟩

lemma stableOpposite_neg (c : Cocharacter k (Spec[k] (GLHopf k (Fin d)))) :
    StableOpposite (dynamicLevi k _ c) (steps (dynamicParabolic k _ c))
      (steps (dynamicParabolic k _ c.neg)) := by
  refine ⟨isStepFlag_steps ⟨_,rfl⟩,opposite_neg c,?_⟩
  rw [stable_steps_iff ⟨_,rfl⟩,← dynamicParabolic_inter_neg]
  exact inf_le_right

theorem existsUnique_stableOpposite_iff (c : Cocharacter k (Spec[k] (GLHopf k (Fin d))))
    {g : WithConv (GLHopf k (Fin d) →ₐ[k] k)} {w : Fin d → ℤ}
    (he : cocharConj g c = cocharOfWeights k w) :
    (∃! D, StableOpposite (dynamicLevi k _ c) (steps (dynamicParabolic k _ c)) D) ↔
    Nontrivial kˣ ∨ {i | SingleWeight w i}.Subsingleton := by
  simp only [stableOpposite_iff]
  exact unique_levi_opposite_conj_iff c he

theorem existsUnique_stableOpposite [Nontrivial kˣ] (hf : IsStepFlag F)
    (hl : IsRLeviOf k _ H (flagStab F)) : ∃! D, StableOpposite H F D := by
  obtain ⟨c,hp,rfl⟩ := hl
  obtain ⟨_,_,he⟩ := diagonalize c
  have heq : steps (dynamicParabolic k _ c) = F := hp ▸ hf.stabilizer.2
  rw [← heq]
  exact (existsUnique_stableOpposite_iff c he).mpr (.inl inferInstance)

lemma StableOpposite.eq_neg [Nontrivial kˣ] (hf : IsStepFlag F) (hd : StableOpposite H F D)
    {c : Cocharacter k (Spec[k] (GLHopf k (Fin d)))}
    (hp : flagStab F = dynamicParabolic k _ c) (hl : H = dynamicLevi k _ c) :
    D = steps (dynamicParabolic k _ c.neg) := by
  refine (existsUnique_stableOpposite hf ⟨c,hp,hl⟩).unique hd ?_
  have heq : steps (dynamicParabolic k _ c) = F := hp ▸ hf.stabilizer.2
  rw [hl,← heq]
  exact stableOpposite_neg c

/-- For arbitrary K the signed version tests all stable allowed flags.
This statement uses the rational point subgroups over k itself. -/
theorem relativeCR_iff_signed_flags :
    IsRelativelyGCompletelyReducible k _ K H ↔
      ∀ F, Allowed K F → Stable H F → ∃ D, SignedFlags K F D ∧ Stable H D := by
  rw [isRelativelyGCompletelyReducible_iff_exists_partner]
  constructor
  · rintro h _ ⟨P,hp,rfl⟩ hs
    obtain ⟨Q,hq,hh⟩ := h P hp ((stable_steps_iff hp.isRParabolic).mp hs)
    refine ⟨steps Q,?_,(stable_steps_iff hq.right.isRParabolic).mpr hh⟩
    obtain ⟨c,he,hf⟩ := hq
    exact ⟨c,by rw [he],by rw [hf]⟩
  · intro h P hp hh
    obtain ⟨D,hd,hs⟩ := h _ ⟨P,hp,rfl⟩ ((stable_steps_iff hp.isRParabolic).mpr hh)
    exact ⟨flagStab D,by simpa only [flagStab_steps hp.isRParabolic] using hd.partner,
      stable_iff.mp hs⟩

lemma StableOpposite.signed_of_relativeCR
    (hf : Allowed K F) (hl : IsRLeviOf k _ H (flagStab F)) (hd : StableOpposite H F D)
    (hu : ∃! E, StableOpposite H F E)
    (h : IsRelativelyGCompletelyReducible k _ K H) : SignedFlags K F D := by
  have hs : Stable H F := by
    rw [stable_iff,← hd.inf_eq hf.flag hl]
    exact inf_le_left
  obtain ⟨E,he,hE⟩ := relativeCR_iff_signed_flags.mp h F hf hs
  have hE' : IsStepFlag E := by
    obtain ⟨c,_,rfl⟩ := he
    exact isStepFlag_steps ⟨_,rfl⟩
  exact hu.unique (show StableOpposite H F E from ⟨hE',he.opposite,hE⟩) hd ▸ he

variable [IsAlgClosed k]

/-- The ambient Levi is relatively CR exactly when its unique
stable complementary flag is realised with the other sign of an
allowed cocharacter. This holds for arbitrary closed K. -/
theorem StableOpposite.relativeCR_iff (hf : Allowed K F) (hl : IsRLeviOf k _ H (flagStab F))
    (hd : StableOpposite H F D) :
    IsRelativelyGCompletelyReducible k _ K H ↔ SignedFlags K F D := by
  constructor
  · have : Infinite kˣ := infinite_units_of_infinite_field
    exact hd.signed_of_relativeCR hf hl (existsUnique_stableOpposite hf.flag hl)
  · intro h
    rw [← hd.inf_eq hf.flag hl]
    exact h.partner.relativeCR_inf (glHopf_isReductive k d)

end AlgebraicGeometry.GroupScheme.«GL»
