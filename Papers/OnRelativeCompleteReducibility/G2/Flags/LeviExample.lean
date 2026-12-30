import Papers.OnRelativeCompleteReducibility.G2.Flags.Criterion
import Papers.OnRelativeCompleteReducibility.GL.Levis.LeviCriterion

/-! # The Levi example after Theorem A.1 -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

theorem SignedFlags.minimal {k : Type u} [Field k] [IsAlgClosed k] {d : ℕ}
    {K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin d)))}
    {F D : Set (Submodule k (Fin d → k))} (h : SignedFlags K F D) (hf : MinimalFlag K F) :
    MinimalFlag K D := by
  have hp := (minimalFlag_steps h.left.stab).mp
    (show MinimalFlag K (steps (flagStab F)) by rwa [h.left.flag.stabilizer.2])
  have hd := (minimalFlag_steps h.right.stab).mpr (h.partner.isMaximal (glHopf_isReductive k d) hp)
  rwa [h.right.flag.stabilizer.2] at hd

end AlgebraicGeometry.GroupScheme.«GL»

open AlgebraicGeometry.GroupScheme AlgebraicGeometry.GroupScheme.«GL»

namespace SplitG2

variable {k : Type u} [Field k] [IsAlgClosed k]
  {K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin 7)))}
  {H P : Subgroup (Pt k (Fin 7))} {U W : Space k} {x : V k}
  {F D : Set (Space k)} {g : Pt k (Fin 7)}

lemma IsPlane.minimal (hu : IsPlane U) : MinimalFlag (splitGroup k) (planeFlag U) :=
  (splitGroup_points k).minimal_iff.mpr (.inr ⟨U,hu,rfl⟩)

lemma IsPlane.stepFlag (hu : IsPlane U) : IsStepFlag (planeFlag U) := hu.minimal.1.1.flag

theorem IsPlane.levi_test (hu : IsPlane U) (hl : IsRLeviOf k _ H (flagStab (planeFlag U)))
    (hd : StableOpposite H (planeFlag U) D) :
    IsRelativelyGCompletelyReducible k _ (splitGroup k) H ↔
      ∃ W, IsPlane W ∧ D = planeFlag W := by
  rw [hd.relativeCR_iff hu.minimal.1.1 hl]
  constructor
  · intro h
    obtain ⟨W,hw,he,-⟩ := hu.opposite
      ((splitGroup_points k).minimal_iff.mp (h.minimal hu.minimal)) hd.2.1
    exact ⟨W,hw,he⟩
  · rintro ⟨W,hw,rfl⟩
    exact Wall.opp_signed (splitGroup_points k) (.inr ⟨_,hu,rfl⟩) (.inr ⟨_,hw,rfl⟩) hd.2.1

/-- The asserted isomorphism of point groups, the stronger conclusion
that there is no invariant line at all, and the relative test on the
unique stable complementary flag. -/
theorem plane_levi_example (hu : IsPlane U) (hl : IsRLeviOf k _ H (flagStab (planeFlag U))) :
    Nonempty (H ≃* Matrix.GeneralLinearGroup (Fin 2) k ×
      Matrix.GeneralLinearGroup (Fin 3) k × Matrix.GeneralLinearGroup (Fin 2) k) ∧
    (∀ Z : Space k, Module.finrank k Z = 1 → ¬Stable H {Z}) ∧
    (∃! D, StableOpposite H (planeFlag U) D) ∧
    (∀ D, StableOpposite H (planeFlag U) D →
      (IsRelativelyGCompletelyReducible k _ (splitGroup k) H ↔
        ∃ W, IsPlane W ∧ D = planeFlag W)) := by
  have : Infinite kˣ := infinite_units_of_infinite_field
  have hx := existsUnique_stableOpposite hu.stepFlag hl
  obtain ⟨D,hd⟩ := hx.exists
  obtain ⟨W,N,rfl,hp⟩ := hd.1.opposite_pair hd.2.1 hu.1.isotropic
  have he : H = flagStab {U,perp U} ⊓ flagStab {W,N} := (hd.inf_eq hu.stepFlag hl).symm
  have hw : Module.finrank k W = 2 := by
    have := compl_dim_sum hp.second
    rw [hu.dim_perp] at this
    exact Nat.add_right_cancel (show _ = 2 + 5 from this)
  have hb : Module.finrank k (perp U ⊓ N : Space k) = 3 := by
    have := hp.middle_dim
    rw [hu.dim_perp,hu.2] at this
    exact Nat.add_right_cancel (show _ = 3 + 2 from this)
  refine ⟨⟨(MulEquiv.subgroupCongr he).trans (hp.productEquiv hu.2 hb hw)⟩, ?_, hx,
    fun _ => hu.levi_test hl⟩
  intro Z hz hs
  rw [he] at hs
  have hn : Z ≠ ⊥ := by
    rintro rfl
    rw [finrank_bot] at hz
    omega
  have hd := hp.stable_dim (le_refl 2) hu.2.ge (by rw [hu.2, hu.dim_perp]; decide) hw.ge hs hn
  exact (show ¬2 ≤ 1 by decide) (hd.trans hz.le)

end SplitG2
