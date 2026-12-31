import AlgGroups.Structure.Dynamic.LeviEqualRadicals
import Papers.OnRelativeCompleteReducibility.Opposition.OppositionByRadicals
import Papers.OnRelativeCompleteReducibility.Parabolics.UnipotentOrder

/-! # Nested parabolics with the same unipotent radical -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]

variable {c d : Cocharacter k (Spec[k] A)}

/-- If no unipotent directions are lost on enlargement, only the
components can change. -/
theorem parabolic_inf_identityComponent_eq_of_unipotent_le [Algebra.FiniteType k A]
    (hG : IsReductive k (Spec[k] A))
    (hp : dynamicParabolic k A c ≤ dynamicParabolic k A d)
    (hu : dynamicUnipotent k A c ≤ dynamicUnipotent k A d) :
    dynamicParabolic k A c ⊓ (identityComponent k A).pointsSubgroup (baseSpec k) =
      dynamicParabolic k A d ⊓ (identityComponent k A).pointsSubgroup (baseSpec k) := by
  have hQ : IsRelativeRParabolic k A (ClosedSubgroupScheme.top _) (dynamicParabolic k A d) :=
    isRelativeRParabolic_top_iff.mpr ⟨d, rfl⟩
  obtain ⟨e, he, hd⟩ : ∃ e : Cocharacter k (Spec[k] A),
      dynamicParabolic k A d = dynamicParabolic k A e ∧
        CocharFactorsThrough (dynamicLeviIdeal k A c) e := by
    obtain ⟨a, ha, hd⟩ := hQ.exists_cocharacter_in_levi_of_le (c := c) hp
    exact ⟨_, ha, hd⟩
  have hu' := hu.trans (dynamicUnipotent_antitone hG he.ge)
  have hl := inf_dynamicLevi_eq_of_unipotent_le hG hd (hp.trans he.le) hu'
  rw [← dynamicParabolic_inter_neg, ← inf_assoc, inf_eq_left.mpr (hp.trans he.le)] at hl
  have hd' := (CocharFactorsThrough.neg _ hd).levi_symm
  rw [he]
  have hb := (isRLevi_inf_iff_inf_identityComponent_eq_neg hG hd').mp
    ⟨c, (inf_comm _ _).trans hl⟩
  rwa [Cocharacter.neg_involutive] at hb

theorem parabolic_eq_of_unipotent_le [ConnectedSpace (Spec ↧A)]
    (hG : IsReductive k (Spec[k] A)) (hp : dynamicParabolic k A c ≤ dynamicParabolic k A d)
    (hu : dynamicUnipotent k A c ≤ dynamicUnipotent k A d) :
    dynamicParabolic k A c = dynamicParabolic k A d := by
  have := finiteType_of_isReductive hG
  have := isReduced_of_isReductive hG
  simpa only [identityComponent_pointsSubgroup_eq_top, inf_top_eq] using
    parabolic_inf_identityComponent_eq_of_unipotent_le hG hp hu

end AlgebraicGeometry.GroupScheme
