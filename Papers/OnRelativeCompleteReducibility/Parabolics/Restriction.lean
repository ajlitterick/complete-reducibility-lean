import AlgGroups.Structure.Dynamic.HopfRestriction
import Papers.OnRelativeCompleteReducibility.Opposition.Overgroups

/-!
# Restriction of parabolics, Levis and their unipotent subgroups

The point map from a closed subgroup given by a Hopf ideal is injective.
For a cocharacter of the subgroup, the images of all three point groups
are the corresponding ambient groups intersected with the subgroup.
For reductive subgroups we can therefore compare both signs inside them.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  (I : Ideal A) [I.IsHopfIdeal k] {c d : Cocharacter k (Spec[k] A)}

/-- Transfer a parabolic inclusion from a reductive subgroup to the
opposite signs inside that same subgroup. The ambient group is arbitrary. -/
theorem dynamicParabolic_neg_inf_le_iff [IsAlgClosed k]
    (hred : IsReductive k (Spec[k] (A ⧸ I)))
    (hc : CocharFactorsThrough I c) (hd : CocharFactorsThrough I d)
    (hcd : CocharFactorsThrough (dynamicLeviIdeal k A c) d) :
    dynamicParabolic k A c.neg ⊓ (ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup
      (baseSpec k) ≤ dynamicParabolic k A d.neg ↔
    dynamicParabolic k A c ⊓ (ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup
      (baseSpec k) ≤ dynamicParabolic k A d := by
  rw [← map_dynamicParabolic_cocharRestrict I (CocharFactorsThrough.neg _ hc),
    Subgroup.map_le_iff_le_comap, comap_dynamicParabolic I (CocharFactorsThrough.neg _ hd),
    cocharRestrict_neg I c hc, cocharRestrict_neg I d hd]
  rw [← map_dynamicParabolic_cocharRestrict I hc,
    Subgroup.map_le_iff_le_comap, comap_dynamicParabolic I hd]
  exact dynamicParabolic_neg_le_iff hred
    ((cocharFactorsThrough_dynamicLevi_cocharRestrict_iff I hc hd).mpr hcd)

end AlgebraicGeometry.GroupScheme
