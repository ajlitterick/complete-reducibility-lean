import AlgGroups.Structure.Dynamic.HopfRestriction
import AlgGroups.Structure.Dynamic.RelativeParabolics

/-! # Intrinsic parabolics from ambient relative parabolics -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  (I : Ideal A) [I.IsHopfIdeal k]

theorem cocharacter_ofHopfIdeal_eq (c : Cocharacter k (Spec[k] (A ⧸ I))) :
    (ClosedSubgroupScheme.ofHopfIdeal k A I).cocharacter k c = cocharOfQuotient I c :=
  Cocharacter.ext k (cocharOfQuotient_hom I c).symm

theorem comap_parabolic_ofHopfIdeal (c : Cocharacter k (Spec[k] (A ⧸ I))) :
    (dynamicParabolic k A ((ClosedSubgroupScheme.ofHopfIdeal k A I).cocharacter k c)).comap
      (hopfQuotientPoints (k := k) I) = dynamicParabolic k (A ⧸ I) c := by
  rw [cocharacter_ofHopfIdeal_eq,comap_dynamicParabolic I
    (cocharFactorsThrough_cocharOfQuotient_self I c),cocharRestrict_cocharOfQuotient]

theorem isRParabolic_iff_comap_relative {P : Subgroup (Points (Spec[k] (A ⧸ I)) (baseSpec k))} :
    IsRParabolic k (A ⧸ I) P ↔
      ∃ Q, IsRelativeRParabolic k A (ClosedSubgroupScheme.ofHopfIdeal k A I) Q ∧
        P = Q.comap (hopfQuotientPoints (k := k) I) := by
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨_,⟨c,rfl⟩,(comap_parabolic_ofHopfIdeal I c).symm⟩
  · rintro ⟨_,⟨c,rfl⟩,rfl⟩
    exact ⟨c,comap_parabolic_ofHopfIdeal I c⟩

end AlgebraicGeometry.GroupScheme
