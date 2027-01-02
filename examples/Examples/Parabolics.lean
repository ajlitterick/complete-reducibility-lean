import AlgGroups.Parabolics

/-! # Conjugating Levi subgroups within a parabolic -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme
open scoped MonoidalCategory MonObj

namespace Examples

universe u

/-- Choose the conjugator in K even though we compare the parabolics in G. -/
theorem conjugateLevis {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
    (hG : IsReductive k (Spec[k] A)) (K : ClosedSubgroupScheme (Spec[k] A))
    (c d : Cocharacter k K.carrier)
    (he : dynamicParabolic k A (K.cocharacter k c) = dynamicParabolic k A (K.cocharacter k d)) :
    ∃ u ∈ K.pointsSubgroup (baseSpec k) ⊓ dynamicUnipotent k A (K.cocharacter k c),
      dynamicLevi k A (Cocharacter.conj k ((baseSpecIsoUnit k).inv ≫ u) (K.cocharacter k c)) =
        dynamicLevi k A (K.cocharacter k d) := by
  obtain ⟨x, hu, hl⟩ := leviConjugacy_of_isReductive hG K c d he
  exact ⟨x ≫ K.incl, ⟨⟨x, rfl⟩, hu⟩, hl⟩

end Examples
