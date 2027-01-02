import CompleteReducibility.SchemeCR
import AlgGroups.Foundations.Morphisms.Coordinates

/-! # Absolute and relative complete reducibility for the full acting group

The point versions of the two equivalences are in `CompleteReducibility.RelativeCR`.
Here the subgroup being tested can itself be a closed subgroup scheme.
The two containments between parabolics belong to a preorder on schemes.
No detection on rational points is involved.
-/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {R A : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A]

/-- Apply irreducibility on points by dot notation. -/
theorem IsGIrreducible.isGCompletelyReducible
    {H : Subgroup (Points (Spec[R] A) (baseSpec R))} (h : IsGIrreducible R A H) :
    IsGCompletelyReducible R A H :=
  isGCompletelyReducible_of_isGIrreducible R A h

namespace ClosedSubgroupScheme

variable {H : ClosedSubgroupScheme (Spec[R] A)}

/-- Taking the whole group as actor recovers absolute complete reducibility of schemes. -/
theorem isRelativelyGCompletelyReducible_top_iff :
    IsRelativelyGCompletelyReducible R A (top _) H ↔ IsGCompletelyReducible R A H := by
  simp only [IsRelativelyGCompletelyReducible, IsGCompletelyReducible, top_cocharacter]
  rfl

/-- Taking the whole group as actor recovers absolute irreducibility of schemes. -/
theorem isRelativelyGIrreducible_top_iff :
    IsRelativelyGIrreducible R A (top _) H ↔ IsGIrreducible R A H := by
  simp only [IsRelativelyGIrreducible, IsGIrreducible, top_cocharacter]
  rfl

/-- An irreducible closed subgroup scheme is completely reducible. -/
theorem IsGIrreducible.isGCompletelyReducible (h : IsGIrreducible R A H) :
    IsGCompletelyReducible R A H :=
  isRelativelyGCompletelyReducible_top_iff.mp
    (isRelativelyGIrreducible_top_iff.mpr h).isRelativelyGCompletelyReducible

end ClosedSubgroupScheme

/-- Complete reducibility on algebra maps killing `I` agrees with complete
reducibility on the rational points of the corresponding closed subgroup scheme.
Both sides are tests on points. -/
theorem isGCR_killSubgroup_iff {k B : Type u} [Field k] [CommRing B] [HopfAlgebra k B]
    (I : Ideal B) [I.IsHopfIdeal k] :
    IsGCR (killSubgroup (k := k) I) ↔
      IsGCompletelyReducible k B ((ClosedSubgroupScheme.ofHopfIdeal k B I).pointsSubgroup
        (baseSpec k)) := by
  change IsGCompletelyReducible k B ((killSubgroup (k := k) I).map
    (affinePointsEquiv (R := k) (A := B) (T := k)).toMonoidHom) ↔ _
  rw [map_killSubgroup_affinePointsEquiv]

end AlgebraicGeometry.GroupScheme
