import AlgGroups.Cocharacters

/-! # Opposite cocharacters and Levi factors -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme
open scoped MonoidalCategory MonObj

namespace Examples

universe u

/-- A point extending in both directions lies in the Levi. -/
theorem inLevi {R A : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A]
    (c : Cocharacter R (Spec[R] A)) (x : Points (Spec[R] A) (baseSpec R))
    (hp : x ∈ dynamicParabolic R A c) (hn : x ∈ dynamicParabolic R A c.neg) :
    x ∈ (dynamicLeviScheme R A c).pointsSubgroup (baseSpec R) := by
  rw [dynamicLeviScheme_pointsSubgroup, ← dynamicParabolic_inter_neg]
  exact ⟨hp, hn⟩

/-- Factor a rational point given as an algebra map over a field. -/
theorem factorPoint {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
    (c : Cocharacter k (Spec[k] A)) (g : GPoints k A)
    (hg : affinePointsEquiv g ∈ dynamicParabolic k A c) :
    ∃ l v : GPoints k A, KillsIdeal k A (dynamicLeviIdeal k A c) l ∧
      KillsIdeal k A (dynamicUnipotentIdeal k A c) v ∧ g = l * v :=
  exists_levi_mul_unipotent c ((killsIdeal_parabolic_iff_mem c g).mpr hg)

end Examples
