import CompleteReducibility.Absolute

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme
open scoped MonoidalCategory MonObj

namespace Examples

universe u
variable {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]
  (H : Subgroup (Matrix.GeneralLinearGroup n k))

-- A GL-completely reducible subgroup admits invariant complements over the given field.
theorem invariantComplement (hH : IsGCompletelyReducible k (GLHopf k n) (H.map (GL.ofMatrix k).toMonoidHom))
    (W : Subrepresentation (GL.representation k H)) :
    ∃ W' : Subrepresentation (GL.representation k H), IsCompl W W' := by
  have hss := (GL.isGCompletelyReducible_iff_isSemisimpleRepresentation H).mp hH
  exact hss.exists_isCompl W

-- Use semisimplicity in the opposite direction for relative CR with K = G.
theorem matrixRelativeCR (hss : (GL.representation k H).IsSemisimpleRepresentation) :
    IsRelativelyGCompletelyReducible k (GLHopf k n) (ClosedSubgroupScheme.top _)
      (H.map (GL.ofMatrix k).toMonoidHom) :=
  isRelativelyGCompletelyReducible_top_iff.mpr
    ((GL.isGCompletelyReducible_iff_isSemisimpleRepresentation H).mpr hss)

-- Complete reducibility on rational points can also be tested using algebra maps.
theorem crForHopfIdeal {A : Type u} [CommRing A] [HopfAlgebra k A]
    (I : Ideal A) [I.IsHopfIdeal k] (h : IsGCR (killSubgroup (k := k) I)) :
    IsGCompletelyReducible k A
      ((ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup (baseSpec k)) :=
  (isGCR_killSubgroup_iff I).mp h

-- For a subgroup scheme itself the corresponding predicates have a separate namespace.
theorem crForScheme {A : Type u} [CommRing A] [HopfAlgebra k A]
    (S : ClosedSubgroupScheme (Spec[k] A)) (h : ClosedSubgroupScheme.IsGIrreducible k A S) :
    ClosedSubgroupScheme.IsRelativelyGCompletelyReducible k A (ClosedSubgroupScheme.top _) S :=
  ClosedSubgroupScheme.isRelativelyGCompletelyReducible_top_iff.mpr h.isGCompletelyReducible

-- Pass from an abstract subgroup to the group of points of its Zariski closure.
theorem pointsOfClosure [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] (J : Subgroup (GPoints k A)) (h : IsGCR J) :
    IsGCompletelyReducible k A ((zariskiClosure k A J).pointsSubgroup (baseSpec k)) :=
  (isGCR_killSubgroup_iff (vanishingIdeal k A J)).mp ((isGCR_iff_closure J).mp h)

end Examples
