import CompleteReducibility.Relative

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme
open scoped MonoidalCategory MonObj Pointwise

namespace Examples

universe u
variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  (K : ClosedSubgroupScheme (Spec[k] A))
  (H : Subgroup (Points (Spec[k] A) (baseSpec k)))

-- A point of K can conjugate H without affecting relative complete reducibility.
theorem relativeConjugate (x : Points K.carrier (baseSpec k)) (hi : IsRelativelyGIrreducible k A K H) :
    IsRelativelyGCompletelyReducible k A K (MulAut.conj (x ≫ K.incl) • H) :=
  (isRelativelyGCompletelyReducible_conj_iff K x H).mpr hi.isRelativelyGCompletelyReducible

-- Given a cocharacter of K, obtain the witness in the unipotent conjugacy criterion.
theorem chooseUnipotent [IsAlgClosed k] (hG : IsReductive k (Spec[k] A))
    (hH : IsRelativelyGCompletelyReducible k A K H)
    (c : Cocharacter k K.carrier) (hc : H ≤ dynamicParabolic k A (K.cocharacter k c)) :
    ∃ u ∈ dynamicUnipotent k A (K.cocharacter k c) ⊓ K.pointsSubgroup (baseSpec k),
      H ≤ dynamicLevi k A
        (Cocharacter.conj k ((baseSpecIsoUnit k).inv ≫ u) (K.cocharacter k c)) := by
  have h := (isRelativelyGCompletelyReducible_iff_unipotentConjCondition_of_isReductive
    hG K H).mp hH
  exact h _ ⟨c, rfl⟩ hc

-- To work with elements of the original Levi, use the pointwise version.
theorem moveElement [IsAlgClosed k] (hG : IsReductive k (Spec[k] A))
    (hH : IsRelativelyGCompletelyReducible k A K H)
    (c : Cocharacter k K.carrier) (hc : H ≤ dynamicParabolic k A (K.cocharacter k c))
    (x : Points (Spec[k] A) (baseSpec k)) (hx : x ∈ H) :
    ∃ u ∈ K.pointsSubgroup (baseSpec k), u⁻¹ * x * u ∈ dynamicLevi k A (K.cocharacter k c) := by
  obtain ⟨u, hu, hl⟩ := hH.exists_unipotent_conjugator hG c hc
  exact ⟨u, hu.2, hl x hx⟩

-- The preimage of the Hopf ideal of the reduced identity component is a Hopf ideal.
theorem reduceActor [IsAlgClosed k] [Algebra.FiniteType k A]
    (I : Ideal A) [I.IsHopfIdeal k]
    (h : IsRelativelyGCompletelyReducible k A (ClosedSubgroupScheme.ofHopfIdeal k A I) H) :
    IsRelativelyGCompletelyReducible k A (ClosedSubgroupScheme.ofHopfIdeal k A
      ((identityComponentIdeal k (A ⧸ I)).comap (Ideal.Quotient.mk I))) H :=
  (component_actor I H).mp h

end Examples
