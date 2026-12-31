import AlgGroups.Foundations.IdentityComponent

/-! # The identity component for a subgroup with integral coordinate ring -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]

/-- The preimage of the identity component ideal in the original coordinates. -/
theorem component_comap_of_domain :
    Ideal.comap (Ideal.Quotient.mk I) (identityComponentIdeal k (A ⧸ I)) = I := by
  have h := (connectedSpace_spec_iff_identityComponentIdeal_eq_bot k (A ⧸ I)).mp
    ((connectedSpace_spec_iff_isDomain k (A ⧸ I)).mpr inferInstance)
  rw [h]
  ext x
  rw [Ideal.mem_comap,Ideal.mem_bot,Ideal.Quotient.eq_zero_iff_mem]

/-- A subgroup presented by a prime Hopf ideal is its own reduced identity component. -/
theorem identityComponent_eq_of_domain :
    (ClosedSubgroupScheme.ofHopfIdeal k A I).identityComponent k A =
      ClosedSubgroupScheme.ofHopfIdeal k A I := by
  let H := ClosedSubgroupScheme.ofHopfIdeal k A I
  have : IsReduced H.carrier.left := by
    change IsReduced (Spec ↧(A ⧸ I))
    infer_instance
  have : ConnectedSpace H.carrier.left := by
    change ConnectedSpace (Spec ↧(A ⧸ I))
    infer_instance
  have he : H.identityComponentIdeal k A = I := le_antisymm
    ((ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff I _).mp
      (ClosedSubgroupScheme.le_identityComponent_of_connected k A (H := H) (K := H) le_rfl))
    ((ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff _ I).mp (H.identityComponent_le k A))
  have same (J : Ideal A) [J.IsHopfIdeal k] (hj : J = I) :
      ClosedSubgroupScheme.ofHopfIdeal k A J = H := by subst J; rfl
  exact same _ he

end AlgebraicGeometry.GroupScheme
