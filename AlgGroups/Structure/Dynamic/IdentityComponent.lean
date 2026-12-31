import AlgGroups.Structure.Levi.LeviTorus
import AlgGroups.Structure.Dynamic.DynamicSmooth
import AlgGroups.Foundations.IdentityComponent

/-! # Factorisation through the reduced identity component -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]

/-- Closed connected reduced subgroups of H lie in H°, in ideal form. -/
theorem ClosedSubgroupScheme.identityComponentIdeal_le_of_domain
    (H : ClosedSubgroupScheme (Spec[k] A)) (I : Ideal A) [I.IsHopfIdeal k]
    [IsDomain (A ⧸ I)] (h : ClosedSubgroupScheme.ofHopfIdeal k A I ≤ H) :
    H.identityComponentIdeal k A ≤ I := by
  have : IsReduced (ClosedSubgroupScheme.ofHopfIdeal k A I).carrier.left := by
    change IsReduced (Spec ↧(A ⧸ I))
    infer_instance
  have : ConnectedSpace (ClosedSubgroupScheme.ofHopfIdeal k A I).carrier.left := by
    change ConnectedSpace (Spec ↧(A ⧸ I))
    infer_instance
  exact (ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff I _).mp
    (ClosedSubgroupScheme.le_identityComponent_of_connected k A h)

/-- A cocharacter factoring through a closed subgroup already factors
through its reduced identity component. -/
theorem CocharFactorsThrough.identityComponent {J : Ideal A} [J.IsHopfIdeal k]
    {c : Cocharacter k (Spec[k] A)} (hc : CocharFactorsThrough J c) :
    CocharFactorsThrough
      ((ClosedSubgroupScheme.ofHopfIdeal k A J).identityComponentIdeal k A) c := by
  let I := RingHom.ker (cocharBialgHom c).toAlgHom.toRingHom
  have hp : I.IsPrime := RingHom.ker_isPrime _
  have : IsDomain (A ⧸ I) := (Ideal.Quotient.isDomain_iff_prime I).mpr hp
  have hle : J ≤ I := by
    intro a ha
    change (cocharBialgHom c).toAlgHom a = 0
    rw [cocharBialgHom_toAlgHom]
    exact hc a ha
  intro a ha
  have he : (cocharBialgHom c).toAlgHom a = 0 :=
    ClosedSubgroupScheme.identityComponentIdeal_le_of_domain _ I
      ((ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff I J).mpr hle) ha
  rwa [cocharBialgHom_toAlgHom] at he

end AlgebraicGeometry.GroupScheme
