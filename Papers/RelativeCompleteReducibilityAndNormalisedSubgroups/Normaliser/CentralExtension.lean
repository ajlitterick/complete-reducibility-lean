import AlgGroups.Structure.Subgroups.NormaliserComponent
import CompleteReducibility.Relative.Actors

/-! # Reduction to subgroups containing the centraliser

This is the reduction in Remark 3.3. It uses only the ambient
unipotent conjugacy criterion, independently of Theorem 1.
-/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups
variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation "ev" => Spec.mapMulEquiv (R := k) (S := A) (T := k)

/-- Remark 3.3. Adjoining C = C_G(K°) to H leaves the relative test
unchanged. -/
theorem remark_3_3 (hG : IsReductive k (Spec[k] A))
    (K : Ideal A) [K.IsHopfIdeal k] (hK : IsReductive k (Spec[k] (A ⧸ K)))
    (H : Subgroup (Pt A)) :
    let K' := ClosedSubgroupScheme.ofHopfIdeal k A K
    let C := centraliserPoints k ((identityComponentIdeal k (A ⧸ K)).comap (Ideal.Quotient.mk K))
    IsRelativelyGCompletelyReducible k A K' (H.map (ev).toMonoidHom) ↔
    IsRelativelyGCompletelyReducible k A K' ((H ⊔ C).map (ev).toMonoidHom) := by
  intro K' C
  have := isReduced_of_isReductive hK
  let I := (identityComponentIdeal k (A ⧸ K)).comap (Ideal.Quotient.mk K)
  obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) K (identityComponentIdeal k (A ⧸ K))
  have : IsDomain (A ⧸ I) := isDomain_of_bialgEquiv e
  unfold K'
  refine (component_actor K _).trans (Iff.trans ?_ (component_actor K _).symm)
  rw [actor_test hG,actor_test hG]
  exact conjugacyTest_iff_sup_of_commute (V I) H C fun x hx => (central_iff I x).mp hx

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
