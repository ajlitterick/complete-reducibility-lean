import ReductiveReps.LowHeight.OperatorHeight
import ReductiveReps.LowHeight.Semisimplicity
import CompleteReducibility.Semisimplicity.ComponentCriterion
import CompleteReducibility.Semisimplicity.OperatorClosure

/-! # Serre's semisimplicity theorem, forward implication

The action of a completely reducible subgroup is semisimple in low
height. Enlarge the group to the subgroup acting through its operator
algebra, use the low-height theorem on the connected component and
average over its component group.
-/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u v
namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k]
  [IsDomain (A ⧸ I)] {hr : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {b : (reductiveRootDatum I hr hT).Base}
  {W : Type v} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  {ρ : Representation k (WithConv (A →ₐ[k] k)) W} {p : ℕ} [Fact p.Prime] [CharP k p]

theorem IsRational.semisimple_restrict_of_belowSerreBound
    (hρ : IsRational ρ) (hb : BelowSerreBound I hr hT b ρ p)
    {Y : Subgroup (WithConv (A →ₐ[k] k))}
    (hc : IsGCompletelyReducible k A
      (Y.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) :
    (ρ.restrict Y).IsSemisimpleRepresentation := by
  let J := closureIdentityIdeal (ρ.operatorSubgroup Y)
  apply Representation.semisimple_operatorSubgroup_iff.mp
  have hcl := IsRational.operatorSubgroup_closed hρ Y
  have hi := LowHeight.operator_index hρ hb Y
  apply semisimple_of_component (ρ := ρ) (Y := ρ.operatorSubgroup Y) hcl hi
  have hZ : IsReductive k (Spec[k] (A ⧸ J)) :=
    isReductive_closureIdentity_of_isGCompletelyReducible hr (hρ.cr_operatorSubgroup hr hc)
  obtain ⟨T,h⟩ := exists_isMaxTorusIdeal (k := k) (A ⧸ J)
  have := h.isHopfIdeal
  have := h.isDomain
  have := finite_rootSet_subtype T h
  have := moduleFinite_charLattice T h.isTorus
  have := isReduced_reductiveRootDatum T hZ h
  obtain ⟨d,_⟩ := (reductiveRootDatum T hZ h).exists_base_dominant 0
  exact (hρ.comp_pull (Bialgebra.Quotient.mkBialgHom (R := k) J)).semisimple_of_belowSerreBound
    (LowHeight.operator_height hρ hb Y hZ T h d)

end AlgebraicGeometry.GroupScheme
