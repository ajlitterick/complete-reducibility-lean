import ReductiveReps.LowHeight.NondegenerateRank
import CompleteReducibility.Semisimplicity.CharacteristicZero
import CompleteReducibility.Semisimplicity.OperatorParabolic
import CompleteReducibility.Semisimplicity.SerreForward
import CompleteReducibility.SerreRankBound.FactorCriterion

/-! # Serre's semisimplicity theorem, reverse implication

For a non-degenerate action the operator subgroup has reductive identity
component. Its component index is prime to the characteristic. The height
bound implies the rank criterion on each simple factor of the ambient group.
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

/-- Serre 5.4(ii). The only external cases of Serre 4.4 are those for
exceptional factors, with their rank bound. -/
theorem IsRational.cr_of_semisimple_restrict_of_belowSerreBound
    (hρ : IsRational ρ) (hb : BelowSerreBound I hr hT b ρ p)
    (hk : IsTorusIdeal k A (closureIdentityIdeal ρ.ker))
    (hex : ExceptionalRankBound I hr hT b p)
    {Y : Subgroup (WithConv (A →ₐ[k] k))}
    (hs : (ρ.restrict Y).IsSemisimpleRepresentation) :
    IsGCompletelyReducible k A
      (Y.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
  let J := closureIdentityIdeal (ρ.operatorSubgroup Y)
  have hz := hρ.operatorSubgroup_closed Y
  have hred := hρ.reductive_of_semisimple hz hk
    (Representation.semisimple_operatorSubgroup_iff.mpr hs)
  have hrank : ReductiveSubgroupsGCR k A :=
    .of_rank (LowHeight.rank_bound_of_belowSerreBound hρ hk hb) hex
  have : J.IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp
    (isDomain_closureIdentityIdeal (ρ.operatorSubgroup Y))
  apply hρ.cr_of_operatorSubgroup hr hk
  exact isGCompletelyReducible_of_relIndex_ne_zero hr
    (fun _ hx => mem_of_mem_killSubgroup_closureIdentityIdeal hz hx)
    (fun _ hx _ hn => conj_mem_killSubgroup_closureIdentityIdeal
      (fun _ h => mul_mem (mul_mem hx h) (inv_mem hx)) hn)
    (LowHeight.operator_index hρ hb Y) (hrank J hred)

end AlgebraicGeometry.GroupScheme
