import CompleteReducibility.SerreRankBound.Classical.Main

/-! # Reduction of the rank criterion to the exceptional simple factors

Application of Serre's rank criterion factor by factor.
-/
open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme
variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A]

/-- The part of Serre's rank bound needed on non-classical factors.
Only factors whose rank is below the characteristic can contribute. -/
def ExceptionalRankBound (T : Ideal A) [T.IsHopfIdeal k] [IsDomain (A ⧸ T)]
    (hr : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A T)
    (b : (reductiveRootDatum T hr hT).Base) (p : ℕ) : Prop :=
  ∀ C, ¬ (simpleFactorType T hr hT b C).IsClassical →
    (simpleFactorType T hr hT b C).rank < p →
    ReductiveSubgroupsGCR k (A ⧸ simpleFactorIdeal T hr hT C)

variable {T : Ideal A} [T.IsHopfIdeal k] [IsDomain (A ⧸ T)]
    {hr : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A T}
    {b : (reductiveRootDatum T hr hT).Base} {p : ℕ}

/-- In classical type there is no extra condition. -/
theorem ExceptionalRankBound.of_classical
    (hc : ∀ C, (simpleFactorType T hr hT b C).IsClassical) :
    ExceptionalRankBound T hr hT b p :=
  fun C he => False.elim (he (hc C))

/-- Serre 4.4 for connected reductive subgroups, using the classical
rank bound and reducing the remaining cases to the individual factors. -/
theorem ReductiveSubgroupsGCR.of_rank [Fact p.Prime] [CharP k p]
    (hp : ∀ C, (simpleFactorType T hr hT b C).rank < p)
    (hex : ExceptionalRankBound T hr hT b p) : ReductiveSubgroupsGCR k A := by
  refine .of_simpleFactors T hr hT fun C => ?_
  by_cases hc : (simpleFactorType T hr hT b C).IsClassical
  · obtain ⟨_,U,_,_,_,hss,hcan,hty⟩ := exists_isSemisimpleGroup_simpleFactor T hr hT b C
    exact SerreRankBound.reductiveSubgroupsGCR_of_isClassical p hss hty hcan hc (hp C)
  · exact hex C hc (hp C)

end AlgebraicGeometry.GroupScheme
