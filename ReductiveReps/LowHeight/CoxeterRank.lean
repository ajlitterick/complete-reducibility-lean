import AlgGroups.RootData.PositiveCorootHeight
import AlgGroups.Structure.SimpleFactors.Classification
import ReductiveReps.LowHeight.Definition

/-! # The Coxeter bound and the rank of simple factors -/

open CategoryTheory AlgebraicGeometry
universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] [IsDomain A] (T : Ideal A) [T.IsHopfIdeal k]
    [IsDomain (A ⧸ T)] (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A T)
    (b : (reductiveRootDatum T hred hT).Base)

theorem serreHeight_root (i : rootSet T hT.isTorus) :
    serreHeight T hred hT b i.val = 2 * b.height i := by
  have := finite_rootSet_subtype T hT
  let := Fintype.ofFinite (rootSet T hT.isTorus)
  have := isReduced_reductiveRootDatum T hred hT
  exact sum_positive_pairing b i

theorem rank_bound_of_aboveTwiceCoxeter {p : ℕ} (hp : AboveTwiceCoxeter T hred hT b p)
    (C : GroupRootComponent T hred hT) :
    (simpleFactorType T hred hT b C).rank < p := by
  have := finite_rootSet_subtype T hT
  have := isReduced_reductiveRootDatum T hred hT
  obtain ⟨α,hα,rfl⟩ := rootCompOf_surjective C
  let D := compOfRoot b ⟨α,hα⟩
  have h := hp (highestRootOfComp b D)
  rw [serreHeight_root] at h
  rw [simpleFactorType_rootCompOf T hred hT b hα]
  change (compDynkinType b D).rank < p
  have hr := rank_le_highest_height b D
  omega

end AlgebraicGeometry.GroupScheme
