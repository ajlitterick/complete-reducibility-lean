import AlgGroups.Structure.RootDatum.DimRootBound
import ReductiveReps.LowHeight.CoxeterRank

/-! # The root heights for the quotient of dimension at most three -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.ReverseExample

variable {k B : Type u} [Field k] [IsAlgClosed k] [CommRing B] [HopfAlgebra k B]
    [Algebra.FiniteType k B] [IsDomain B] (T : Ideal B) [T.IsHopfIdeal k]
    [IsDomain (B ⧸ T)] (hred : IsReductive k (Spec[k] B)) (hT : IsMaxTorusIdeal k B T)
    (b : (reductiveRootDatum T hred hT).Base)
theorem height (hd : algDim B ≤ 3) : AboveTwiceCoxeter T hred hT b 3 := by
  intro j
  let f := serreHeight T hred hT b
  have hf (x : CharLattice k T) : f (-x) = - f x := by
    simp [f,serreHeight,Finset.sum_neg_distrib]
  have : Nonempty (rootSet T hT.isTorus) := ⟨j⟩
  obtain ⟨i,hi⟩ := b.support_nonempty
  have he : f i.val = 2 := by
    unfold f
    rw [serreHeight_root,b.height_one_of_mem_support hi,mul_one]
  change f j.val < (↑(3 : ℕ) : ℤ)
  by_contra hj
  have hn₁ := hf i.val
  have hn₂ := hf j.val
  have hnn : i.val ∉ ({-i.val,j.val,-j.val} : Set (CharLattice k T)) := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro (h|h|h) <;> have := congrArg f h <;> omega
  have hnm : -i.val ∉ ({j.val,-j.val} : Set (CharLattice k T)) := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro (h|h) <;> have := congrArg f h <;> omega
  have hm : j.val ∉ ({-j.val} : Set (CharLattice k T)) := by
    rw [Set.mem_singleton_iff]
    intro h
    have := congrArg f h
    omega
  have hsub : ({i.val,-i.val,j.val,-j.val} : Set (CharLattice k T)) ⊆
      rootSet T hT.isTorus := by
    simp only [Set.insert_subset_iff,Set.singleton_subset_iff,i.property,j.property,
      neg_mem_rootSet T hred hT i.property,neg_mem_rootSet T hred hT j.property,and_self]
  have hn := Set.ncard_le_ncard hsub (finite_rootSet T hT.isTorus)
  rw [Set.ncard_insert_of_notMem hnn,Set.ncard_insert_of_notMem hnm,
    Set.ncard_insert_of_notMem hm,Set.ncard_singleton] at hn
  have := algDim_add_ncard_rootSet_le T hred hT
  omega

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.ReverseExample
