import AlgGroups.RootData.DominantBase
import AlgGroups.Structure.RootDatum.PositiveCorootSum
import ReductiveReps.HighestWeight.AdjointRep
import ReductiveReps.LowHeight.TangentWeight

/-! # The adjoint action on the differential of the positive coroot sum

The coefficients on the positive root spaces are invertible under the
strict Coxeter bound. Only the linear term can occur, since no higher
multiple of a root is a root.
-/

open CategoryTheory AlgebraicGeometry WithConv ReflectionParabolic
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme
variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] [IsDomain A] (T : Ideal A) [T.IsHopfIdeal k]
    [IsDomain (A ⧸ T)] (hr : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A T)
local notation "Φ" => rootSet T hT.isTorus
local notation "L" => PointDerivation k A

theorem positiveCorootSum_unit (b : (reductiveRootDatum T hr hT).Base)
    (p : ℕ) [CharP k p] (hp : AboveTwiceCoxeter T hr hT b p)
    (y : CocharLattice k T) {α : CharLattice k T} (hα : α ∈ Φ) (h : 0 < y α) :
    (positiveCorootSum T hr hT y α : k) ≠ 0 := by
  have hl : positiveCorootSum T hr hT y α ≤ LowHeight.maxHeight T hr hT α := by
    unfold positiveCorootSum LowHeight.maxHeight
    rw [AddMonoidHom.finsetSum_apply,Finset.sum_filter]
    exact Finset.sum_le_sum fun _ _ => by split <;> simp
  obtain ⟨w,hw⟩ := exists_dominant_smul b α
  rw [← LowHeight.maxHeight_smul w α,← LowHeight.height_eq hw] at hl
  have ht := hl.trans_lt (hp ⟨_,(weylRootDatum T hr hT).smul_mem w hα⟩)
  have hz := positiveCorootSum_pos T hr hT y hα h
  let n := (positiveCorootSum T hr hT y α).toNat
  have he : positiveCorootSum T hr hT y α = (n : ℤ) := by dsimp [n]; omega
  rw [he,Int.cast_natCast,Ne,CharP.cast_eq_zero_iff k p]
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

theorem Ad_rootPt_cocharDer (d : Cocharacter k (Spec[k] A)) (hd : CocharFactorsThrough T d)
    {α : CharLattice k T} (hα : α ∈ Φ) (y : CocharLattice k T) (h : 0 < y α) (t : k) :
    Ad (rootPt T hr hT hα t) (cocharDer k d) - cocharDer k d =
      (t * -(cocharLatticeOf T d hd α : k)) • rootDer T hr hT hα := by
  have := finite_rootSet_subtype T hT
  have := isReduced_reductiveRootDatum T hr hT
  have := moduleFinite_charLattice T hT.isTorus
  obtain ⟨b,hb⟩ := (reductiveRootDatum T hr hT).exists_base_dominant y
  have hi : b.IsPos ⟨α,hα⟩ := isPos_of_cochar_pos (b := b) hb h
  let D := cocharDer k d
  have hρ := isRational_AdRep (k := k) (A := A)
  obtain ⟨N,X,hX⟩ := exists_rootOps hr hT hρ hα
  have hD : D ∈ wt T (AdRep k A) 0 := by
    rw [mem_wt_AdRep_iff hT,pdWeightSpace_zero_of_isReductive T hr hT]
    exact cocharDer_mem_pointDerivationKill T hd
  have hz (n : ℕ) (hn : 2 ≤ n) : X n D = 0 := by
    have hx := hX.mem_wt hD n
    rw [zero_add,mem_wt_AdRep_iff hT] at hx
    obtain ⟨hnz,hnr⟩ := LowHeight.no_multiple b hi hn
    by_contra hne
    exact hnr ⟨hnz,fun e => hne (by rwa [e,Submodule.mem_bot] at hx)⟩
  have he : Ad (rootPt T hr hT hα t) D = D + t • X 1 D := by
    change (AdRep k A) _ _ = _
    rw [(hX.mono (Nat.le_add_right N 2)).rep_apply]
    rw [← Finset.sum_subset (Finset.range_mono (show 2 ≤ N + 2 by omega))
      (fun n _ hn => by rw [hz n (by rw [Finset.mem_range] at hn; omega),smul_zero]),Finset.sum_range_succ,
      Finset.sum_range_one,hX.zero,pow_zero,pow_one,one_smul,one_apply_eq_self]
  rw [he,add_sub_cancel_left,hX.one_eq_lie hρ,lie_AdRep,← lie_skew,
    lie_eq_dchar_smul hT.isTorus (cocharDer_mem_pointDerivationKill T hd)
      (rootDer_mem_pdWeightSpace T hr hT hα),dchar_cocharDer hd,
    ← neg_smul,smul_smul]

end AlgebraicGeometry.GroupScheme
