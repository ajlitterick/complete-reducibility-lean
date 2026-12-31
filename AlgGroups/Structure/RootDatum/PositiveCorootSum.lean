import AlgGroups.Structure.RootDatum.RootDatumBridge

/-! # The sum of the coroots with strictly positive pairing

The associated cocharacter is used to test the Lie algebra in
the reverse implication of Theorem 4.3(2).
-/

open CategoryTheory AlgebraicGeometry
universe u
namespace AlgebraicGeometry.GroupScheme
variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] [IsDomain A] (T : Ideal A) [T.IsHopfIdeal k]
    [IsDomain (A ⧸ T)] (hr : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A T)

open Classical in
noncomputable def positiveCorootSum (y : CocharLattice k T) : CocharLattice k T :=
  haveI := finite_rootSet_subtype T hT
  letI := Fintype.ofFinite (rootSet T hT.isTorus)
  ∑ i : rootSet T hT.isTorus with 0 < y i.1, (weylRootDatum T hr hT).coroot i.1

/-- Pair terms related by the reflection in i. If i has positive degree
the unpaired summands are positive and include the diagonal term. -/
private theorem positive_sum_sign {ι X Y : Type*} [Fintype ι] [AddCommGroup X] [AddCommGroup Y]
    (D : RootDatum ι X Y) (y : X →+ ℤ) (i : ι) :
    let a := ∑ j : ι with 0 < y (D.root j), D.pairing i j
    (y (D.root i) = 0 → a = 0) ∧ (0 < y (D.root i) → 0 < a) := by
  classical
  let f := fun j => if 0 < y (D.root j) then D.pairing i j else 0
  let s := D.reflectionPerm i
  intro a
  have he : ∑ j, (f j + f (s j)) = a + a := by
    rw [Finset.sum_add_distrib,Equiv.sum_comp]
    simp only [a,Finset.sum_filter,f]
  have hv (j : ι) : y (D.root (s j)) = y (D.root j) - D.pairing j i * y (D.root i) := by
    rw [RootPairing.root_reflectionPerm,RootPairing.reflection_apply_root,map_sub,map_zsmul,
      smul_eq_mul]
  have hr (j : ι) : D.pairing i (s j) = -D.pairing i j := by
    rw [RootPairing.pairing_reflectionPerm,RootPairing.pairing_reflectionPerm_self_left]
  constructor
  · intro h
    have hz : ∑ j, (f j + f (s j)) = 0 := Finset.sum_eq_zero fun j _ => by
      simp only [f,hv,hr,h,mul_zero,sub_zero]
      split <;> simp
    omega
  · intro h
    have hn (j : ι) (hj : 0 < y (D.root j)) (hj' : ¬ 0 < y (D.root (s j))) :
        0 < f j + f (s j) := by
      simp only [f,ite_eq_left hj,ite_eq_right hj',add_zero]
      have hp : 0 < D.pairing j i := by
        by_contra! h₁
        have := mul_nonpos_of_nonpos_of_nonneg h₁ h.le
        rw [hv] at hj'
        omega
      have hs := D.zero_lt_pairingIn_iff' ℤ (i := j) (j := i)
      have e (a b : ι) : D.pairingIn ℤ a b = D.pairing a b := D.algebraMap_pairingIn ℤ a b
      rw [e,e] at hs
      exact hs.mp hp
    have hp : 0 < ∑ j, (f j + f (s j)) := by
      refine Finset.sum_pos' ?_ ⟨i,Finset.mem_univ _,hn i h ?_⟩
      · intro j _
        by_cases hj : 0 < y (D.root j) <;> by_cases hj' : 0 < y (D.root (s j))
        · simp only [f,ite_eq_left hj,ite_eq_left hj',hr,add_neg_cancel,le_refl]
        · exact (hn j hj hj').le
        · rw [add_comm]
          simpa only [s,RootPairing.reflectionPerm_self] using
            (hn (s j) hj' (by rwa [show s (s j) = j from D.reflectionPerm_self _ _])).le
        · simp [f,hj,hj']
      · rw [hv,D.pairing_same]
        omega
    omega

theorem positiveCorootSum_zero (y : CocharLattice k T)
    {α : CharLattice k T} (hα : α ∈ rootSet T hT.isTorus) (h : y α = 0) :
    positiveCorootSum T hr hT y α = 0 := by
  have := finite_rootSet_subtype T hT
  let := Fintype.ofFinite (rootSet T hT.isTorus)
  unfold positiveCorootSum
  rw [AddMonoidHom.finsetSum_apply]
  exact (positive_sum_sign (reductiveRootDatum T hr hT) y ⟨α,hα⟩).1 h

theorem positiveCorootSum_pos (y : CocharLattice k T)
    {α : CharLattice k T} (hα : α ∈ rootSet T hT.isTorus) (h : 0 < y α) :
    0 < positiveCorootSum T hr hT y α := by
  have := finite_rootSet_subtype T hT
  let := Fintype.ofFinite (rootSet T hT.isTorus)
  unfold positiveCorootSum
  rw [AddMonoidHom.finsetSum_apply]
  exact (positive_sum_sign (reductiveRootDatum T hr hT) y ⟨α,hα⟩).2 h

end AlgebraicGeometry.GroupScheme
