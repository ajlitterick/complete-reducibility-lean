import ReductiveReps.Lie.PositiveOrbit

/-! # A trivial stabiliser in the contracting subgroup

If a nontrivial product of positive root elements fixed the differential,
a nonzero coordinate of least degree would give a nonzero component of
the change in that grade.
-/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.LieCorrection

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] [IsDomain A] (T : Ideal A) [T.IsHopfIdeal k]
    [IsDomain (A ⧸ T)] (hr : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A T)
    (c d : Cocharacter k (Spec[k] A)) (hc : CocharFactorsThrough T c) (hd : CocharFactorsThrough T d)
local notation "L" => PointDerivation k A
local notation "Φ" => rootSet T hT.isTorus
local notation "D" => cocharDer k d
local notation "y" => cocharLatticeOf T c hc
local notation "z" => cocharLatticeOf T d hd

include hr in
theorem positive_stabiliser (hunit : ∀ α ∈ Φ, 0 < y α → (z α : k) ≠ 0)
    {u : WithConv (A →ₐ[k] k)} (hu : u ∈ uniSubgroup k k c) (he : Ad u D = D) :
    u = 1 := by
  classical
  obtain ⟨m,r,h,hinj,hall⟩ := exists_posRootFamily T hT c hc
  obtain ⟨a,ha⟩ := (existsUnique_prodPt_eq T hr hT c hc r h hinj hall _
    ((killsIdeal_unipotent_iff k _).mpr hu)).exists
  have hzero : ∀ i, a i = 0 := by
    by_contra! hex
    let S := Finset.univ.filter fun i => a i ≠ 0
    obtain ⟨j,hj,hmin⟩ := S.exists_min_image (fun i => y (r i))
      (by obtain ⟨i,hi⟩ := hex; exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩)
    let n := y (r j)
    let x : Fin m → L := fun i =>
      if n = y (r i) then (a i * -(z (r i) : k)) • rootDer T hr hT (h i).1 else 0
    have hw (i : Fin m) : x i ∈ pdWeightSpace T hT.isTorus (r i) := by
      dsimp only [x]
      split
      · exact Submodule.smul_mem _ _ (rootDer_mem_pdWeightSpace T hr hT (h i).1)
      exact zero_mem _
    have hx := step_prod (fun i => rootPt T hr hT (h i).1 (a i)) x
      (fun i => root_step T hr hT c d hc hd (h i).1 (h i).2 (a i) n
        (fun hi => hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)))
    have hsum := hx.2 n le_rfl
    rw [ha,he,sub_self,map_zero,ite_eq_left rfl] at hsum
    have hp := congrArg (torusWeightProj T hT.isTorus (r j)) hsum
    rw [map_zero,map_sum,Finset.sum_eq_single j] at hp
    · rw [(mem_pdWeightSpace_iff _ _ _ _).mp (hw j)] at hp
      dsimp only [x,n] at hp
      rw [ite_eq_left rfl] at hp
      exact smul_ne_zero (mul_ne_zero (Finset.mem_filter.mp hj).2
        (neg_ne_zero.mpr (hunit _ (h j).1 (h j).2))) (rootDer_ne_zero T hr hT (h j).1) hp.symm
    · intro i _ hij
      obtain ⟨v,hv⟩ := hw i
      rw [← hv,torusWeightProj_comp,ite_eq_right (fun h' => hij (hinj h'.symm))]
    · exact fun h' => False.elim (h' (Finset.mem_univ _))
  rw [← ha]
  simp [hzero,rootPt_zero]

end AlgebraicGeometry.GroupScheme.LieCorrection
