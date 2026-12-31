import AlgGroups.Structure.Lie.PositiveWeightSteps
import ReductiveReps.Lie.PositiveRootAction

/-! # Reaching a lift of a cocharacter differential

For a cocharacter d in the same torus as c, assume every root of
positive c-weight has nonzero pairing with d in k. The contracting
group of c then reaches every lift of the differential of d modulo
the strictly positive weights.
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

theorem root_step {α : CharLattice k T} (hα : α ∈ Φ) (h : 0 < y α) (t : k)
    (i : ℤ) (ht : t ≠ 0 → i ≤ y α) :
    Step c D i (rootPt T hr hT hα t)
      (if i = y α then (t * -(z α : k)) • rootDer T hr hT hα else 0) := by
  refine ⟨(killsIdeal_unipotent_iff k _).mp (fun a ha =>
    killsIdeal_rootPt T hr hT hα t a
      (dynamicUnipotentIdeal_le_rootSubgroupIdeal T hr hT hα c hc h ha)),?_⟩
  intro j hj
  rw [Ad_rootPt_cocharDer T hr hT d hd hα y h,map_smul,
    pdWeightProj_of_mem_dynWeightSpace (mem_dynWeightSpace_of_mem_pdWeightSpace T hT.isTorus c hc
      (rootDer_mem_pdWeightSpace T hr hT hα))]
  by_cases h0 : t = 0
  · simp [h0]
  have := ht h0
  split_ifs <;> first | rfl | omega | rw [smul_zero]

variable (hunit : ∀ α ∈ rootSet T hT.isTorus, 0 < cocharLatticeOf T c hc α → (cocharLatticeOf T d hd α : k) ≠ 0)

include hr hunit in
private theorem root_correction {α : CharLattice k T} (E : L)
    (hE : E ∈ pdWeightSpace T hT.isTorus α) (i : ℤ) (hi : 0 < i) :
    ∃ u, Step c D i u (pdWeightProj c i E) := by
  rw [pdWeightProj_of_mem_dynWeightSpace
    (mem_dynWeightSpace_of_mem_pdWeightSpace T hT.isTorus c hc hE)]
  by_cases he : i = y α
  · rw [ite_eq_left he]
    by_cases h0 : E = 0
    · rw [h0]; exact ⟨_,step_one _ _ _⟩
    have hp : 0 < y α := he ▸ hi
    have ha : α ∈ Φ := ⟨fun h => by rw [h,map_zero] at hp; exact lt_irrefl _ hp,
      fun h => h0 (by rwa [h,Submodule.mem_bot] at hE)⟩
    rw [pdWeightSpace_eq_span_rootDer T hr hT ha,Submodule.mem_span_singleton] at hE
    obtain ⟨x,rfl⟩ := hE
    have h := root_step T hr hT c d hc hd ha hp (x / -(z α : k)) i (fun _ => he.le)
    rw [ite_eq_left he,div_mul_cancel₀ _ (neg_ne_zero.mpr (hunit α ha hp))] at h
    exact ⟨_,h⟩
  rw [ite_eq_right he]
  exact ⟨_,step_one _ _ _⟩

include hr hunit in
theorem positive_orbit (E : L) (hE : ∀ i ≤ 0, pdWeightProj c i E = 0) :
    ∃ u ∈ uniSubgroup k k c, Ad u D = D + E := by
  classical
  apply exists_conj _ hE
  intro i hi F hF
  obtain ⟨S,hS⟩ := exists_finset_torusWeightProj_eq_zero T hT.isTorus
  have h (s : Finset (CharLattice k T)) :
      ∃ v, Step c D i v (∑ α ∈ s, pdWeightProj c i (torusWeightProj T hT.isTorus α F)) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact ⟨_,step_one _ _ _⟩
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      obtain ⟨v,hv⟩ := ih
      obtain ⟨u,hu⟩ := root_correction T hr hT c d hc hd hunit _
        (torusWeightProj_mem_pdWeightSpace T hT.isTorus a F) i hi
      exact ⟨_,hu.mul hv⟩
  have h' := h S
  rw [← map_sum,torusWeightProj_sum T hT.isTorus hS,(mem_dynWeightSpace_iff _ _ _).mp hF] at h'
  exact h'

end AlgebraicGeometry.GroupScheme.LieCorrection
