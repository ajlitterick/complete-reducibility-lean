import AlgGroups.Structure.Subgroups.IntegralComponent
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.AdjointExample.First

/-! # The normaliser hypothesis fails in the adjoint example -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix TensorProduct
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.AdjointExample

open «GL»

variable {k : Type u} [Field k] [IsAlgClosed k] [CharP k 2]
local notation "A₆" => GLHopf k IX
local notation "I" => matrixGroupIdeal k IX (actor k)
local notation "K" => ClosedSubgroupScheme.ofHopfIdeal k A₆ I

omit [IsAlgClosed k] in
private theorem upper_inv : (upper k)⁻¹ = upper k := by
  apply Subtype.ext
  apply Units.ext
  change Matrix.transvection (0 : Fin 2) 1 (-(1 : k)) = Matrix.transvection 0 1 1
  rw [CharTwo.neg_eq]

omit [IsAlgClosed k] in
private theorem conjugate_entry (t : kˣ) :
    (firstRep k (upper k) * actorRep k (t,1,1) * (firstRep k (upper k))⁻¹).val
        (.inl 0) (.inl 2) = (t : k) + 1 := by
  rw [← map_inv,upper_inv,firstRep_val,actorRep_val,← map_mul,← map_mul]
  change ((adjoint k (upper k) * singleBlock k (t,1) * adjoint k (upper k)).val 0 2) = _
  rw [Units.val_mul,Units.val_mul,adjoint_val,adj_upper,singleBlock_val]
  simp [scalarBlock,Matrix.mul_apply,Fin.sum_univ_three]

theorem both_not_normalising : ¬ geom (both k) ≤ normalizer
    (((K).identityComponent k A₆).pointsSubgroup (baseSpec k)) := by
  have : IsDomain (A₆ ⧸ I) := actor_reductive.domain
  rw [identityComponent_eq_of_domain I,← geom_eq actor_reductive]
  intro hn
  classical
  obtain ⟨s,hs⟩ := Infinite.exists_notMem_finset ({0,1} : Finset k)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hs
  let t := Units.mk0 s hs.1
  let g := firstRep k (upper k)
  have hg : ofMatrix k g ∈ geom (both k) :=
    geom_first_normal.1 ⟨_,⟨upper k,rfl⟩,rfl⟩
  have hd : ofMatrix k (actorRep k (t,1,1)) ∈ geom (actor k) :=
    ⟨_,⟨(t,1,1),rfl⟩,rfl⟩
  have he := actor_le_levi ((mem_normalizer_iff.mp (hn hg) _).mp hd)
  rw [← map_inv,← map_mul,← map_mul,mem_dynamicLevi_cocharOfWeights_iff] at he
  have hz := he (.inl 0) (.inl 2) (by decide)
  rw [show g = firstRep k (upper k) from rfl,conjugate_entry] at hz
  exact hs.2 ((eq_neg_of_add_eq_zero_left hz).trans (CharTwo.neg_eq _))

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.AdjointExample
