import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.AdjointExample.ActorNormaliser

/-! # Journal Remark 4.9, via BMRT Example 5.7 -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix TensorProduct
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.AdjointExample

open AlgebraicGeometry.GroupScheme.MatrixGroups

open «GL»

variable (k : Type u) [Field k] [IsAlgClosed k] [CharP k 2]
local notation "A₆" => GLHopf k IX
local notation:max "sub" F:max => ClosedSubgroupScheme.ofHopfIdeal k A₆
  (matrixGroupIdeal k IX (F k))
local notation "K" => sub actor
local notation "H" => ClosedSubgroupScheme.pointsSubgroup (sub both) (baseSpec k)
local notation "D" => ClosedSubgroupScheme.pointsSubgroup (sub first) (baseSpec k)
local notation "X" => ClosedSubgroupScheme.pointsSubgroup
  (ClosedSubgroupScheme.identityComponent k A₆ K) (baseSpec k)

/-- The product of two adjoint copies is connected reductive and
relatively completely reducible. Its connected reductive normal subgroup
given by the first copy is not relatively completely reducible.
This is Theorem 4.8(i) with its normalisation hypothesis removed. -/
theorem remark_4_9 :
    IsReductive k (Spec[k] A₆) ∧
    ConnectedReductive (actor k) ∧
    ConnectedReductive (both k) ∧
    ConnectedReductive (first k) ∧
    D ≤ H ∧ H ≤ normalizer D ∧
    (¬ H ≤ normalizer X) ∧
    IsRelativelyGCompletelyReducible k A₆ K H ∧
    ¬ IsRelativelyGCompletelyReducible k A₆ K D := by
  rw [← geom_eq both_reductive,← geom_eq first_reductive]
  exact ⟨isReductive_GLScheme k IX,actor_reductive,both_reductive,first_reductive,
    geom_first_normal.1,geom_first_normal.2,both_not_normalising,
    both_irreducible.isRelativelyGCompletelyReducible,first_not_cr⟩

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.AdjointExample
