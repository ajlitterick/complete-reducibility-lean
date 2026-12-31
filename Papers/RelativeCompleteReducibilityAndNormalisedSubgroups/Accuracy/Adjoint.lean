import AlgGroups.Structure.Subgroups.IntegralComponent
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.BlockHeight
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.BlockLie
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Applications.Reductivity

/-! # Accuracy check for the forward implication printed in Theorem 4.3(2) -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy

open ThreeBlocks
variable {k : Type u} [Field k] [IsAlgClosed k]
local notation "n" => Fin 6
local notation "A" => GLHopf k n
local notation "c" => «GL».cocharOfWeights k block
local notation "K" => dynamicLeviIdeal k A c
local notation "N" => normaliserPoints k K

local notation "e" => Spec.mapMulEquiv (R := k) (S := A) (T := k)
local notation "Kₛ" => ClosedSubgroupScheme.ofHopfIdeal k A K
local notation "X" => ClosedSubgroupScheme.pointsSubgroup
  (ClosedSubgroupScheme.identityComponent k A Kₛ) (baseSpec k)
local notation "Rₙ" => vanishingIdeal k A N
local notation "H" => ClosedSubgroupScheme.pointsSubgroup
  (ClosedSubgroupScheme.ofHopfIdeal k A Rₙ) (baseSpec k)
local notation "Hₚ" => Subgroup.comap (MulEquiv.toMonoidHom e) H

variable (k) in
/-- Characteristic three, G = GL₆, K = GL₂³ and H the whole normaliser.
The maximum root pairing in K° is two, so the strict bound holds.
Relative complete reducibility holds but Lie K fails to be semisimple. -/
theorem theorem_4_3_2_counterexample [CharP k 3] :
    let _ := isDomain_dynamicLevi c
    IsReductive k (Spec[k] A) ∧ IsDomain (A ⧸ K) ∧ IsReductive k (Spec[k] (A ⧸ K)) ∧
    StrictBound (reductive (k := k)) ∧ H = normalizer X ∧
    IsRelativelyGCompletelyReducible k A Kₛ H ∧ ¬ IsSemisimpleAd K Hₚ := by
  have := isDomain_dynamicLevi c
  have hk : (ClosedSubgroupScheme.pointsSubgroup Kₛ (baseSpec k)).comap
      (MulEquiv.toMonoidHom e) = killSubgroup (k := k) K := by
    ext x
    exact (mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal K x).trans (mem_killSubgroup_iff K x).symm
  have hc : Hₚ = N := by
    refine Eq.trans ?_ (reduced_normaliser K).2
    ext x
    exact (mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal Rₙ x).trans
      (mem_killSubgroup_iff Rₙ x).symm
  have hn : H = normalizer X := by
    apply Subgroup.comap_injective (f := (e).toMonoidHom) (e).surjective
    rw [hc,identityComponent_eq_of_domain,comap_normalizer_eq_of_surjective _ (e).surjective,
      hk,normaliser_points_eq]
  refine ⟨glHopf_isReductive k 6,inferInstance,reductive,strict_bound,hn,?_,?_⟩
  · rw [hn]
    exact (corollary_4_1 (glHopf_isReductive k 6) K reductive).1
  · rw [hc]
    exact nonsplit

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy
