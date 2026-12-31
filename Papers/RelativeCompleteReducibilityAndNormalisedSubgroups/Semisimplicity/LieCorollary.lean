import AlgGroups.Structure.Morphisms.ComponentOrderImage
import ReductiveReps.LowHeight.CoxeterRank
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Applications.RankBound
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Semisimplicity.LiePositive

/-! # Corollary 4.4 in positive characteristic -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]
local notation:max "ev" D:max => Spec.mapMulEquiv (R := k) (S := D) (T := k)
variable (hG : IsReductive k (Spec[k] A)) (K : Ideal A) [K.IsHopfIdeal k]
  (hK : IsReductive k (Spec[k] (A ⧸ K))) (H : ClosedSubgroupScheme (Spec[k] A))
  (p : ℕ) [Fact p.Prime] [CharP k p] [_root_.IsReduced (A ⧸ K)]

local notation "Kₛ" => ClosedSubgroupScheme.ofHopfIdeal k A K
local notation "X" => ClosedSubgroupScheme.pointsSubgroup
  (ClosedSubgroupScheme.identityComponent k A Kₛ) (baseSpec k)
local notation "D₀" => identityComponentIdeal k (A ⧸ K)
local notation "U" => ((A ⧸ K) ⧸ D₀)
local notation "red" => isReductive_quotient_identityComponentIdeal hK
local notation "I₀" => Ideal.comap (Ideal.Quotient.mk K) D₀
local notation "Rₙ" => vanishingIdeal k A (normaliserPoints k I₀)
local notation "Hₛ" => ClosedSubgroupScheme.pointsSubgroup H (baseSpec k)
local notation "Hₚ" => Subgroup.comap (MulEquiv.toMonoidHom (ev A)) Hₛ

include hG hK

set_option maxHeartbeats 800000 in
/-- Corollary 4.4 with the strict bound p > 2h_K − 2 from Theorem 4.3 (2).
The remaining input is the rank criterion on exceptional simple factors. -/
theorem corollary_4_4_of_exceptional (hn : Hₛ ≤ normalizer X)
    (T : Ideal U) [T.IsHopfIdeal k] [IsDomain (U ⧸ T)] (hT : IsMaxTorusIdeal k U T)
    (b : (reductiveRootDatum T red hT).Base) (hp : AboveTwiceCoxeter T red hT b p)
    (hi : ¬ p ∣ componentOrder Hₚ)
    (hex : ExceptionalRankBound T red hT b p) :
    (IsRelativelyGCompletelyReducible k A Kₛ Hₛ ↔ IsSemisimpleAd K Hₚ) ∧
    (IsRelativelyGCompletelyReducible k A Kₛ Hₛ ↔
      unipotentRadicalOfPoints Hₛ ≤ centralizer X) := by
  obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) K D₀
  have : IsDomain (A ⧸ I₀) := isDomain_of_bialgEquiv e
  obtain ⟨B,_,_,_,_,π,hs,hk⟩ := normaliser_quotient (k := k) I₀
  have hd := image_componentOrder_dvd Rₙ π Hₛ (normaliser_embedding K hK H hn)
  have hi' := mt (dvd_trans (a := p) · hd) hi
  have hq := image_index_ne_zero (mt (CharP.cast_eq_zero_iff k p _).mp hi')
  rw [inf_relIndex_right, Ne, CharP.cast_eq_zero_iff k p] at hq
  have h := theorem_4_3_2 hG K hK H p hn π hs hk T hT b hp hq
  exact ⟨h,
    theorem_4_2_2_of_exceptional hG K hK H p hn π hs hk T hT b
      (rank_bound_of_aboveTwiceCoxeter T red hT b hp) hi' hex⟩

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
