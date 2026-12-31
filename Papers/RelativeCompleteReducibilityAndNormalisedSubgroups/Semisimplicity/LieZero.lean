import AlgGroups.Structure.Morphisms.ComponentOrderImage
import CompleteReducibility.Semisimplicity.CharacteristicZero
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Applications.Reductivity
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Semisimplicity.LieComparison

/-! # Theorem 4.3 (2) and Corollary 4.4 in characteristic zero -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [CharZero k]
local notation:max "ev" D:max => Spec.mapMulEquiv (R := k) (S := D) (T := k)
variable (hG : IsReductive k (Spec[k] A)) (K : Ideal A) [K.IsHopfIdeal k]
  (hK : IsReductive k (Spec[k] (A ⧸ K))) (H : ClosedSubgroupScheme (Spec[k] A))

local notation "Kₛ" => ClosedSubgroupScheme.ofHopfIdeal k A K
local notation "X" => ClosedSubgroupScheme.pointsSubgroup
  (ClosedSubgroupScheme.identityComponent k A Kₛ) (baseSpec k)
local notation "D₀" => identityComponentIdeal k (A ⧸ K)
local notation "U" => ((A ⧸ K) ⧸ D₀)
local notation "I₀" => Ideal.comap (Ideal.Quotient.mk K) D₀
local notation "Hₛ" => ClosedSubgroupScheme.pointsSubgroup H (baseSpec k)
local notation "Hₚ" => Subgroup.comap (MulEquiv.toMonoidHom (ev A)) Hₛ
include hG hK

set_option maxHeartbeats 600000 in
/-- The characteristic-zero equivalence of Theorem 4.3 (2). -/
theorem theorem_4_3_2_char_zero (hn : Hₛ ≤ normalizer X) :
    IsRelativelyGCompletelyReducible k A Kₛ Hₛ ↔ IsSemisimpleAd K Hₚ := by
  have := isReduced_of_isReductive hK
  obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) K D₀
  have : IsDomain (A ⧸ I₀) := isDomain_of_bialgEquiv e
  obtain ⟨B,_,_,_,_,π,hs,hk⟩ := normaliser_quotient (k := k) I₀
  obtain ⟨σ,hσ,hnd,_,Y,hY,hcr,hss⟩ :=
    lie_actor_comparison hG K hK H hn π hs hk (fun h => by
      simpa only [inf_relIndex_right] using image_index_ne_zero (componentOrder_charZero h))
  rw [hcr,hss]
  have hr : IsReductive k (Spec[k] U) := isReductive_quotient_identityComponentIdeal hK
  have h := serre_semisimplicity_zero hr σ hσ Y hY
  exact ⟨h.1,h.2 hnd⟩

/-- Corollary 4.4 in characteristic zero, as the equivalences (1) ↔ (2)
and (1) ↔ (3). -/
theorem corollary_4_4_char_zero (hn : Hₛ ≤ normalizer X) :
    (IsRelativelyGCompletelyReducible k A Kₛ Hₛ ↔ IsSemisimpleAd K Hₚ) ∧
    (IsRelativelyGCompletelyReducible k A Kₛ Hₛ ↔
      unipotentRadicalOfPoints Hₛ ≤ centralizer X) :=
  ⟨theorem_4_3_2_char_zero hG K hK H hn,theorem_4_2_2_char_zero hG K hK H hn⟩

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
