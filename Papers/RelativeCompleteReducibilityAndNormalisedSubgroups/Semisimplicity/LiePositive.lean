import ReductiveReps.LowHeight.AdjointWeights
import CompleteReducibility.Semisimplicity.SerreForward
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Semisimplicity.LieComparison
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Semisimplicity.LieConverse

/-! # Theorem 4.3 (2) in positive characteristic -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups

variable {k A B : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)
local notation:max "ev" D:max => Spec.mapMulEquiv (R := k) (S := D) (T := k)

variable (hG : IsReductive k (Spec[k] A)) (K : Ideal A) [K.IsHopfIdeal k]
  (hK : IsReductive k (Spec[k] (A ⧸ K))) (H : ClosedSubgroupScheme (Spec[k] A))
  (p : ℕ) [Fact p.Prime] [CharP k p] [_root_.IsReduced B] [_root_.IsReduced (A ⧸ K)]
local notation "Kₛ" => ClosedSubgroupScheme.ofHopfIdeal k A K
local notation "X" => ClosedSubgroupScheme.pointsSubgroup
  (ClosedSubgroupScheme.identityComponent k A Kₛ) (baseSpec k)
local notation "D₀" => identityComponentIdeal k (A ⧸ K)
local notation "U" => ((A ⧸ K) ⧸ D₀)
local notation "red" => isReductive_quotient_identityComponentIdeal hK
local notation "I₀" => Ideal.comap (Ideal.Quotient.mk K) D₀
local notation "Rₙ" => vanishingIdeal k A (normaliserPoints k I₀)
local notation "ιN" => affinePoints (k := k) (A := A) (D := A ⧸ Rₙ) (mkH Rₙ)
local notation "Hₛ" => ClosedSubgroupScheme.pointsSubgroup H (baseSpec k)
local notation "Hₚ" => Subgroup.comap (MulEquiv.toMonoidHom (ev A)) Hₛ
local notation "πₛ" π:max => affinePoints (k := k) (A := B) (D := A ⧸ Rₙ) π
local notation "img" π:max => Subgroup.comap (MulEquiv.toMonoidHom (ev B))
  (Subgroup.map (πₛ π) (Subgroup.comap ιN Hₛ))

include hG hK

set_option maxHeartbeats 600000 in
/-- Theorem 4.3 (2) with the component hypothesis required for disconnected
groups in the forward direction. The converse holds unconditionally under the height bound. -/
theorem theorem_4_3_2 (hn : Hₛ ≤ normalizer X)
    (π : B →ₐc[k] (A ⧸ Rₙ)) (hs : Function.Surjective (pull π))
    (hk : (pull π).ker = (centraliserPoints k I₀).comap (inc Rₙ))
    (T : Ideal U) [T.IsHopfIdeal k] [IsDomain (U ⧸ T)] (hT : IsMaxTorusIdeal k U T)
    (b : (reductiveRootDatum T red hT).Base) (hp : AboveTwiceCoxeter T red hT b p)
    (hi : ¬ p ∣ (killSubgroup (k := k) (identityComponentIdeal k B)).relIndex (img π)) :
    IsRelativelyGCompletelyReducible k A Kₛ Hₛ ↔ IsSemisimpleAd K Hₚ := by
  refine ⟨?_,theorem_4_3_2_reverse K hG hK H p hn T hT b hp⟩
  obtain ⟨σ,hσ,_,he,Y,_,hcr,hss⟩ :=
    lie_actor_comparison hG K hK H hn π hs hk (fun _ => mt (CharP.cast_eq_zero_iff k p _).mp hi)
  rw [hcr,hss]
  have hb := lie_below_serre_bound K hK σ he T hT b (Fact.out : Nat.Prime p).pos hp
  exact fun hc => hσ.semisimple_restrict_of_belowSerreBound hb hc

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
