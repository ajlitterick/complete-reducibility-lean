import CompleteReducibility.SerreRankBound.FactorCriterion
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Applications.RadicalCriterion

/-! # Theorem 4.2(2) under Serre’s rank bound in positive characteristic

GLR Theorem 4.2(2) in positive characteristic.
-/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups
variable {k A B : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)
local notation:max "ev" D:max => Spec.mapMulEquiv (R := k) (S := D) (T := k)
variable (hG : IsReductive k (Spec[k] A)) (K : Ideal A) [K.IsHopfIdeal k]
  (hK : IsReductive k (Spec[k] (A ⧸ K)))
local notation "Kₛ" => ClosedSubgroupScheme.ofHopfIdeal k A K
local notation "X" => ClosedSubgroupScheme.pointsSubgroup
  (ClosedSubgroupScheme.identityComponent k A Kₛ) (baseSpec k)
local notation "I₀" => Ideal.comap (Ideal.Quotient.mk K) (identityComponentIdeal k (A ⧸ K))
local notation "Rₙ" => vanishingIdeal k A (normaliserPoints k I₀)
local notation "ιN" => affinePoints (k := k) (A := A) (D := A ⧸ Rₙ) (mkH Rₙ)
include hG hK

variable (H : ClosedSubgroupScheme (Spec[k] A))
local notation "Hₛ" => ClosedSubgroupScheme.pointsSubgroup H (baseSpec k)
local notation "πₛ" π:max => affinePoints (k := k) (A := B) (D := A ⧸ Rₙ) π
local notation "img" π:max => Subgroup.comap (MulEquiv.toMonoidHom (ev B))
  (Subgroup.map (πₛ π) (Subgroup.comap ιN Hₛ))

variable (p : ℕ) [Fact p.Prime] [CharP k p] [_root_.IsReduced B]
  [_root_.IsReduced (A ⧸ K)]
local notation "D" => ((A ⧸ K) ⧸ identityComponentIdeal k (A ⧸ K))
local notation "red" => isReductive_quotient_identityComponentIdeal hK

include p

set_option maxHeartbeats 600000 in
/-- Journal Theorem 4.2(2), positive characteristic. For each exceptional
simple factor of K° the connected case of Serre 4.4 is an explicit input.
The rank inequality is p ≥ 1 + rank for every simple factor. -/
theorem theorem_4_2_2_of_exceptional
    (hn : Hₛ ≤ normalizer X) (π : B →ₐc[k] (A ⧸ Rₙ)) (hs : Function.Surjective (pull π))
    (hk : (pull π).ker = (centraliserPoints k I₀).comap (inc Rₙ))
    (T : Ideal D) [T.IsHopfIdeal k] [IsDomain (D ⧸ T)] (hT : IsMaxTorusIdeal k D T)
    (b : (reductiveRootDatum T red hT).Base)
    (hp : ∀ C, (simpleFactorType T red hT b C).rank < p)
    (hi : ¬ p ∣ componentOrder (img π))
    (hex : ExceptionalRankBound T red hT b p) :
    IsRelativelyGCompletelyReducible k A Kₛ Hₛ ↔ unipotentRadicalOfPoints Hₛ ≤ centralizer X := by
  exact radical_test_of_reductive_subgroups hG K hK H hn π hs hk
    (.of_rank hp hex) (mt (CharP.cast_eq_zero_iff k p _).mp hi)

/-- Journal Theorem 4.2(2), all classical simple factors, including the
vacuous rank bound for a torus. -/
theorem theorem_4_2_2_classical
    (hn : Hₛ ≤ normalizer X) (π : B →ₐc[k] (A ⧸ Rₙ)) (hs : Function.Surjective (pull π))
    (hk : (pull π).ker = (centraliserPoints k I₀).comap (inc Rₙ))
    (T : Ideal D) [T.IsHopfIdeal k] [IsDomain (D ⧸ T)] (hT : IsMaxTorusIdeal k D T)
    (b : (reductiveRootDatum T red hT).Base)
    (hp : ∀ C, (simpleFactorType T red hT b C).rank < p)
    (hi : ¬ p ∣ componentOrder (img π))
    (hc : ∀ C, (simpleFactorType T red hT b C).IsClassical) :
    IsRelativelyGCompletelyReducible k A Kₛ Hₛ ↔ unipotentRadicalOfPoints Hₛ ≤ centralizer X :=
  theorem_4_2_2_of_exceptional hG K hK H p hn π hs hk T hT b hp hi
    (.of_classical hc)

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
