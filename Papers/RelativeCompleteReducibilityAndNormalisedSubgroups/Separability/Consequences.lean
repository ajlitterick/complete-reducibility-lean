import AlgGroups.Structure.Lie.Separability.AmbientComponents
import AlgGroups.Structure.Lie.Separability.ReductivePair
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Separability.Main
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Separability.RelativeCriterion

/-! # Gruchot–Litterick–Röhrle, Corollaries 5.5, 5.7, 5.8 and Theorems 4, 6 -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A]
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "E" H:max => V (closureIdentityIdeal H)
local notation:max "pts" => MulEquiv.toMonoidHom (Spec.mapMulEquiv (R := k) (S := A) (T := k))

variable (hG : IsReductive k (Spec[k] A)) (K : Ideal A) [K.IsHopfIdeal k]
  (hK : IsReductive k (Spec[k] (A ⧸ K))) (H : Subgroup (WithConv (A →ₐ[k] k)))
local notation:max "Kₛ" => ClosedSubgroupScheme.ofHopfIdeal k A K
local notation:max "K₀" => Ideal.comap (Ideal.Quotient.mk K) (identityComponentIdeal k (A ⧸ K))
local notation:max "N" => normaliserPoints k K₀
local notation:max "C" => centraliserPoints k K₀
local notation:max "G₀" => identityComponentIdeal k A

include hG hK

/-- **Journal Corollary 5.5**. -/
theorem corollary_5_5 (hn : H ≤ N)
    (hc : CharZero k ∨ VeryGoodCharacteristic k (A ⧸ K) ∧
      Nat.Coprime (ringChar k) (imageIndex H (E N) C))
    (hss : IsSemisimpleAd (k := k) K H) :
    IsRelativelyGCompletelyReducible k A Kₛ (H.map pts) :=
  theorem_5_1 hG K hK H hn (theorem_5_4 hG K hK H hn hc) hss

/-- **Journal Theorem 4**. -/
theorem theorem_4 (hn : H ≤ N)
    (hc : CharZero k ∨ VeryGoodCharacteristic k (A ⧸ K) ∧
      ¬ ringChar k ∣ imageIndex N (E N) C)
    (hss : IsSemisimpleAd (k := k) K H) :
    IsRelativelyGCompletelyReducible k A Kₛ (H.map pts) := by
  refine theorem_5_1 hG K hK H hn (theorem_5_4_normaliser hG K hK H hn ?_) hss
  rcases hc with h0 | ⟨hvg,hd⟩
  · exact .inl h0
  rcases CharP.char_is_prime_or_zero k (ringChar k) with hpr | h0
  · exact .inr ⟨hvg,hpr.coprime_iff_not_dvd.mpr hd⟩
  · have : CharP k 0 := ringChar.of_eq h0
    exact .inl (CharP.charP_to_charZero k)

/-- **Journal Corollary 5.7**. The group in the index is the image of
H acting by conjugation on G°. -/
theorem corollary_5_7 (hn : H ≤ N) (hp : IsReductivePairFor (k := k) K H)
    (hc : CharZero k ∨ VeryGoodCharacteristic k A ∧
      Nat.Coprime (ringChar k) (imageIndex H (V G₀) (centraliserPoints k G₀))) :
    IsSeparableFor (k := k) K H := by
  apply isSeparableFor_of_reductivePair K H hK hn hp
  rcases hc with h0 | ⟨⟨hr,I,_,_,hT,hvg⟩,hd⟩
  · exact separable_charZero H
  rcases CharP.char_is_prime_or_zero k (ringChar k) with hpr | h0
  · have := isReduced_of_isReductive hG
    exact separable_of_component (separable_veryGood hvg) H
      (fun he => (hpr.coprime_iff_not_dvd.mp hd) (ringChar.dvd he))
  · have : CharP k 0 := ringChar.of_eq h0
    have : CharZero k := CharP.charP_to_charZero k
    exact separable_charZero H

/-- **Journal Corollary 5.8**. -/
theorem corollary_5_8 (hn : H ≤ N) (hp : IsReductivePairFor (k := k) K H)
    (hc : CharZero k ∨ VeryGoodCharacteristic k A ∧
      Nat.Coprime (ringChar k) (imageIndex H (V G₀) (centraliserPoints k G₀)))
    (hss : IsSemisimpleAd (k := k) K H) :
    IsRelativelyGCompletelyReducible k A Kₛ (H.map pts) :=
  theorem_5_1 hG K hK H hn (corollary_5_7 hG K hK H hn hp hc) hss

/-- **Journal Theorem 6**. For connected G there is no component-index
condition. -/
theorem theorem_6 [IsDomain A] (hn : H ≤ N) (hp : IsReductivePairFor (k := k) K H)
    {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] {hT : IsMaxTorusIdeal k A I}
    (hvg : IsVeryGoodCharGroup I hG hT (ringChar k))
    (hss : IsSemisimpleAd (k := k) K H) :
    IsRelativelyGCompletelyReducible k A Kₛ (H.map pts) :=
  theorem_5_1 hG K hK H hn (isSeparableFor_of_reductivePair K H hK hn hp (separable_veryGood hvg H)) hss

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
