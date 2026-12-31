import AlgGroups.Structure.Lie.Separability.CharacteristicZero
import AlgGroups.Structure.Lie.Separability.FactorReduction
import CompleteReducibility.Separability.SimpleFactors

/-! # Bate–Martin–Röhrle–Tange, Theorem 1.2

This is the absolute connected result cited in the proof of Journal
Theorem 5.4. The characteristic-zero case uses the direct argument
with convolution powers. -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
theorem separable_charZero [CharZero k] (H : Subgroup (WithConv (A →ₐ[k] k))) :
    IsSeparablePts H := by
  have : (⊥ : Ideal A).IsHopfIdeal k := by
    convert isHopfIdeal_ker_bialgHom (BialgHom.id k A); ext x; simp
  exact (isSeparableFor_bot_iff H).mp (isSeparableFor_of_charZero ⊥ H)

/-- Every subgroup of a connected reductive group is separable in
very good characteristic. -/
theorem separable_veryGood [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
    (hvg : IsVeryGoodCharGroup I hred hT (ringChar k))
    (H : Subgroup (WithConv (A →ₐ[k] k))) : IsSeparablePts H := by
  rcases CharP.char_is_prime_or_zero k (ringChar k) with hpr | h0
  · have : Fact (ringChar k).Prime := ⟨hpr⟩
    exact separable_of_factors I hred hT (separable_factor _ hvg) H
  · have : CharP k 0 := ringChar.eq_iff.mp h0
    have : CharZero k := CharP.charP_to_charZero k
    exact separable_charZero H

end AlgebraicGeometry.GroupScheme
