import CompleteReducibility.SerreRankBound.FactorCriterion
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Converse.Weights

/-! # Witnesses for the Serre height bound with only classical factors -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.ReverseExample

variable {k B : Type u} [Field k] [IsAlgClosed k] [CommRing B] [HopfAlgebra k B]
    [Algebra.FiniteType k B] [_root_.IsReduced B] {U : Type u} [AddCommGroup U] [Module k U]
local notation "Q" => WithConv (B →ₐ[k] k)
local notation "J" => identityComponentIdeal k B
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "inc" I:max => kPointsPullHom (k := k)
    (Bialgebra.Quotient.mkBialgHom (R := k) I)

def MeetsBound (hB : IsReductive k (Spec[k] B)) (ρ : Representation k Q U) : Prop :=
  let hZ := isReductive_quotient_identityComponentIdeal hB
  ∃ (T : Ideal (B ⧸ J)) (_ : T.IsHopfIdeal k) (_ : IsDomain ((B ⧸ J) ⧸ T))
    (hT : IsMaxTorusIdeal k (B ⧸ J) T) (b : (reductiveRootDatum T hZ hT).Base),
    BelowSerreBound T hZ hT b (ρ.comp (inc J)) 3 ∧ ExceptionalRankBound T hZ hT b 3

theorem meets (σ : Representation k Q U) (hs : ∀ g ∈ V J, σ g = 1)
    (hB : IsReductive k (Spec[k] B)) (hd : algDim (B ⧸ J) ≤ 3) :
    MeetsBound hB (σ.linHom (AdRep k B)) := by
  obtain ⟨T,hT⟩ := exists_isMaxTorusIdeal (k := k) (B ⧸ J)
  have := hT.isHopfIdeal
  have := hT.isDomain
  have hZ := isReductive_quotient_identityComponentIdeal hB
  have := finite_rootSet_subtype T hT
  have := moduleFinite_charLattice T hT.isTorus
  have := isReduced_reductiveRootDatum T hZ hT
  obtain ⟨b,_⟩ := (reductiveRootDatum T hZ hT).exists_base_dominant 0
  refine ⟨T,inferInstance,inferInstance,hT,b,below σ hs hB hd T hT b,
    ExceptionalRankBound.of_classical fun F => ?_⟩
  have h : ¬ 2 ≤ (simpleFactorType T hZ hT b F).rank := by
    intro h
    have := eight_le_algDim_of_two_le_simpleFactorType_rank T hZ hT b F h
    omega
  generalize simpleFactorType T hZ hT b F = r at h ⊢
  cases r <;> simp [SimpleDynkinType.IsClassical,SimpleDynkinType.rank] at h ⊢

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.ReverseExample
