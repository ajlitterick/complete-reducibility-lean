import CompleteReducibility.SerreRankBound.Transfer
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Applications.ComponentCover

/-! # Transfer of the rank criterion to the normaliser quotient

Transfer from K° to (N/C)° in GLR Theorem 4.2(2).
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

variable (hG : IsReductive k (Spec[k] A)) (K : Ideal A) [K.IsHopfIdeal k]
  (hK : IsReductive k (Spec[k] (A ⧸ K))) [_root_.IsReduced B]
local notation:max "idI" R:max => identityComponentIdeal k R
local notation "I₀" => Ideal.comap (Ideal.Quotient.mk K) (idI (A ⧸ K))
local notation "Rₙ" => vanishingIdeal k A (normaliserPoints k I₀)
include hG hK

/-- The simple-factor bound need only be proved on the original actor K°. -/
theorem quotient_reductive_subgroups
    (π : B →ₐc[k] (A ⧸ Rₙ)) (hs : Function.Surjective (pull π))
    (hk : (pull π).ker = (centraliserPoints k I₀).comap (inc Rₙ))
    (h : ReductiveSubgroupsGCR k ((A ⧸ K) ⧸ idI (A ⧸ K))) :
    ReductiveSubgroupsGCR k (B ⧸ idI B) := by
  have := isReduced_of_isReductive hK
  obtain ⟨q,hq,hfin⟩ := quotient_component_cover hG K hK π hs hk
  obtain ⟨_,_,_,_,_,_,_,_,⟨_,_,hres⟩,_⟩ := lemma_3_1 hG K hK
  have hU := isReductive_quotient_identityComponentIdeal hK
  have hB := (hres B π hs hk).1
  have : IsDomain (((A ⧸ K) ⧸ idI (A ⧸ K)) ⧸ derivedIdeal k ((A ⧸ K) ⧸ idI (A ⧸ K))) :=
    isDomain_quotient_derivedIdeal
  exact ReductiveSubgroupsGCR.of_isogeny' q hq hfin
    (isReductive_quotient_identityComponentIdeal hB) (isReductive_derivedSubgroup hU) (h.of_derived hU)

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
