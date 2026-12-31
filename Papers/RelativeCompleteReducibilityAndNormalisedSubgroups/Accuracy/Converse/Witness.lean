import ReductiveReps.HighestWeight.Restricted
import CompleteReducibility.Semisimplicity.Disconnected
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Converse.Bound
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Converse.Failure
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Converse.Restricted

/-! # A nondegenerate rational module in the wild case -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.ReverseExample

variable {k : Type u} [Field k] [IsAlgClosed k]
local notation "n" => Fin 6
local notation "A" => GLHopf k n
local notation "Pt" => WithConv (A →ₐ[k] k)
local notation "M" => Matrix n n k
local notation "c" => «GL».cocharOfWeights k block
local notation "K" => dynamicLeviIdeal k A c
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)
local notation "N" => normaliserPoints k K
local notation "C" => centraliserPoints k K
local notation "Rₙ" => vanishingIdeal k A N
local notation "Npts" => WithConv ((A ⧸ Rₙ) →ₐ[k] k)
local notation "mat" => GLHopf.pointsEquiv k k n

local notation "D" => plane (k := k)
local notation:max "Q" B:max => WithConv (B →ₐ[k] k)
local notation:max "J" B:max => identityComponentIdeal k B
local notation:max "W" B:max => (↥D →ₗ[k] PointDerivation k B)
local notation:max "πH" f:max => Subgroup.map (pull f) subgroup

variable {B : Type u} [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
    [_root_.IsReduced B] [CharP k 3]

private theorem wild (π : B →ₐc[k] (A ⧸ Rₙ))
    (hs : Function.Surjective (pull π))
    (hk : (pull π).ker = Subgroup.comap (inc Rₙ) C)
    (hB : IsReductive k (Spec[k] B)) (ρ : Representation k (Q B) (W B))
    (hρ : IsRational ρ) (hb : MeetsBound hB ρ)
    (ht : IsTorusIdeal k B (closureIdentityIdeal ρ.ker))
    (hss : (ρ.restrict (πH π)).IsSemisimpleRepresentation) :
    3 ∣ Subgroup.relIndex (V (J B)) (πH π) := by
  by_contra hi
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨T,_,_,hT,b,hl,he⟩ := hb
  have h := comparison_points (B := B) (glHopf_isReductive k 6) K reductive
  rw [component_eq] at h
  apply failure (k := k)
  apply ((h π hs hk).2 subgroup).mpr
  exact (serre_semisimplicity_of_component 3 hB T hT b ρ hρ hl _ hi).2 he ht hss

theorem witness (π : B →ₐc[k] (A ⧸ Rₙ))
    (hs : Function.Surjective (pull π))
    (hk : (pull π).ker = Subgroup.comap (inc Rₙ) C)
    (hr : kerIdeal π = vanishingIdeal k (A ⧸ Rₙ) (pull π).ker) (hB : IsReductive k (Spec[k] B)) :
    ∃ ρ : Representation k (Q B) (W B), IsRational ρ ∧ MeetsBound hB ρ ∧
      IsTorusIdeal k B (closureIdentityIdeal ρ.ker) ∧
      (ρ.restrict (πH π)).IsSemisimpleRepresentation ∧
      3 ∣ Subgroup.relIndex (V (J B)) (πH π) := by
  have := plane_nontrivial (k := k)
  obtain ⟨σ,hσ,he,hfix⟩ := augmentation π hs hk hr
  let ρ := σ.linHom (AdRep k B)
  have hρ : IsRational ρ := hσ.linHom isRationalRep_Ad
  have hb := meets σ hfix hB (dimension π hs hk hr)
  have ht := linHom_adjoint_toral_kernel σ hB hρ hfix
  have hss := restricted π hs hk hr σ he
  exact ⟨ρ,hρ,hb,ht,hss,wild π hs hk hB ρ hρ hb ht hss⟩

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.ReverseExample
