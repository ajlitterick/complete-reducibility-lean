import CompleteReducibility.NormaliserInterval
import CompleteReducibility.Semisimplicity.CharacteristicZero
import CompleteReducibility.Semisimplicity.Disconnected
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Normaliser.Main

/-! # The quotient action in Theorem 4.3(1)

The action of the normaliser quotient in GLR §4.1.
-/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u v
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups
variable {k A B : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "inc" I:max => kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I)
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "ev" D:max => Spec.mapMulEquiv (R := k) (S := D) (T := k)
variable (hG : IsReductive k (Spec[k] A)) (K : Ideal A) [K.IsHopfIdeal k]
  (hK : IsReductive k (Spec[k] (A ⧸ K)))
local notation "Kₛ" => ClosedSubgroupScheme.ofHopfIdeal k A K
local notation "I₀" => Ideal.comap (Ideal.Quotient.mk K) (identityComponentIdeal k (A ⧸ K))
local notation "Rₙ" => vanishingIdeal k A (normaliserPoints k I₀)
local notation "Npts" => WithConv ((A ⧸ Rₙ) →ₐ[k] k)
local notation "Cₙ" => Subgroup.comap (inc Rₙ) (centraliserPoints k I₀)
local notation "Rel" H:max => IsRelativelyGCompletelyReducible k A Kₛ
  (Subgroup.map (MulEquiv.toMonoidHom (ev A)) (Subgroup.map (inc Rₙ) H))
include hG hK
variable {W : Type v} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
local notation "ss" ρ:max π:max H:max => Representation.IsSemisimpleRepresentation
  (Representation.restrict ρ (Subgroup.map (pull π) H))
local notation "I" => identityComponentIdeal k B

/-- GLR Theorem 4.3(1), both directions in characteristic zero. -/
theorem theorem_4_3_1_char_zero [CharZero k] [_root_.IsReduced B]
    (π : B →ₐc[k] (A ⧸ Rₙ)) (hs : Function.Surjective (pull π)) (hk : (pull π).ker = Cₙ)
    (ρ : Representation k (Pt B) W) (hρ : IsRational ρ)
    (H : Subgroup Npts) (hH : IsZariskiClosedPoints H) :
    (Rel H → ss ρ π H) ∧
    (IsTorusIdeal k B (closureIdentityIdeal ρ.ker) → ss ρ π H → Rel H) := by
  obtain ⟨hr,ht⟩ := comparison_points hG K hK π hs hk
  rw [ht H]
  exact serre_semisimplicity_zero hr ρ hρ _ (hH.map_morphism π)

set_option maxHeartbeats 600000 in
/-- Theorem 4.3(1) in positive characteristic, with the necessary
component qualification. Only the reverse direction uses the exceptional
cases of the rank bound, on the simple factors of (N/C)°.  -/
theorem theorem_4_3_1 (p : ℕ) [Fact p.Prime] [CharP k p] [_root_.IsReduced B]
    (π : B →ₐc[k] (A ⧸ Rₙ)) (hs : Function.Surjective (pull π)) (hk : (pull π).ker = Cₙ)
    (T : Ideal (B ⧸ I)) [T.IsHopfIdeal k] [IsDomain ((B ⧸ I) ⧸ T)]
    (hT : IsMaxTorusIdeal k (B ⧸ I) T)
    (b : (reductiveRootDatum T
      (isReductive_quotient_identityComponentIdeal (comparison_points hG K hK π hs hk).1) hT).Base)
    (ρ : Representation k (Pt B) W) (hρ : IsRational ρ)
    (hb : BelowSerreBound T
      (isReductive_quotient_identityComponentIdeal (comparison_points hG K hK π hs hk).1)
      hT b (ρ.comp (inc I)) p)
    (H : Subgroup Npts)
    (hi : ¬ p ∣ (V I).relIndex (H.map (pull π))) :
    (Rel H → ss ρ π H) ∧
    (ExceptionalRankBound T
      (isReductive_quotient_identityComponentIdeal (comparison_points hG K hK π hs hk).1) hT b p →
      IsTorusIdeal k B (closureIdentityIdeal ρ.ker) → ss ρ π H → Rel H) := by
  obtain ⟨hr,ht⟩ := comparison_points hG K hK π hs hk
  rw [ht H]
  exact serre_semisimplicity_of_component p hr T hT b ρ hρ hb _ hi

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
