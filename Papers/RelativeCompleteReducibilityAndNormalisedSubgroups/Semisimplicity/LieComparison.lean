import AlgGroups.Structure.Morphisms.SubgroupTransport
import AlgGroups.Structure.Subgroups.ClosedImages
import CompleteReducibility.ComponentAction
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Applications.ActorMap
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Normaliser.Main
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Semisimplicity.LieActionQuotient

/-! # The reduction in Theorem 4.3 (2) to the connected actor K° -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups

variable {k A B : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
  [_root_.IsReduced B]

local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)
local notation:max "ev" D:max => Spec.mapMulEquiv (R := k) (S := D) (T := k)
local notation:max "L" I:max => pointDerivationKill (k := k) I

variable (hG : IsReductive k (Spec[k] A)) (K : Ideal A) [K.IsHopfIdeal k]
  (hK : IsReductive k (Spec[k] (A ⧸ K)))
local notation "Kₛ" => ClosedSubgroupScheme.ofHopfIdeal k A K
local notation "X" => ClosedSubgroupScheme.pointsSubgroup
  (ClosedSubgroupScheme.identityComponent k A Kₛ) (baseSpec k)
local notation "D₀" => identityComponentIdeal k (A ⧸ K)
local notation "U" => ((A ⧸ K) ⧸ D₀)
local notation "I₀" => Ideal.comap (Ideal.Quotient.mk K) D₀
local notation "Rₙ" => vanishingIdeal k A (normaliserPoints k I₀)
local notation "Nₐ" => A ⧸ Rₙ
local notation "ιN" => affinePoints (k := k) (A := A) (D := A ⧸ Rₙ) (mkH Rₙ)
variable (H : ClosedSubgroupScheme (Spec[k] A))
local notation "Hₛ" => ClosedSubgroupScheme.pointsSubgroup H (baseSpec k)
local notation "Hₚ" => Subgroup.comap (MulEquiv.toMonoidHom (ev A)) Hₛ
local notation "πₛ" π:max => affinePoints (k := k) (A := B) (D := A ⧸ Rₙ) π
local notation "img" π:max => Subgroup.comap (MulEquiv.toMonoidHom (ev B))
  (Subgroup.map (πₛ π) (Subgroup.comap ιN Hₛ))

include hG hK

set_option maxHeartbeats 800000 in
/-- Reduce the semisimplicity and complete reducibility assertions on the canonical cover
K° → Q°. Clifford theory and averaging compare the two restrictions.
The matrix coefficients of the action on K° come directly from N. -/
theorem lie_actor_comparison (hn : Hₛ ≤ normalizer X)
    (π : B →ₐc[k] Nₐ) (hs : Function.Surjective (pull π))
    (hk : (pull π).ker = (centraliserPoints k I₀).comap (inc Rₙ))
    (hi : IsZariskiClosedPoints (img π) →
      (Subgroup.relIndex (V (identityComponentIdeal k B)) (img π) : k) ≠ 0) :
    ∃ σ : Representation k (Pt U) (L K), IsRational σ ∧
      IsTorusIdeal k U (closureIdentityIdeal σ.ker) ∧
      (∀ g (x : L K), (σ g x).val = Ad (inc K (inc D₀ g)) x.val) ∧
      ∃ Y : Subgroup (Pt U), IsZariskiClosedPoints Y ∧
        (IsRelativelyGCompletelyReducible k A Kₛ Hₛ ↔
          IsGCompletelyReducible k U (Y.map (ev U).toMonoidHom)) ∧
        (IsSemisimpleAd K Hₚ ↔ (σ.restrict Y).IsSemisimpleRepresentation) := by
  have := isReduced_of_isReductive hK
  obtain ⟨S,hS,hY,hcl⟩ := lie_subgroup_transport H Rₙ (normaliser_embedding K hK H hn) π
  obtain ⟨ρ,hρ,hact⟩ := lie_point_quotient_action K π hs hk
  obtain ⟨i,he,hf,hker⟩ := actor_quotient_map hG K hK π hs hk
  obtain ⟨hσ,hnd,hact'⟩ := lie_actor_action hG K hK π i he ρ hρ hact
  let f := i.comp π
  let σ : Representation k (Pt U) (L K) := ρ.comp (pull f)
  obtain ⟨hQ,hcomp⟩ := comparison_points hG K hK π hs hk
  have hR : IsReductive k (Spec[k] U) := isReductive_quotient_identityComponentIdeal hK
  have hi' : (Subgroup.relIndex (V (identityComponentIdeal k B) ⊓ img π) (img π) : k) ≠ 0 := by
    rw [inf_relIndex_right]
    exact hi hcl
  have h₁ := hcomp S
  have h₂ := semisimpleAd_iff_image K (inc Rₙ) (pull π) S ρ hact
  rw [hY,hS,Subgroup.map_comap_eq_self_of_surjective
    (show Function.Surjective (ev A).toMonoidHom from Spec.mapMulEquiv.surjective)] at h₁
  rw [hY,hS] at h₂
  exact ⟨σ,hσ,hnd,hact',_,hcl.comap_morphism f,
    h₁.trans (cr_on_cover_iff f hf _ hR hQ hker.le hi').symm,
    h₂.trans (semisimple_on_cover_iff f hf _ ρ hi').symm⟩

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
