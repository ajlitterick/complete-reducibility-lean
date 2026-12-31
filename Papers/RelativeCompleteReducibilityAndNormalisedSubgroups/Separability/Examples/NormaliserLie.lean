import AlgGroups.Structure.Tori.NormaliserComponent
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Separability.Examples.InversionCentraliser

/-! # Lie algebra of the reduced normaliser -/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.PGLTwo

variable {k B : Type u} [Field k] [IsAlgClosed k] [CommRing B] [HopfAlgebra k B]
  [Algebra.FiniteType k B] [IsDomain B]
variable (hred : IsReductive k (Spec[k] B))
  (I : Ideal B) [I.IsHopfIdeal k] [IsDomain (B ⧸ I)] (hT : IsMaxTorusIdeal k B I)

local notation "N" => normaliserPoints k I
local notation "J" => vanishingIdeal k B N
local notation "E" => closureIdentityIdeal N
local notation "T" => killSubgroup (k := k) I

open MaxTorusNormaliser
include hred hT

theorem lie_normaliser_eq_torus :
    pointDerivationKill (k := k) J = pointDerivationKill (k := k) I := by
  have h : pointDerivationKill (k := k) E = pointDerivationKill (k := k) J := lie_component J
  rw [component_eq_torus hred I hT] at h
  exact h.symm

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.PGLTwo
