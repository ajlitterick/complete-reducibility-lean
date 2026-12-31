import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Converse.Adjoint
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Converse.Klein
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Converse.Twist

/-! # The restricted tensor representation is semisimple -/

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

local notation "𝔤" => PointDerivation k A
local notation "E" => PointDerivation.glToMatrix
local notation:max "m" x:max => Units.val (mat x)
variable {B : Type u} [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
  [_root_.IsReduced B]
local notation "Q" => WithConv (B →ₐ[k] k)
local notation "J" => identityComponentIdeal k B
local notation "D" => plane (k := k)
local notation "Π" => Representation k Q D

theorem restricted [CharP k 3] (π : B →ₐc[k] (A ⧸ Rₙ))
    (hs : Function.Surjective (pull π))
    (hk : (pull π).ker = Subgroup.comap (inc Rₙ) C)
    (hr : kerIdeal π = vanishingIdeal k (A ⧸ Rₙ) (pull π).ker)
    (σ : Π) (he : ∀ z (x : D), (σ (pull π z) x).val = Ad (inc Rₙ z) x.val) :
    ((σ.linHom (AdRep k B)).restrict (Subgroup.map (pull π) subgroup)).IsSemisimpleRepresentation := by
  have ht : (t : Npts)^3 = 1 := by
    apply kPointsPullHom_mk_injective Rₙ
    rw [map_pow,inc_t,map_one,turn_cube]
  have ha : (v : Npts)^2 = 1 := by
    apply kPointsPullHom_mk_injective Rₙ
    rw [map_pow,inc_v,map_one,klein_square]
  have h : (v : Npts) * (t * v * (t : Npts)⁻¹) = (t : Npts)⁻¹ * v * t := by
    apply kPointsPullHom_mk_injective Rₙ
    simp only [map_mul,map_inv,inc_t,inc_v,turn_klein,inv_turn_klein,klein_product]
  rw [subgroup,MonoidHom.map_closure,Set.image_insert_eq,Set.image_singleton]
  apply twist_semisimple σ _ _ _ (augmentation_average π σ he) (AdRep k B)
  · exact LinearMap.ext (klein_ad π hs hk hr)
  · rw [← map_pow,ht,map_one]
  · rw [← map_pow,ha,map_one]
  · simpa only [map_mul,map_inv] using congrArg (pull π) h

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.ReverseExample
