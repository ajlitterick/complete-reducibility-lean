import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Converse.Augmentation
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Converse.Dimension

/-! # The transposition pair acts trivially on the Lie algebra of the quotient -/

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

private theorem entries_perm (z : Npts) (hz : inc Rₙ z = perm klein)
    (x : PointDerivation k (A ⧸ Rₙ)) : entries (Ad z x) = entries x := by
  let X := E (subgroupLieMap k Rₙ x)
  have he (i j : n) : E (subgroupLieMap k Rₙ (Ad z x)) i j =
      X (klein⁻¹ i) (klein⁻¹ j) := by
    rw [subgroupLieMap_Ad]
    change E (Ad (inc Rₙ z) (subgroupLieMap k Rₙ x)) i j = _
    rw [hz,matrix_ad,perm_conj]
  funext i
  fin_cases i
  · exact congrArg₂ (· - ·) (he 0 0) (he 1 1)
  · exact he 0 1
  · exact he 1 0

theorem klein_ad (π : B →ₐc[k] (A ⧸ Rₙ))
    (hs : Function.Surjective (pull π))
    (hk : (pull π).ker = Subgroup.comap (inc Rₙ) C)
    (hr : kerIdeal π = vanishingIdeal k (A ⧸ Rₙ) (pull π).ker) (x : PointDerivation k B) :
    Ad (pull π v) x = x := by
  obtain ⟨y,rfl⟩ := differential_surjective π hs hr x
  have hh : Ad v y - y ∈ LinearMap.ker (entries (k := k)) := by
    rw [LinearMap.mem_ker,map_sub,entries_perm v inc_v,sub_self]
  have h := LinearMap.mem_ker.mp (entries_kernel π hk hr hh)
  rw [map_sub,PointDerivation.map_Ad] at h
  exact sub_eq_zero.mp h

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.ReverseExample
