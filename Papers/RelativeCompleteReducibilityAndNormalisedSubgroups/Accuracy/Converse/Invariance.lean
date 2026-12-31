import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Converse.Commuting

/-! # Invariance under the normaliser -/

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

omit [IsAlgClosed k] in
private theorem product_conjugate (x : 𝔤) (z a : Pt) :
    E (Ad z x) * m a = m z * (E x * m (z⁻¹ * a * z)) * m (z⁻¹) := by
  rw [matrix_ad,mul_assoc,← Units.val_mul,← map_mul,mul_assoc (m z) (E x * _),
    mul_assoc (E x),← Units.val_mul,← map_mul,mul_inv_cancel_right,mul_assoc]

theorem plane_stable {x : 𝔤} (hx : x ∈ plane) {z : Pt} (hz : z ∈ N) :
    Ad z x ∈ plane := by
  have := isDomain_dynamicLevi c
  have hn (a : Pt) (ha : a ∈ V K) : z⁻¹ * a * z ∈ V K := by
    rw [normaliser_points_eq,mem_normalizer_iff] at hz
    exact (hz _).mpr (by simpa only [mul_inv_cancel_left, mul_inv_cancel_right,
      ← mul_assoc,mul_inv_cancel,one_mul])
  apply plane_of_comm
  · intro a ha
    rw [product_conjugate,plane_comm hx (hn a ha),← mul_assoc,← Units.val_mul,← map_mul,
      ← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,map_mul,Units.val_mul,
      mul_assoc,mul_assoc,matrix_ad,mul_assoc]
  · intro a ha b hb
    have h := plane_symm hx (hn a ha) (hn b hb)
    simp only [mul_assoc,mul_inv_cancel_left] at h
    rw [product_conjugate,product_conjugate]
    simp only [mul_assoc,h]
  · rw [matrix_ad,Matrix.trace_mul_cycle,← Units.val_mul,← map_mul,inv_mul_cancel,
      map_one,Units.val_one,one_mul]
    exact hx.2.2.2

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.ReverseExample
