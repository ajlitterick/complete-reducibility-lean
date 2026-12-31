import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Converse.Descent

/-! # The Klein four average on the augmentation representation -/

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

omit [IsAlgClosed k] in
private theorem diagonal_sum (x : D) (i : n) :
    let d := Matrix.diag (E x.val)
    d i + d (klein⁻¹ i) + d (klein₁⁻¹ i) + d (klein₂⁻¹ i) = 0 := by
  intro d
  have h₀ : d 0 = 0 := x.prop.2.1
  have h₁ : d 1 = 0 := x.prop.2.2.1
  have ht : ∑ i, d i = 0 := x.prop.2.2.2
  have h : d 2 + d 3 + d 4 + d 5 = 0 := by
    simpa [Fin.sum_univ_succ,h₀,h₁,add_assoc] using ht
  have he₀ : ∀ i : n, klein⁻¹ i = (![0,1,3,2,5,4] : n → n) i := by decide
  have he₁ : ∀ i : n, klein₁⁻¹ i = (![0,1,5,4,3,2] : n → n) i := by decide
  have he₂ : ∀ i : n, klein₂⁻¹ i = (![0,1,4,5,2,3] : n → n) i := by decide
  rw [he₀,he₁,he₂]
  fin_cases i <;> simp [h₀,h₁] <;> rw [← h] <;> abel

omit [IsAlgClosed k] in
private theorem sum_ad (x : D) :
    x.val + Ad (perm klein) x.val + Ad (perm klein₁) x.val + Ad (perm klein₂) x.val = 0 := by
  apply PointDerivation.glToMatrix_injective
  ext i j
  simp only [map_add,map_zero,Matrix.add_apply,Matrix.zero_apply,matrix_ad,perm_conj]
  by_cases h : i = j
  · subst j
    exact diagonal_sum x i
  · have hd := x.prop.1
    rw [hd _ _ h,hd _ _ (klein⁻¹.injective.ne h),hd _ _ (klein₁⁻¹.injective.ne h),
      hd _ _ (klein₂⁻¹.injective.ne h),add_zero,add_zero,add_zero]

omit [Algebra.FiniteType k B] [_root_.IsReduced B] in
theorem augmentation_average (π : B →ₐc[k] (A ⧸ Rₙ)) (σ : Π)
    (he : ∀ z (x : D), (σ (pull π z) x).val = Ad (inc Rₙ z) x.val) :
    let s := pull π t
    let a := pull π v
    1 + σ a + σ (s * a * s⁻¹) + σ (s⁻¹ * a * s) = 0 := by
  intro s a
  unfold s a
  rw [← map_inv,← map_mul,← map_mul,← map_mul,← map_mul]
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change x.val + (σ (pull π v) x).val + (σ (pull π ((t : Npts) * v * (t : Npts)⁻¹)) x).val +
    (σ (pull π ((t : Npts)⁻¹ * v * t)) x).val = 0
  simp only [he,map_mul (inc Rₙ),map_inv (inc Rₙ),inc_t,inc_v,turn_klein,inv_turn_klein]
  exact sum_ad x

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.ReverseExample
