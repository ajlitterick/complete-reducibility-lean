import AlgGroups.Structure.Lie.QuotientDifferential
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Converse.Central

/-! # Dimension of the normaliser quotient -/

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

noncomputable def entries : PointDerivation k (A ⧸ Rₙ) →ₗ[k] (Fin 3 → k) :=
  let X := PointDerivation.glToMatrix.comp (subgroupLieMap k Rₙ)
  let e (i j : n) := (Matrix.entryLinearMap k k i j).comp X
  LinearMap.pi ![e 0 0 - e 1 1, e 0 1, e 1 0]

variable {B : Type u} [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
  [_root_.IsReduced B]
local notation "Q" => WithConv (B →ₐ[k] k)
local notation "J" => identityComponentIdeal k B
omit [Algebra.FiniteType k B] [_root_.IsReduced B] in
theorem entries_kernel (π : B →ₐc[k] (A ⧸ Rₙ))
    (hk : (pull π).ker = Subgroup.comap (inc Rₙ) C)
    (hr : kerIdeal π = vanishingIdeal k (A ⧸ Rₙ) (pull π).ker) :
    LinearMap.ker (entries (k := k)) ≤ LinearMap.ker (PointDerivation.map π) := by
  rw [ker_differential,hr]
  intro x hx
  have h := LinearMap.mem_ker.mp hx
  have h₀ := central_lie x (sub_eq_zero.mp (congrFun h 0)) (congrFun h 1) (congrFun h 2)
  intro a ha
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
  refine h₀ a ((mem_vanishingIdeal_iff _ _ _ _).mpr ?_)
  intro g hg
  obtain ⟨y,rfl⟩ := normaliser_image.ge (levi_le (central_le hg))
  exact (mem_vanishingIdeal_iff _ _ _ _).mp ha y (by rw [hk]; exact hg)

theorem dimension (π : B →ₐc[k] (A ⧸ Rₙ))
    (hs : Function.Surjective (pull π))
    (hk : (pull π).ker = Subgroup.comap (inc Rₙ) C)
    (hr : kerIdeal π = vanishingIdeal k (A ⧸ Rₙ) (pull π).ker) : algDim (B ⧸ J) ≤ 3 := by
  let f := PointDerivation.map π
  have h₁ := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (differential_surjective π hs hr),finrank_top] at h₁
  have h₂ := (entries (k := k)).finrank_range_add_finrank_ker
  have h₃ := Submodule.finrank_mono (entries_kernel π hk hr)
  have h₄ := (LinearMap.range (entries (k := k))).finrank_le
  rw [Module.finrank_pi,Fintype.card_fin] at h₄
  rw [algDim_quotient_identityComponentIdeal,← algDim_eq_finrank_pointDerivation (k := k)]
  unfold f at h₁
  omega

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.ReverseExample
