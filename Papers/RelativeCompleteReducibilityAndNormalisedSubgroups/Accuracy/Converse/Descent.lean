import AlgGroups.Structure.Disconnected.ComponentMaps
import AlgGroups.Structure.Kempf.KempfTheorem
import AlgGroups.Structure.Morphisms.QuotientRepresentation
import ReductiveReps.Weights.Rational
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Converse.Invariance
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Normaliser.Main

/-! # The rational augmentation representation of the quotient -/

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

theorem reductive_quotient (π : B →ₐc[k] (A ⧸ Rₙ))
    (hs : Function.Surjective (pull π))
    (hk : (pull π).ker = Subgroup.comap (inc Rₙ) C) :
    IsReductive k (Spec[k] B) := by
  have h := comparison_points (B := B) (glHopf_isReductive k 6) K reductive
  rw [component_eq] at h
  exact (h π hs hk).1

omit [_root_.IsReduced B] in
theorem lift_component (π : B →ₐc[k] (A ⧸ Rₙ)) (hs : Function.Surjective (pull π))
    {g : Q} (hg : g ∈ V J) : ∃ z : Npts, inc Rₙ z ∈ V K ∧ pull π z = g := by
  rw [component_image_eq π hs] at hg
  obtain ⟨z,hz,rfl⟩ := hg
  refine ⟨z,component_le ?_,rfl⟩
  exact (mem_killSubgroup_iff _ _).mpr ((killsIdeal_comap_mk_iff_pull Rₙ
    (identityComponentIdeal k (A ⧸ Rₙ)) z).mpr ((mem_killSubgroup_iff _ _).mp hz))

theorem augmentation (π : B →ₐc[k] (A ⧸ Rₙ))
    (hs : Function.Surjective (pull π))
    (hk : (pull π).ker = Subgroup.comap (inc Rₙ) C)
    (hr : kerIdeal π = vanishingIdeal k (A ⧸ Rₙ) (pull π).ker) :
    ∃ σ : Π, IsRational σ ∧
      (∀ z (x : D), (σ (pull π z) x).val = Ad (inc Rₙ z) x.val) ∧
      ∀ g ∈ V J, σ g = 1 := by
  let τ : Representation k Npts 𝔤 := (AdRep k A).comp (inc Rₙ)
  have ht : IsRational τ := by
    intro f x
    obtain ⟨a,ha⟩ := isRationalRep_Ad (k := k) («A» := A) f x
    exact ⟨Ideal.Quotient.mk Rₙ a,fun z => ha _⟩
  have hτ (z : Npts) : D ≤ Submodule.comap (τ z) D :=
    fun _ hx => plane_stable hx (normaliser_image.le ⟨z,rfl⟩)
  let ρ := τ.subrepresentation D hτ
  have he (z : Npts) (hz : inc Rₙ z ∈ V K) : ρ z = 1 :=
    LinearMap.ext fun x => Subtype.ext (plane_fixed x.prop hz)
  have hker (z : Npts) (hz : z ∈ (pull π).ker) : ρ z = 1 := by
    rw [hk] at hz
    exact he z (central_le hz)
  obtain ⟨σ,hσ,h⟩ := rational_quotient π hs hr ρ (ht.sub _ _) hker
  refine ⟨σ,hσ,fun z x => by rw [h]; rfl,?_⟩
  intro g hg
  obtain ⟨z,hz,rfl⟩ := lift_component π hs hg
  exact (h z).trans (he z hz)

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.ReverseExample
