import CompleteReducibility.NormaliserInterval
import CompleteReducibility.Semisimplicity.SmallDimension
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Normaliser.Main

/-! # The relative small-dimension theorem in Corollary 4.5

The small dimension criterion in GLR Corollary 4.5.
-/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u v
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups
variable {k A B : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "inc" I:max => kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I)
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "ev" D:max => Spec.mapMulEquiv (R := k) (S := D) (T := k)

omit [IsAlgClosed k] in
private theorem semisimple_of_image {G Q W : Type*} [Group G] [Group Q]
    [AddCommGroup W] [Module k W] (ρ : Representation k Q W) (f : G →* Q)
    (H : Subgroup G) (h : (ρ.restrict (H.map f)).IsSemisimpleRepresentation) :
    (Representation.restrict (ρ.comp f) H).IsSemisimpleRepresentation := by
  refine h.of_same_operators ?_ (fun g => ⟨⟨_,g,g.2,rfl⟩,rfl⟩)
  rintro ⟨_,g,hg,rfl⟩
  exact ⟨⟨g,hg⟩,rfl⟩

variable [IsDomain B]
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

/-- GLR Corollary 4.5, characteristic zero. The action is on H itself. -/
theorem corollary_4_5_char_zero [CharZero k]
    (π : B →ₐc[k] (A ⧸ Rₙ)) (hs : Function.Surjective (pull π)) (hk : (pull π).ker = Cₙ)
    (ρ : Representation k (Pt B) W) (hρ : IsRational ρ)
    (H : Subgroup Npts) (hH : IsZariskiClosedPoints H) (hc : Rel H) :
    (Representation.restrict (ρ.comp (pull π)) H).IsSemisimpleRepresentation := by
  obtain ⟨hr,ht⟩ := comparison_points hG K hK π hs hk
  exact semisimple_of_image ρ _ H
    (hρ.semisimple_restrict_charZero hr (hH.map_morphism π) ((ht H).mp hc))

/-- GLR Corollary 4.5 in positive characteristic, including the case
where the order of the component group of π(H) is divisible by p. -/
theorem corollary_4_5 (p : ℕ) [Fact p.Prime] [CharP k p]
    (π : B →ₐc[k] (A ⧸ Rₙ)) (hs : Function.Surjective (pull π)) (hk : (pull π).ker = Cₙ)
    (ρ : Representation k (Pt B) W) (hρ : IsRational ρ) (hw : Module.finrank k W ≤ p)
    (H : Subgroup Npts) (hc : Rel H) :
    (Representation.restrict (ρ.comp (pull π)) H).IsSemisimpleRepresentation := by
  obtain ⟨hr,ht⟩ := comparison_points hG K hK π hs hk
  exact semisimple_of_image ρ _ H (BHMR.small_dimension hr ρ hρ hw _ ((ht H).mp hc))

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
