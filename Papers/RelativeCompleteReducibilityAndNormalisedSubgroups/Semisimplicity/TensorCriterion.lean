import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Normaliser.Main
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Semisimplicity.TensorImage

/-! # Gruchot–Litterick–Röhrle, Corollary 4.6 -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj
universe u v
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups

variable {k A B : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B] [IsDomain B]
  {W : Type v} [AddCommGroup W] [Module k W] [Module.Finite k W]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (Bialgebra.Quotient.mkBialgHom (R := k) I)

variable (hG : IsReductive k (Spec[k] A)) (K : Ideal A) [K.IsHopfIdeal k]
  (hK : IsReductive k (Spec[k] (A ⧸ K)))
local notation "Kₛ" => ClosedSubgroupScheme.ofHopfIdeal k A K
local notation "I₀" => Ideal.comap (Ideal.Quotient.mk K) (identityComponentIdeal k (A ⧸ K))
local notation "Rₙ" => vanishingIdeal k A (normaliserPoints k I₀)

include hG hK in
/-- **Journal Corollary 4.6**. The quotient is connected, and the
identity component of the kernel of its action on W is a torus. -/
theorem corollary_4_6
    (π : B →ₐc[k] (A ⧸ Rₙ)) (hs : Function.Surjective (pull π))
    (hk : (pull π).ker = (centraliserPoints k I₀).comap (inc Rₙ))
    (ρ : Representation k (Pt B) W) (hρ : IsRational ρ)
    (hT : IsTorusIdeal k B (closureIdentityIdeal ρ.ker))
    (H : Subgroup (Pt (A ⧸ Rₙ)))
    (hss : ((ρ.tprod ρ.dual).restrict (H.map (pull π))).IsSemisimpleRepresentation) :
    IsRelativelyGCompletelyReducible k A Kₛ ((H.map (inc Rₙ)).map
      (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
  obtain ⟨hr,he⟩ := comparison_points hG K hK π hs hk
  exact (he H).mpr (cr_of_tensor_semisimple hr ρ hρ hT _ hss)

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
