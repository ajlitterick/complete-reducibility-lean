import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Semisimplicity.ActorKernel
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Semisimplicity.TensorCriterion

/-! # The specialisation of Corollary 4.6 in journal Remark 4.7 -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u v

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups

variable {k A B : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
  {W : Type v} [AddCommGroup W] [Module k W]

local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)

variable (K : Ideal A) [K.IsHopfIdeal k] (hK : IsReductive k (Spec[k] (A ⧸ K)))
local notation "D₀" => identityComponentIdeal k (A ⧸ K)
local notation "I₀" => Ideal.comap (Ideal.Quotient.mk K) D₀
local notation "Rₙ" => vanishingIdeal k A (normaliserPoints k I₀)
local notation "Nₐ" => A ⧸ Rₙ
include hK

local notation:max "ev" D:max => Spec.mapMulEquiv (R := k) (S := D) (T := k)
variable (hG : IsReductive k (Spec[k] A))
include hG

/-- Remark 4.7, final sentence. The endomorphism module is tested on H
using the action pulled back to K from N/C. -/
theorem remark_4_7 [IsDomain B] [FiniteDimensional k W]
    (i : Nₐ →ₐc[k] (A ⧸ K)) (hi : i.comp (mkH Rₙ) = mkH K)
    (π : B →ₐc[k] Nₐ) (hs : Function.Surjective (pull π))
    (hk : (pull π).ker = (centraliserPoints k I₀).comap (inc Rₙ))
    (ρ : Representation k (Pt B) W) (hρ : IsRational ρ)
    (hT : IsTorusIdeal k B (closureIdentityIdeal ρ.ker))
    (H : Subgroup (Pt (A ⧸ K)))
    (hss : (Representation.restrict (Representation.tprod (ρ.comp (pull (i.comp π)))
      (Representation.dual (ρ.comp (pull (i.comp π))))) H).IsSemisimpleRepresentation) :
    IsGCompletelyReducible k (A ⧸ K) (H.map (ev (A ⧸ K)).toMonoidHom) := by
  apply (isRelativelyGCompletelyReducible_iff_of_subgroup K hK hG H).mp
  let f := pull (i.comp π)
  have he (x : Pt (A ⧸ K)) :
      (ρ.tprod ρ.dual) (f x) = Representation.tprod (ρ.comp f) (Representation.dual (ρ.comp f)) x := by
    rw [Representation.tprod_apply,Representation.tprod_apply,Representation.dual_apply,
      Representation.dual_apply,MonoidHom.comp_apply,MonoidHom.comp_apply,map_inv f]
  have him : ((ρ.tprod ρ.dual).restrict ((H.map (pull i)).map (pull π))).IsSemisimpleRepresentation := by
    rw [Subgroup.map_map,← kPointsPullHom_comp]
    refine hss.of_same_operators (fun x => ⟨⟨_,x,x.2,rfl⟩,he x⟩) ?_
    rintro ⟨_,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,(he x).symm⟩
  have h := corollary_4_6 hG K hK π hs hk ρ hρ hT _ him
  have hmap : (H.map (pull i)).map (inc Rₙ) = H.map (inc K) := by
    rw [Subgroup.map_map,← kPointsPullHom_comp,hi]
  rwa [hmap] at h

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
