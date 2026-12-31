import AlgGroups.Structure.Rationality.ScalarImmersion
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Rationality.StableSupplement

/-! # The ground subgroup in the normaliser and its reduced geometric image -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups

variable {F k A B D : Type u} [Field F] [Field k] [Algebra F k]
  [CommRing A] [HopfAlgebra F A] [CommRing B] [HopfAlgebra F B]
  [CommRing D] [HopfAlgebra F D]
local notation:max "Geo" Y:max => (k ⊗[F] Y)
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f

variable (L : Ideal D) [L.IsHopfIdeal F]
local notation "m" => scalarQuotient F k L

variable [IsAlgClosed k] [Algebra.FiniteType F A] [Algebra.FiniteType F D]
  {K J : Ideal (k ⊗[F] A)} [K.IsHopfIdeal k] [J.IsHopfIdeal k]
  {j : (k ⊗[F] A) →ₐc[k] (k ⊗[F] D)} {π : (k ⊗[F] B) →ₐc[k] (k ⊗[F] D)}
local notation "T" => Subgroup.comap (pull j) (V J)
local notation "R" => vanishingIdeal k (Geo D) T

omit [IsAlgClosed k] [Algebra.FiniteType F A] [Algebra.FiniteType F D] in
theorem submodel_points : V R = T := by
  refine le_antisymm ?_ (le_killSubgroup_vanishingIdeal _)
  intro x hx
  apply (mem_killSubgroup_iff J _).mpr
  intro a ha
  refine (mem_killSubgroup_iff R _).mp hx (j a) ?_
  intro y hy
  exact (mem_killSubgroup_iff J _).mp (mem_comap.mp hy) a ha

omit [Algebra.FiniteType F D] in
theorem submodel_image (h : GroundNormaliser F K j π) (hg : GeometricSupplement (k := k) K J)
    [Ideal.IsHopfIdeal k (extendIdeal F k L)] (he : V (extendIdeal F k L) = V R) :
    (pull ((m).comp j)).range = V J := by
  have ht : V J ≤ (pull j).range := hg.subgroup.trans h.image.ge
  rw [kPointsPullHom_comp,MonoidHom.range_comp,scalar_image,he,submodel_points,
    Subgroup.map_comap_eq,inf_eq_right.mpr ht]

set_option maxHeartbeats 500000 in
theorem submodel_reductive (h : GroundNormaliser F K j π) (hg : GeometricSupplement (k := k) K J)
    (he : R = extendIdeal F k L) :
    IsReductive k (Spec[k] (Geo (D ⧸ L))) := by
  have := isReduced_of_isReductive hg.reductive
  let f := (m).comp j
  have hf := (immersion_restriction L h.immersion).surj
  have hker : RingHom.ker f.toAlgHom.toRingHom = J := by
    ext a
    change j a ∈ RingHom.ker (m).toAlgHom.toRingHom ↔ _
    rw [scalarQuotient_ker,← he]
    constructor
    · intro ha
      apply mem_of_forall_killsIdeal (k := k) J
      intro x hx
      obtain ⟨y,rfl⟩ := h.image.ge (hg.subgroup ((mem_killSubgroup_iff _ _).mpr hx))
      have hy : y ∈ T := (mem_killSubgroup_iff J _).mpr hx
      exact ha y hy
    exact fun ha y hy => (mem_killSubgroup_iff J (pull j y)).mp (mem_comap.mp hy) a ha
  let e := (quotBialgEquivOfKerEq f hf J hker).symm
  have : _root_.IsReduced (Geo (D ⧸ L)) :=
    isReduced_of_injective e.toAlgEquiv.toRingEquiv.toRingHom e.injective
  exact isReductive_of_bialgEquiv e hg.reductive

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
