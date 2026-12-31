import AlgGroups.Structure.Lie.Separability.FixedDimensions
import AlgGroups.Structure.Lie.Separability.IdentityComponent
import ReductiveReps.GIT.TupleOrbits.Limit
import CompleteReducibility.Relative.Actors
import CompleteReducibility.Separability.StabiliserDimension
import Papers.OnRelativeCompleteReducibility.ClosedOrbits.Tuples.GeometricLeviImage

/-! # The relative separability criterion

Theorem 5.1 of Gruchot, Litterick and Röhrle. Apply the stabiliser
dimension comparison to the tuple consisting of all points of H. -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups
open DisconnectedKempf

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A]

local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "inc" I:max => kPointsPullHom (k := k) (mkH I)
local notation:max "pts" => MulEquiv.toMonoidHom (Spec.mapMulEquiv (R := k) (S := A) (T := k))

variable (hG : IsReductive k (Spec[k] A)) (K : Ideal A) [K.IsHopfIdeal k]
  (hK : IsReductive k (Spec[k] (A ⧸ K))) (H : Subgroup (WithConv (A →ₐ[k] k)))
local notation:max "Kₛ" => ClosedSubgroupScheme.ofHopfIdeal k A K
local notation:max "K₀" => Ideal.comap (Ideal.Quotient.mk K) (identityComponentIdeal k (A ⧸ K))

section Connected
variable [IsDomain (A ⧸ K)]

include hG in
private theorem centralised_limit (hn : H ≤ normaliserPoints k K)
    (hsep : IsSeparableFor K H) (hss : IsSemisimpleAd K H)
    (c : Cocharacter k (Spec[k] A)) (hc : CocharFactorsThrough K c)
    (hp : H ≤ parSubgroup k k c) :
    ∃ g ∈ V K, ∀ x, ∀ hx : x ∈ H, limitMapPoints c ⟨x,hp hx⟩ = g * x * g⁻¹ := by
  have := isReduced_of_isReductive hG
  let v : H → Pt A := fun i => i.1
  let w : H → Pt A := fun i => limitMapPoints c ⟨i.1,hp i.2⟩
  have hw : InClosure (inc K).range v w := by
    have hh := RelativeOrbit.limit_in_closure (mkH K) (z := v) (cocharRestrict K c hc)
    rw [restrict_push K c hc] at hh
    exact hh fun i => hp i.2
  by_contra hnconj
  have hne : ∀ g ∈ (inc K).range, w ≠ conjTuples H g v := fun g hg e =>
    hnconj ⟨g,(inc_range K).le hg,fun x hx => congrFun e ⟨x,hx⟩⟩
  have hd := stabiliser_boundary_lt (mkH K) v w hw hne
  have hv : Set.range v = (H : Set (Pt A)) := Subtype.range_coe
  have hw' : Set.range w = (limitImage c H : Set (Pt A)) := by
    ext x
    change (∃ i : H, w i = x) ↔ x ∈ limitImage c H
    rw [mem_limitImage_iff c hp]
    exact ⟨fun ⟨i,hi⟩ => ⟨_,i.2,hi⟩,fun ⟨z,hz,he⟩ => ⟨⟨z,hz⟩,he⟩⟩
  rw [hv,hw',relative_centraliser_dim,relative_centraliser_dim] at hd
  unfold IsSeparableFor at hsep
  rw [hsep] at hd
  apply hd.not_ge
  exact (Submodule.finrank_mono (relative_centraliser_lie_le K (limitImage c H))).trans
    (limit_lieFixed_le c K H (stable_of_normalises K H hn) hp hss)

include hG hK in
private theorem separable_criterion_connected
    (hn : H ≤ normaliserPoints k K) (hsep : IsSeparableFor K H) (hss : IsSemisimpleAd K H) :
    IsRelativelyGCompletelyReducible k A Kₛ (H.map pts) := by
  have := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨c,hm⟩ := exists_minimal_relative_cocharacter Kₛ (H.map pts)
  let d := (Kₛ).cocharacter k c
  have hc : CocharFactorsThrough K d :=
    (ClosedSubgroupScheme.exists_cocharacter_ofHopfIdeal_iff (k := k) K d).mp ⟨c,rfl⟩
  have hp : H ≤ parSubgroup k k d := fun x hx =>
    (mem_dynamicParabolic_mapMulEquiv_iff k A d x).mp (hm.prop.2 ⟨x,hx,rfl⟩)
  obtain ⟨g,hg,he⟩ := centralised_limit hG K H hn hsep hss d hc hp
  apply (relativeCR_iff_conjugate_minimal_image hG hK hm).mpr
  refine ⟨Spec.mapMulEquiv g,(mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal K g).mpr
    ((mem_killSubgroup_iff K g).mp hg),leviImage_eq_conj hm.prop.2 ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have h := congrArg (Spec.mapMulEquiv (R := k) (S := A) (T := k)) (he x hx)
  rw [mapMulEquiv_limitMapPoints,map_mul,map_mul,map_inv] at h
  exact h

end Connected

include hG hK in
/-- **Journal Theorem 5.1.** H normalises K°, is separable for K, and
acts semisimply on Lie K. No characteristic condition is imposed. -/
theorem theorem_5_1 (hn : H ≤ normaliserPoints k K₀)
    (hsep : IsSeparableFor K H) (hss : IsSemisimpleAd K H) :
    IsRelativelyGCompletelyReducible k A Kₛ (H.map pts) := by
  have := isReduced_of_isReductive hK
  obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) K (identityComponentIdeal k (A ⧸ K))
  have : IsDomain (A ⧸ K₀) := isDomain_of_bialgEquiv e
  have hr := (isReductive_iff_of_bialgEquiv e).mpr (isReductive_quotient_identityComponentIdeal hK)
  apply (component_actor K _).mpr
  exact separable_criterion_connected hG K₀ hr H hn
    ((isSeparableFor_component K H).mpr hsep) ((isSemisimpleAd_component K H).mpr hss)

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
