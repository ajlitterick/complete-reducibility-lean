import AlgGroups.Structure.Disconnected.CocharacterLifts
import AlgGroups.Structure.Morphisms.NestedEmbeddings
import CompleteReducibility.LinearlyReductiveSubgroupCR
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Normaliser.Supplement

/-! # The covering from the derived subgroup of K° to the quotient component

The covering isogeny [K°,K°] → (N/C)° for GLR §§4.1 and 4.2.
-/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups
variable {k A B : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)
local notation:max "idI" R:max => identityComponentIdeal k R

/-- A surjection with finite kernel on points between connected groups is
an isogeny, expressed using the injective comorphism and finite kernel. -/
private theorem restrict_component_cover [IsDomain A] [_root_.IsReduced B]
    (f : B →ₐc[k] A) (hf : (pull f).range = V (idI B)) (hfin : Finite (pull f).ker) :
    ∃ q : (B ⧸ idI B) →ₐc[k] A, Function.Injective q ∧
      ((pull q).ker : Set (Pt A)).Finite := by
  obtain ⟨q,hqi,hq⟩ := factor_component f hf
  refine ⟨q,hqi,(Set.finite_coe_iff.mp hfin).subset ?_⟩
  intro x hx
  rw [SetLike.mem_coe,MonoidHom.mem_ker,← hq,MonoidHom.comp_apply,
      MonoidHom.mem_ker.mp hx,map_one]

variable (hG : IsReductive k (Spec[k] A)) (K : Ideal A) [K.IsHopfIdeal k]
  (hK : IsReductive k (Spec[k] (A ⧸ K))) [_root_.IsReduced B]
local notation "I₀" => Ideal.comap (Ideal.Quotient.mk K) (idI (A ⧸ K))
local notation "Rₙ" => vanishingIdeal k A (normaliserPoints k I₀)
local notation "U" => ((A ⧸ K) ⧸ idI (A ⧸ K))
local notation "D" => (U ⧸ derivedIdeal k U)
include hG hK

set_option maxHeartbeats 600000 in
/-- The supplement in Lemma 3.1 gives a covering of the quotient's
identity component by the derived group of the original actor. -/
theorem quotient_component_cover
    (π : B →ₐc[k] (A ⧸ Rₙ)) (hs : Function.Surjective (pull π))
    (hk : (pull π).ker = (centraliserPoints k I₀).comap (inc Rₙ)) :
    ∃ q : (B ⧸ idI B) →ₐc[k] D, Function.Injective q ∧ ((pull q).ker : Set (Pt D)).Finite := by
  have := isReduced_of_isReductive hK
  have : IsDomain D := isDomain_quotient_derivedIdeal
  obtain ⟨J,_,_,_,hn,hd,hfin,_,⟨m,he,hres⟩,_⟩ := lemma_3_1 hG K hK
  obtain ⟨_,hs',_⟩ := hres B π hs hk
  let a := (mkH (idI (A ⧸ K))).comp (mkH K)
  let d := (mkH (derivedIdeal k U)).comp a
  have hd' : (pull d).range = (V (idI (A ⧸ J))).map (inc J) := by
    have hD : V (derivedIdeal k U) = derivedPoints k U := SetLike.ext fun x =>
      (mem_killSubgroup_iff _ _).trans (killsIdeal_derivedIdeal_iff x)
    unfold d
    rw [kPointsPullHom_comp,MonoidHom.range_comp,inc_range,hD,derivedPoints,map_commutator,
      Subgroup.map_top,hd]
    unfold a
    rw [kPointsPullHom_comp,MonoidHom.range_comp,inc_range]
  have hj : (pull d).range ≤ V J :=
    hd'.le.trans ((map_le_range _ _).trans (inc_range J).le)
  have hR : (inc Rₙ).range = normaliserPoints k I₀ := by
    obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) K (idI (A ⧸ K))
    have : IsDomain (A ⧸ I₀) := isDomain_of_bialgEquiv e
    exact (inc_range Rₙ).trans (reduced_normaliser I₀).2
  have hds : Function.Surjective d := by
    intro x
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective w
    exact ⟨t,rfl⟩
  obtain ⟨i,_,hi⟩ := exists_surjective_comp_eq_of_range_le (mkH Rₙ) d
    Ideal.Quotient.mk_surjective hds (hj.trans (hn.trans hR.ge))
  have ei : (inc Rₙ).comp (pull i) = pull d := by rw [← kPointsPullHom_comp,hi]
  apply restrict_component_cover (i.comp π)
  · refine le_antisymm (range_le_component_of_domain _) ?_
    intro y hy
    obtain ⟨x,hx,rfl⟩ := component_le_image (m.comp π) hs' hy
    obtain ⟨z,hz⟩ := hd'.ge ⟨x,hx,rfl⟩
    have heq : pull i z = pull m x := by
      apply kPointsPullHom_mk_injective Rₙ
      rw [← MonoidHom.comp_apply,ei,hz,← MonoidHom.comp_apply,← kPointsPullHom_comp,he]
    exact ⟨z,congrArg (pull π) heq⟩
  · have hdj := injective_kPointsPullHom_of_surjective (p := d) hds
    let g : (pull (i.comp π)).ker → ↥(V J ⊓ centraliserPoints k I₀ : Subgroup (Pt A)) :=
      fun x => ⟨pull d x,hj ⟨x,rfl⟩,by
        rw [← ei,MonoidHom.comp_apply]
        exact mem_comap.mp (hk.le (show pull i x ∈ (pull π).ker from x.property))⟩
    exact Finite.of_injective g fun _ _ h => Subtype.ext (hdj (congrArg Subtype.val h))

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
