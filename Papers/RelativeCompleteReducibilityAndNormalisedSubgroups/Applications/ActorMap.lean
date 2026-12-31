import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Applications.ComponentCover

/-! # The natural map from K° onto the quotient component

The natural map from K° onto (N/C)°.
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
variable (hG : IsReductive k (Spec[k] A)) (K : Ideal A) [K.IsHopfIdeal k]
  (hK : IsReductive k (Spec[k] (A ⧸ K))) [_root_.IsReduced B]
local notation "I₀" => Ideal.comap (Ideal.Quotient.mk K) (idI (A ⧸ K))
local notation "Rₙ" => vanishingIdeal k A (normaliserPoints k I₀)
local notation "U" => ((A ⧸ K) ⧸ idI (A ⧸ K))
include hG hK

set_option maxHeartbeats 600000 in
/-- The natural action on the connected normal subgroup gives the entire
identity component of the quotient, with kernel the centre of that subgroup. -/
theorem actor_quotient_map
    (π : B →ₐc[k] (A ⧸ Rₙ)) (hs : Function.Surjective (pull π))
    (hk : (pull π).ker = (centraliserPoints k I₀).comap (inc Rₙ)) :
    ∃ i : (A ⧸ Rₙ) →ₐc[k] U, i.comp (mkH Rₙ) = (mkH (idI (A ⧸ K))).comp (mkH K) ∧
      (pull (i.comp π)).range = V (idI B) ∧ (pull (i.comp π)).ker = Subgroup.center (Pt U) := by
  have := isReduced_of_isReductive hK
  obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) K (idI (A ⧸ K))
  have : IsDomain (A ⧸ I₀) := isDomain_of_bialgEquiv e
  let a := (mkH (idI (A ⧸ K))).comp (mkH K)
  have ha : (pull a).range = V I₀ := by
    unfold a
    rw [kPointsPullHom_comp,MonoidHom.range_comp,inc_range,comap_points]
  have hsa : Function.Surjective a := by
    intro x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨z,rfl⟩
  have hr : (pull a).range ≤ (inc Rₙ).range := by
    rw [ha,inc_range]
    exact fun x hx => (mem_killSubgroup_iff _ _).mpr fun t ht =>
      (mem_killSubgroup_iff _ _).mp hx t ((reduced_normaliser I₀).1 ht)
  obtain ⟨i,_,hi⟩ := exists_surjective_comp_eq_of_range_le (mkH Rₙ) a
    Ideal.Quotient.mk_surjective hsa hr
  have ei : (inc Rₙ).comp (pull i) = pull a := by rw [← kPointsPullHom_comp,hi]
  refine ⟨i,hi,le_antisymm (range_le_component_of_domain _) ?_,?_⟩
  · obtain ⟨J,_,_,_,_,hd,_,_,⟨m,he,hres⟩,_⟩ := lemma_3_1 hG K hK
    obtain ⟨_,hs',_⟩ := hres B π hs hk
    intro y hy
    obtain ⟨x,hx,rfl⟩ := component_le_image (m.comp π) hs' hy
    have hx' : inc J x ∈ (pull a).range := by
      rw [ha,comap_points]
      apply commutator_le_self _
      exact hd.le ⟨x,hx,rfl⟩
    obtain ⟨z,hz⟩ := hx'
    have heq : pull i z = pull m x := by
      apply kPointsPullHom_mk_injective Rₙ
      rw [← MonoidHom.comp_apply,ei,hz,← MonoidHom.comp_apply,← kPointsPullHom_comp,he]
    exact ⟨z,congrArg (pull π) heq⟩
  · ext x
    rw [kPointsPullHom_comp,show ((pull π).comp (pull i)).ker = (pull π).ker.comap (pull i) from rfl,hk,comap_comap,ei,mem_comap,central_iff,
      ← ha,mem_center_iff]
    constructor
    · exact fun hx y => injective_kPointsPullHom_of_surjective (p := a) hsa
        (by rw [map_mul,map_mul]; exact (hx _ ⟨y,rfl⟩).eq.symm)
    · rintro hx _ ⟨y,rfl⟩
      exact (show Commute x y from (hx y).symm).map _

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
