import AlgGroups.Structure.Dynamic.SubgroupCocharacters
import CompleteReducibility.Relative.Descent.ScalarExtension

/-! # Reductivity of the acting Levi and independence of the presentation -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct
universe u

namespace AlgebraicGeometry.GroupScheme

section Geometric

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] {K : ClosedSubgroupScheme (Spec[k] A)}
  {c : Cocharacter k (Spec[k] A)}

set_option maxHeartbeats 600000 in
theorem reductive_actor_levi (hK : K.IsReductive k) (hc : c.hom ∈ K.pointsSubgroup (Gm k)) :
    ∃ M : ClosedSubgroupScheme (Spec[k] A), M.IsReductive k ∧
      M.pointsSubgroup (baseSpec k) = K.pointsSubgroup (baseSpec k) ⊓ dynamicLevi k A c := by
  obtain ⟨I,_,h₁,h₂⟩ := K.exists_ofHopfIdeal_equiv
  have hi := isReductive_quotient_of_le_of_le K hK I h₁ h₂
  have he (X : Over (Spec ↧k)) : K.pointsSubgroup X =
      (ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup X :=
    le_antisymm (ClosedSubgroupScheme.pointsSubgroup_mono h₁ X)
      (ClosedSubgroupScheme.pointsSubgroup_mono h₂ X)
  rw [he,← ClosedSubgroupScheme.exists_cocharacter_iff_hom_mem,
    ClosedSubgroupScheme.exists_cocharacter_ofHopfIdeal_iff] at hc
  let J := dynamicLeviIdeal k (A ⧸ I) (cocharRestrict I c hc)
  have hj := isReductive_dynamicLevi_of_isReductive hi (cocharRestrict I c hc)
  have := isReduced_of_isReductive hj
  obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) I J
  have : _root_.IsReduced (A ⧸ J.comap (Ideal.Quotient.mk I)) :=
    isReduced_of_injective e.toAlgEquiv.toRingEquiv.toRingHom e.injective
  refine ⟨ClosedSubgroupScheme.ofHopfIdeal k A _,isReductive_of_bialgEquiv e hj,?_⟩
  rw [he]
  ext x
  obtain ⟨u,rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective x
  rw [mem_pointsSubgroup_ofHopfIdeal_mapMulEquiv_iff,mem_inf,
    mem_pointsSubgroup_ofHopfIdeal_mapMulEquiv_iff, ← killsIdeal_levi_iff_mem]
  unfold J
  rw [← map_mk_dynamicLeviIdeal I c hc,comap_map_mk_eq_sup,
    CommutingCocharacters.killsIdeal_sup_iff,and_comm]

end Geometric

variable {F k A : Type u} [Field F] [Field k] [Algebra F k]
  [CommRing A] [HopfAlgebra F A] [IsAlgClosed k] [Algebra.FiniteType F A]
  {K L : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A))}
  {H : Subgroup (Points (Spec[k] (k ⊗[F] A)) (baseSpec k))}
local notation:max "Gr" => (k ⊗[F] A)

theorem rational_iff_same_points (hG : IsReductive k (Spec[k] Gr))
    (hf : IsDefinedOver F (K.pointsSubgroup (baseSpec k)))
    (he : K.pointsSubgroup (baseSpec k) = L.pointsSubgroup (baseSpec k)) :
    IsRelativelyGCompletelyReducibleOver F K H ↔ IsRelativelyGCompletelyReducibleOver F L H := by
  have hm (c : Cocharacter k (Spec[k] Gr)) : RationalIn F K c ↔ RationalIn F L c := by
    rw [RationalIn,RationalIn,cochar_mem_iff_eval,cochar_mem_iff_eval,he]
  have hc : RelativeCocharacterCriterionOver F K H ↔ RelativeCocharacterCriterionOver F L H := by
    simp only [RelativeCocharacterCriterionOver,IsRationalParabolic,RationalWitness,hm]
  exact ⟨fun h => (hc.mp (h.criterion hG)).descend hG (he ▸ hf),
    fun h => (hc.mpr (h.criterion hG)).descend hG hf⟩

end AlgebraicGeometry.GroupScheme
