import AlgGroups.Structure.Disconnected.ComponentOrder
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Applications.RankQuotient
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Applications.Reductivity

/-! # The positive characteristic radical test of Theorem 4.2

The component-group and unipotent radical steps of GLR Theorem 4.2(2).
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
local notation:max "ev" D:max => Spec.mapMulEquiv (R := k) (S := D) (T := k)

variable (hG : IsReductive k (Spec[k] A)) (K : Ideal A) [K.IsHopfIdeal k]
  (hK : IsReductive k (Spec[k] (A ⧸ K)))
local notation "Kₛ" => ClosedSubgroupScheme.ofHopfIdeal k A K
local notation "X" => ClosedSubgroupScheme.pointsSubgroup
  (ClosedSubgroupScheme.identityComponent k A Kₛ) (baseSpec k)
local notation "I₀" => Ideal.comap (Ideal.Quotient.mk K) (identityComponentIdeal k (A ⧸ K))
local notation "Rₙ" => vanishingIdeal k A (normaliserPoints k I₀)
local notation "ιN" => affinePoints (k := k) (A := A) (D := A ⧸ Rₙ) (mkH Rₙ)
include hG hK

variable (H : ClosedSubgroupScheme (Spec[k] A))
local notation "Hₛ" => ClosedSubgroupScheme.pointsSubgroup H (baseSpec k)
local notation "πₛ" π:max => affinePoints (k := k) (A := B) (D := A ⧸ Rₙ) π
local notation "img" π:max => Subgroup.comap (MulEquiv.toMonoidHom (ev B))
  (Subgroup.map (πₛ π) (Subgroup.comap ιN Hₛ))

set_option maxHeartbeats 800000 in
/-- GLR 4.2(2) from the connected absolute rank theorem on K°.
The index is taken on π(H), without a restriction on the components of H. -/
theorem radical_test_of_reductive_subgroups [_root_.IsReduced B]
    (hn : Hₛ ≤ normalizer X) (π : B →ₐc[k] (A ⧸ Rₙ)) (hs : Function.Surjective (pull π))
    (hk : (pull π).ker = (centraliserPoints k I₀).comap (inc Rₙ))
    (hr : ReductiveSubgroupsGCR k ((A ⧸ K) ⧸ identityComponentIdeal k (A ⧸ K)))
    (hi : (componentOrder (img π) : k) ≠ 0) :
    IsRelativelyGCompletelyReducible k A Kₛ Hₛ ↔ unipotentRadicalOfPoints Hₛ ≤ centralizer X := by
  refine ⟨theorem_4_2_1 hG K hK H hn,fun hu => ?_⟩
  have := isReduced_of_isReductive hK
  obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) K (identityComponentIdeal k (A ⧸ K))
  have : IsDomain (A ⧸ I₀) := isDomain_of_bialgEquiv e
  have he : (Kₛ).identityComponent k A = ClosedSubgroupScheme.ofHopfIdeal k A I₀ := by
    have same (J : Ideal A) [J.IsHopfIdeal k] (hj : J = I₀) :
        ClosedSubgroupScheme.ofHopfIdeal k A J = ClosedSubgroupScheme.ofHopfIdeal k A I₀ := by
      subst J
      rfl
    exact same _ (component_ideal K)
  have hm : Hₛ ≤ (ιN).range := by rw [transport_normaliser I₀,← he]; exact hn
  have hker : (πₛ π).ker = (centralizer X).comap ιN := by rw [he]; exact transport_kernel I₀ π hk
  obtain ⟨f,hf,huf⟩ := restrict_to_closed Rₙ π (centralizer X) hker H hm
  have h := theorem_1 hG K hK π hs hk (H.preimage (mkH Rₙ))
  rw [ClosedSubgroupScheme.preimage_pointsSubgroup,Subgroup.map_comap_eq_self hm,hf] at h
  rw [hf,Subgroup.comap_map_eq_self_of_injective (show Function.Injective (ev B).toMonoidHom
    from Spec.mapMulEquiv.injective)] at hi
  obtain ⟨hcl,hred⟩ := image_reductive_component f (huf.mp hu)
  exact h.mpr (ReductiveSubgroupsGCR.apply_component (comparison_points hG K hK π hs hk).1
    (quotient_reductive_subgroups hG K hK π hs hk hr) hcl hred hi)

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
