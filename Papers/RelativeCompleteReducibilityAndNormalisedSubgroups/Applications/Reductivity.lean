import AlgGroups.Structure.Morphisms.ClosedRestriction
import AlgGroups.Structure.Morphisms.Quotient.NormaliserQuotient
import CompleteReducibility.RadicalCriterion
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Normaliser.Irreducibility

/-! # Corollaries 2 and 4.1 and the radical criteria of Theorem 4.2

Gruchot, Litterick and Röhrle, *Relative complete reducibility and
normalized subgroups*, Forum Math. Sigma 8 (2020), e30, Corollary 4.1,
Theorem 4.2(1), Theorem 4.2(2) in characteristic zero and Corollary 2.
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

-- Quotient the reduced normaliser by the centraliser inside it.
theorem normaliser_quotient (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] :
    let R := vanishingIdeal k A (normaliserPoints k I)
    ∃ (Q : Type u) (_ : CommRing Q) (_ : HopfAlgebra k Q) (_ : Algebra.FiniteType k Q)
      (_ : _root_.IsReduced Q) (π : Q →ₐc[k] (A ⧸ R)), Function.Surjective (pull π) ∧
      (pull π).ker = (centraliserPoints k I).comap (inc R) := by
  obtain ⟨Q,_,_,_,_,π,hs,hk,_⟩ := smooth_normaliser_quotient (k := k) I
  exact ⟨Q,inferInstance,inferInstance,inferInstance,inferInstance,π,hs,hk⟩

variable (hG : IsReductive k (Spec[k] A)) (K : Ideal A) [K.IsHopfIdeal k]
  (hK : IsReductive k (Spec[k] (A ⧸ K)))
local notation "Kₛ" => ClosedSubgroupScheme.ofHopfIdeal k A K
local notation "X" => ClosedSubgroupScheme.pointsSubgroup
  (ClosedSubgroupScheme.identityComponent k A Kₛ) (baseSpec k)
local notation "I₀" => Ideal.comap (Ideal.Quotient.mk K) (identityComponentIdeal k (A ⧸ K))
local notation "Rₙ" => vanishingIdeal k A (normaliserPoints k I₀)
local notation "ιN" => affinePoints (k := k) (A := A) (D := A ⧸ Rₙ) (mkH Rₙ)
include hG hK

set_option maxHeartbeats 600000 in
private theorem projection :
    ∃ (Q : Type u) (_ : CommRing Q) (_ : HopfAlgebra k Q) (_ : Algebra.FiniteType k Q)
      (π : Q →ₐc[k] (A ⧸ Rₙ)), IsReductive k (Spec[k] Q) ∧
      (ιN).range = normalizer X ∧ Function.Surjective (affinePoints (k := k) (A := Q) (D := A ⧸ Rₙ) π) ∧
      (affinePoints (k := k) (A := Q) (D := A ⧸ Rₙ) π).ker = (centralizer X).comap ιN ∧
      ∀ H : ClosedSubgroupScheme (Spec[k] (A ⧸ Rₙ)),
        IsRelativelyGCompletelyReducible k A Kₛ ((H.pointsSubgroup (baseSpec k)).map ιN) ↔
          IsGCompletelyReducible k Q ((H.pointsSubgroup (baseSpec k)).map (affinePoints (k := k) (A := Q) (D := A ⧸ Rₙ) π)) := by
  have := isReduced_of_isReductive hK
  obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) K (identityComponentIdeal k (A ⧸ K))
  have : IsDomain (A ⧸ I₀) := isDomain_of_bialgEquiv e
  obtain ⟨Q,_,_,_,_,π,hs,hk⟩ := normaliser_quotient (k := k) I₀
  obtain ⟨_,_,_,_,_,_,_,_,⟨_,_,hres⟩,_⟩ := lemma_3_1 hG K hK
  have he : (Kₛ).identityComponent k A = ClosedSubgroupScheme.ofHopfIdeal k A I₀ := by
    have same (J : Ideal A) [J.IsHopfIdeal k] (hj : J = I₀) :
        ClosedSubgroupScheme.ofHopfIdeal k A J = ClosedSubgroupScheme.ofHopfIdeal k A I₀ := by
      subst J
      rfl
    exact same _ (component_ideal K)
  refine ⟨Q,inferInstance,inferInstance,inferInstance,π,(hres Q π hs hk).1,?_,
    transport_surjective π hs,?_,theorem_1 hG K hK π hs hk⟩
  · rw [he]
    exact transport_normaliser I₀
  · rw [he]
    exact transport_kernel I₀ π hk

/-- Journal Corollary 4.1. The two images are the whole quotient and 1. -/
theorem corollary_4_1 :
    IsRelativelyGCompletelyReducible k A Kₛ (normalizer X) ∧
    IsRelativelyGCompletelyReducible k A Kₛ (centralizer X) := by
  obtain ⟨Q,_,_,_,π,_,hn,hs,hk,ht⟩ := projection hG K hK
  constructor
  · have h := ht (ClosedSubgroupScheme.top (Spec[k] (A ⧸ Rₙ)))
    rw [ClosedSubgroupScheme.top_pointsSubgroup,Subgroup.map_top,hn,Subgroup.map_top,
      MonoidHom.range_eq_top.mpr hs] at h
    exact h.mpr (isGCompletelyReducible_top k Q)
  · let C := ClosedSubgroupScheme.ker (ofBialgHom (A := A ⧸ Rₙ) (B := Q) π)
    have he : C.pointsSubgroup (baseSpec k) = (affinePoints (k := k) (A := Q) (D := A ⧸ Rₙ) π).ker :=
      SetLike.ext fun x => ClosedSubgroupScheme.mem_ker_pointsSubgroup_iff _ _ x
    have h := ht C
    have hc : centralizer X ≤ (ιN).range := (centralizer_le_normalizer _).trans hn.ge
    rw [he,Subgroup.map_ker_self,hk,Subgroup.map_comap_eq_self hc] at h
    exact h.mpr fun c _ => ⟨_,⟨c,rfl,rfl⟩,bot_le⟩

variable (H : ClosedSubgroupScheme (Spec[k] A))
local notation "Hₛ" => ClosedSubgroupScheme.pointsSubgroup H (baseSpec k)
variable (hn : H.pointsSubgroup (baseSpec k) ≤ normalizer
  (((ClosedSubgroupScheme.ofHopfIdeal k A K).identityComponent k A).pointsSubgroup (baseSpec k)))
include hn

set_option maxHeartbeats 800000 in
private theorem radical_test :
    (IsRelativelyGCompletelyReducible k A Kₛ Hₛ → unipotentRadicalOfPoints Hₛ ≤ centralizer X) ∧
    (CharZero k → unipotentRadicalOfPoints Hₛ ≤ centralizer X →
      IsRelativelyGCompletelyReducible k A Kₛ Hₛ) := by
  obtain ⟨Q,_,_,_,π,hQ,hN,_,hk,ht⟩ := projection hG K hK
  have hr : Hₛ ≤ (ιN).range := hn.trans hN.ge
  obtain ⟨f,he,hu⟩ := restrict_to_closed Rₙ π (centralizer X) hk H hr
  have h := ht (H.preimage (mkH Rₙ))
  rw [ClosedSubgroupScheme.preimage_pointsSubgroup,Subgroup.map_comap_eq_self hr,he] at h
  exact ⟨fun hc => hu.mpr (radical_in_kernel hQ f (h.mp hc)),
    fun _ hz => h.mpr (image_cr_char_zero hQ f (hu.mp hz))⟩

/-- Journal Theorem 4.2(1), with no characteristic restriction. -/
theorem theorem_4_2_1 (h : IsRelativelyGCompletelyReducible k A Kₛ Hₛ) :
    unipotentRadicalOfPoints Hₛ ≤ centralizer X :=
  (radical_test hG K hK H hn).1 h

/-- Journal Theorem 4.2(2), characteristic zero only. -/
theorem theorem_4_2_2_char_zero [CharZero k] :
    IsRelativelyGCompletelyReducible k A Kₛ Hₛ ↔ unipotentRadicalOfPoints Hₛ ≤ centralizer X :=
  ⟨theorem_4_2_1 hG K hK H hn, (radical_test hG K hK H hn).2 inferInstance⟩

/-- Journal Corollary 2, expressing centralisation element by element. -/
theorem corollary_2 :
    (IsRelativelyGCompletelyReducible k A Kₛ Hₛ →
      ∀ u ∈ unipotentRadicalOfPoints Hₛ, ∀ x ∈ X, Commute u x) ∧
    (CharZero k → (∀ u ∈ unipotentRadicalOfPoints Hₛ, ∀ x ∈ X, Commute u x) →
      IsRelativelyGCompletelyReducible k A Kₛ Hₛ) := by
  constructor
  · intro h u hu x hx
    exact (mem_centralizer_iff.mp (theorem_4_2_1 hG K hK H hn h hu) x hx).symm
  · intro _ hc
    exact (theorem_4_2_2_char_zero hG K hK H hn).mpr fun u hu =>
      mem_centralizer_iff.mpr fun x hx => (hc u hu x hx).eq.symm

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
