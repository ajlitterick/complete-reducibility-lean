import AlgGroups.Structure.Morphisms.NormaliserPoints
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Normaliser.Supplement
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Preliminaries.Ambient
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Preliminaries.GenericTuples

/-! # Theorems 1 and 3 on relative complete reducibility and normalisation

Gruchot, Litterick and Röhrle, *Relative complete reducibility and
normalized subgroups*, Forum Math. Sigma 8 (2020), e30, Theorems 1 and 3.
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

variable (hG : IsReductive k (Spec[k] A)) (K : Ideal A) [K.IsHopfIdeal k]
  (hK : IsReductive k (Spec[k] (A ⧸ K))) [_root_.IsReduced B]
local notation "Kₛ" => ClosedSubgroupScheme.ofHopfIdeal k A K
local notation "I₀" => Ideal.comap (Ideal.Quotient.mk K) (identityComponentIdeal k (A ⧸ K))
local notation "Rₙ" => vanishingIdeal k A (normaliserPoints k I₀)
local notation "ιN" => affinePoints (A := A) (D := A ⧸ Rₙ) (mkH Rₙ)
include hG hK

set_option maxHeartbeats 800000 in
theorem comparison_points
    (π : B →ₐc[k] (A ⧸ Rₙ)) (hs : Function.Surjective (pull π))
    (hk : (pull π).ker = (centraliserPoints k I₀).comap (inc Rₙ)) :
    IsReductive k (Spec[k] B) ∧
    ∀ H : Subgroup (Pt (A ⧸ Rₙ)),
      IsRelativelyGCompletelyReducible k A Kₛ ((H.map (inc Rₙ)).map
        (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) ↔
        IsGCompletelyReducible k B ((H.map (pull π)).map
          (Spec.mapMulEquiv (R := k) (S := B) (T := k)).toMonoidHom) := by
  let I := I₀
  let R := Rₙ
  have := isReduced_of_isReductive hK
  obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) K (identityComponentIdeal k (A ⧸ K))
  have : IsDomain (A ⧸ I) := isDomain_of_bialgEquiv e
  obtain ⟨J,_,_,hm,_,hd,_,_,⟨m,he,hres⟩,_⟩ := lemma_3_1 hG K hK
  obtain ⟨hq,hf,hfin⟩ := hres B π hs hk
  refine ⟨hq,?_⟩
  have hR : V R = normaliserPoints k I := (reduced_normaliser I).2
  have hx : V I ≤ V R := fun x hx => (mem_killSubgroup_iff _ _).mpr fun a ha =>
    (mem_killSubgroup_iff _ _).mp hx a ((reduced_normaliser I).1 ha)
  let L := I.map (Ideal.Quotient.mk R)
  have : L.IsHopfIdeal k := isHopfIdeal_map_mk R I
  have eq : (V I).comap (inc R) = V L := by
    ext x
    rw [mem_comap,mem_killSubgroup_iff,mem_killSubgroup_iff]
    exact (killsIdeal_map_mk_iff R I x).symm
  have hn : (V L).Normal := by
    rw [← eq]
    constructor
    intro x hx' g
    have hg := hR.le ((inc_range R).le ⟨g,rfl⟩)
    rw [mem_comap,map_mul,map_mul,map_inv,mem_killSubgroup_iff]
    exact ((mem_normaliserPoints_iff I _).mp hg _ ((mem_killSubgroup_iff _ _).mp hx')).1
  have hmi : V (identityComponentIdeal k (A ⧸ J)) ≤ (V L).comap (pull m) := by
    rw [← eq,Subgroup.comap_comap,← kPointsPullHom_comp,he,← Subgroup.map_le_iff_le_comap,hd]
    rw [show V I = (V (identityComponentIdeal k (A ⧸ K))).map (inc K) from comap_points _ _]
    exact commutator_le_self _
  have hc (x : Pt (A ⧸ R)) (hx' : x ∈ (pull π).ker) (y : Pt (A ⧸ R)) (hy : y ∈ V L) :
      Commute x y := by
    rw [← eq] at hy
    have h := (central_iff I _).mp (mem_comap.mp (hk.le hx')) _ (mem_comap.mp hy)
    apply kPointsPullHom_mk_injective R
    rw [map_mul,map_mul]
    exact h.eq
  intro H
  refine (component_actor K _).trans ?_
  rw [actor_test hG,restrict_test R _ hx,eq]
  exact quotient_test (A := A ⧸ J) (B := B) (D := A ⧸ R) hm hq m π hf hfin L hn hmi hc _

private theorem comparison
    (π : B →ₐc[k] (A ⧸ Rₙ)) (hs : Function.Surjective (pull π))
    (hk : (pull π).ker = (centraliserPoints k I₀).comap (inc Rₙ)) :
    IsReductive k (Spec[k] B) ∧
    ∀ H : ClosedSubgroupScheme (Spec[k] (A ⧸ Rₙ)),
      IsRelativelyGCompletelyReducible k A Kₛ ((H.pointsSubgroup (baseSpec k)).map ιN) ↔
        IsGCompletelyReducible k B
          ((H.pointsSubgroup (baseSpec k)).map (affinePoints (A := B) (D := A ⧸ Rₙ) π)) := by
  obtain ⟨hq,ht⟩ := comparison_points hG K hK π hs hk
  refine ⟨hq,fun H => ?_⟩
  rw [← transport_image,← transport_image]
  exact ht _

/-- Journal Theorem 1. The quotient is supplied by its morphism, surjectivity
on geometric points and kernel C. Its reductivity follows from Lemma 3.1. -/
theorem theorem_1
    (π : B →ₐc[k] (A ⧸ Rₙ)) (hs : Function.Surjective (pull π))
    (hk : (pull π).ker = (centraliserPoints k I₀).comap (inc Rₙ))
    (H : ClosedSubgroupScheme (Spec[k] (A ⧸ Rₙ))) :
    IsRelativelyGCompletelyReducible k A Kₛ ((H.pointsSubgroup (baseSpec k)).map ιN) ↔
      IsGCompletelyReducible k B
          ((H.pointsSubgroup (baseSpec k)).map (affinePoints (A := B) (D := A ⧸ Rₙ) π)) :=
  (comparison hG K hK π hs hk).2 H

set_option maxHeartbeats 600000 in
/-- Journal Theorem 3, obtained by applying the forward implication of
Remark 2.2 to the subgroup assertion. -/
theorem theorem_3
    (π : B →ₐc[k] (A ⧸ Rₙ)) (hs : Function.Surjective (pull π))
    (hk : (pull π).ker = (centraliserPoints k I₀).comap (inc Rₙ))
    (n : ℕ) (hn : 0 < n) (v : Fin n → Points (Spec[k] (A ⧸ Rₙ)) (baseSpec k)) :
    IsZariskiClosedTupleOrbit ((Kₛ).pointsSubgroup (baseSpec k)) (fun i => ιN (v i)) ↔
      IsZariskiClosedTupleOrbit (affinePoints (A := B) (D := A ⧸ Rₙ) π).range
        (fun i => affinePoints (A := B) (D := A ⧸ Rₙ) π (v i)) := by
  have := isReduced_of_isReductive hK
  obtain ⟨hi,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) K (identityComponentIdeal k (A ⧸ K))
  have : IsDomain (A ⧸ I₀) := isDomain_of_bialgEquiv e
  have he : (Kₛ).identityComponent k A = ClosedSubgroupScheme.ofHopfIdeal k A I₀ := by
    have same (J : Ideal A) [J.IsHopfIdeal k] (hj : J = I₀) :
        ClosedSubgroupScheme.ofHopfIdeal k A J = ClosedSubgroupScheme.ofHopfIdeal k A I₀ := by
      subst J
      rfl
    exact same _ (component_ideal K)
  obtain ⟨hq,ht⟩ := comparison hG K hK π hs hk
  refine (remark_2_2 (A := A) (B := B) (D := A ⧸ Rₙ) (K := Kₛ) (mkH Rₙ) π hG hK Ideal.Quotient.mk_surjective
    ?_ ?_ (transport_surjective π hs) hq).mp ht n hn v
  · rw [he]
    exact transport_normaliser I₀
  · rw [he]
    exact transport_kernel I₀ π hk

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
