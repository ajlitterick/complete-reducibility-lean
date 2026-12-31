import AlgGroups.Foundations.Morphisms.ClosureAdjunction
import AlgGroups.Structure.Morphisms.NormaliserPoints
import AlgGroups.Structure.Subgroups.ClosedImages

/-! # Transport of closed subgroups of an affine normaliser -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme

variable {k A B : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]

local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)
local notation:max "ev" D:max => Spec.mapMulEquiv (R := k) (S := D) (T := k)

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
private theorem closed_scheme_points (H : ClosedSubgroupScheme (Spec[k] A)) :
    IsZariskiClosedPoints ((H.pointsSubgroup (baseSpec k)).comap (ev A).toMonoidHom) := by
  intro x hx
  apply ClosedSubgroupScheme.pointsSubgroup_mono
    (show zariskiClosurePoints k A (H.pointsSubgroup (baseSpec k)) ≤ H from
      zariskiClosurePoints_le_iff.mpr le_rfl)
  exact (mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal _ _).mpr hx

variable (K : Ideal A) [K.IsHopfIdeal k] (hK : IsReductive k (Spec[k] (A ⧸ K)))
local notation "Kₛ" => ClosedSubgroupScheme.ofHopfIdeal k A K
local notation "X" => ClosedSubgroupScheme.pointsSubgroup
  (ClosedSubgroupScheme.identityComponent k A Kₛ) (baseSpec k)
local notation "I₀" => Ideal.comap (Ideal.Quotient.mk K) (identityComponentIdeal k (A ⧸ K))
local notation "Rₙ" => vanishingIdeal k A (normaliserPoints k I₀)
local notation "ιN" => affinePoints (k := k) (A := A) (D := A ⧸ Rₙ) (mkH Rₙ)
variable (H : ClosedSubgroupScheme (Spec[k] A))
local notation "Hₛ" => ClosedSubgroupScheme.pointsSubgroup H (baseSpec k)
local notation "Hₚ" => Subgroup.comap (MulEquiv.toMonoidHom (ev A)) Hₛ

include hK

theorem normaliser_embedding (hn : Hₛ ≤ normalizer X) :
    Hₛ ≤ (ιN).range := by
  have := isReduced_of_isReductive hK
  obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) K (identityComponentIdeal k (A ⧸ K))
  have : IsDomain (A ⧸ I₀) := isDomain_of_bialgEquiv e
  have he : (Kₛ).identityComponent k A = ClosedSubgroupScheme.ofHopfIdeal k A I₀ := by
    have same (J : Ideal A) [J.IsHopfIdeal k] (hj : J = I₀) :
        ClosedSubgroupScheme.ofHopfIdeal k A J = ClosedSubgroupScheme.ofHopfIdeal k A I₀ := by
      subst J
      rfl
    exact same _ (component_ideal K)
  rw [transport_normaliser I₀,← he]
  exact hn

omit hK in
set_option maxHeartbeats 500000 in
theorem lie_subgroup_transport (R : Ideal A) [R.IsHopfIdeal k]
    (hn : Hₛ ≤ (affinePoints (k := k) (A := A) (D := A ⧸ R) (mkH R)).range)
    (π : B →ₐc[k] (A ⧸ R)) :
    let i := affinePoints (k := k) (A := A) (D := A ⧸ R) (mkH R)
    let p := affinePoints (k := k) (A := B) (D := A ⧸ R) π
    let Y := (((Hₛ).comap i).map p).comap (ev B).toMonoidHom
    ∃ S : Subgroup (Pt (A ⧸ R)), S.map (inc R) = Hₚ ∧ S.map (pull π) = Y ∧
      IsZariskiClosedPoints Y := by
  intro i p Y
  let S := ((Hₛ).comap i).comap (ev (A ⧸ R)).toMonoidHom
  have hS : IsZariskiClosedPoints S := by
    have he : S = (Hₚ).comap (inc R) := by
      ext x
      change i (ev (A ⧸ R) x) ∈ Hₛ ↔ ev A (inc R x) ∈ Hₛ
      rw [affinePoints_apply]
    rw [he]
    exact (closed_scheme_points H).comap_morphism (mkH R)
  have he : S.map (pull π) = Y := by
    unfold Y p
    rw [← transport_image,Subgroup.comap_map_eq_self_of_injective
      (show Function.Injective (ev B).toMonoidHom from Spec.mapMulEquiv.injective)]
  refine ⟨S,?_,he,he ▸ IsZariskiClosedPoints.map_morphism hS π⟩
  have h := transport_image (mkH R) ((Hₛ).comap i)
  rw [Subgroup.map_comap_eq_self hn] at h
  rw [← h,Subgroup.comap_map_eq_self_of_injective
    (show Function.Injective (ev A).toMonoidHom from Spec.mapMulEquiv.injective)]

end AlgebraicGeometry.GroupScheme
