import AlgGroups.Structure.Disconnected.RootDatum
import AlgGroups.Structure.Radical.Commuting
import AlgGroups.Structure.Lie.Separability.IdentityComponent
import AlgGroups.Structure.Morphisms.SubgroupTransport
import AlgGroups.Structure.Subgroups.ReducedNormaliser
import ReductiveReps.Lie.LeviConjugator
import CompleteReducibility.Relative.Actors

/-! # Theorem 4.3(2), the converse without a component restriction

Semisimplicity of the Lie algebra implies relative complete reducibility
under the printed strict bound. The conjugator is obtained directly in
the contracting subgroup of K°. No rank bound is required.
-/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" R:max => killSubgroup (k := k) R
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" j:max => kPointsPullHom (k := k) j
local notation:max "ev" Q:max => Spec.mapMulEquiv (R := k) (S := Q) (T := k)
variable (K : Ideal A) [K.IsHopfIdeal k] [_root_.IsReduced (A ⧸ K)]

local notation "Kₛ" => ClosedSubgroupScheme.ofHopfIdeal k A K
local notation "X" => ClosedSubgroupScheme.pointsSubgroup
  (ClosedSubgroupScheme.identityComponent k A Kₛ) (baseSpec k)
local notation "D₀" => identityComponentIdeal k (A ⧸ K)
local notation "U" => ((A ⧸ K) ⧸ D₀)
local notation "I₀" => Ideal.comap (Ideal.Quotient.mk K) D₀
local notation "j₀" => BialgHom.comp (mkH D₀) (mkH K)

private theorem component_differential :
    LinearMap.range (PointDerivation.map j₀) = pointDerivationKill (k := k) K := by
  have he : PointDerivation.map j₀ =
      (subgroupLieMap k K).comp (subgroupLieMap k D₀) := by
    ext x a
    rfl
  rw [he,LinearMap.range_comp,LinearMap.range_eq_top.mpr
    (bijective_subgroupLieMap_identityComponentIdeal k (A ⧸ K)).surjective,
    Submodule.map_top,range_subgroupLieMap]

omit [_root_.IsReduced (A ⧸ K)] in
private theorem component_lift (c : Cocharacter k (Spec[k] A)) (hc : ∀ t, cocharEval c t ∈ V K) :
    ∃ d : Cocharacter k (Spec[k] U), cocharPush j₀ d = c := by
  have hg : CocharFactorsThrough K c := (cocharFactorsThrough_iff_forall_cocharEval _ _).mpr
    fun t => (mem_killSubgroup_iff _ _).mp (hc t)
  let e := cocharRestrict K c hg
  have he := cocharFactorsThrough_identityComponentIdeal' (k := k) (A := A ⧸ K) e
  refine ⟨cocharRestrict D₀ e he,cochar_ext_eval fun t => ?_⟩
  rw [push_eval,kPointsPullHom_comp,MonoidHom.comp_apply,
    kPointsPullHom_cocharEval_cocharRestrict,kPointsPullHom_cocharEval_cocharRestrict]

variable (hG : IsReductive k (Spec[k] A)) (hK : IsReductive k (Spec[k] (A ⧸ K)))
    (H : ClosedSubgroupScheme (Spec[k] A)) (p : ℕ) [CharP k p]
local notation "red" => isReductive_quotient_identityComponentIdeal hK
local notation "Hₛ" => ClosedSubgroupScheme.pointsSubgroup H (baseSpec k)
local notation "Hₚ" => Subgroup.comap (MulEquiv.toMonoidHom (ev A)) Hₛ
local notation "Rₙ" => vanishingIdeal k A (normaliserPoints k I₀)

include hG hK in
set_option maxHeartbeats 500000 in
/-- The converse of Theorem 4.3(2) in positive characteristic. -/
theorem theorem_4_3_2_reverse (hn : Hₛ ≤ normalizer X)
    (T : Ideal U) [T.IsHopfIdeal k] [IsDomain (U ⧸ T)] (hT : IsMaxTorusIdeal k U T)
    (b : (reductiveRootDatum T red hT).Base) (hp : AboveTwiceCoxeter T red hT b p)
    (hs : IsSemisimpleAd K Hₚ) : IsRelativelyGCompletelyReducible k A Kₛ Hₛ := by
  have := isReduced_of_isReductive hG
  obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) K D₀
  have : IsDomain (A ⧸ I₀) := isDomain_of_bialgEquiv e
  have hf : Function.Surjective (j₀) :=
    Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  have hX : (pull j₀).range = V I₀ := by
    rw [kPointsPullHom_comp,MonoidHom.range_comp,inc_range,comap_points]
  have hn' : Hₚ ≤ normaliserPoints k I₀ := by
    intro x hx
    obtain ⟨a,ha⟩ := normaliser_embedding K hK H hn (mem_comap.mp hx)
    obtain ⟨y,rfl⟩ := (ev (A ⧸ Rₙ)).surjective a
    rw [affinePoints_apply] at ha
    have hy : pull (mkH Rₙ) y = x := (ev A).injective ha
    exact (reduced_normaliser I₀).2.le ((inc_range Rₙ).le ⟨y,hy⟩)
  have ha : AdStable Hₚ (pointDerivationKill (k := k) K) := by
    rw [← lie_component K]
    exact stable_of_normalises I₀ _ hn'
  have hh : Subgroup.map (MulEquiv.toMonoidHom (ev A)) Hₚ = Hₛ :=
    Subgroup.map_comap_eq_self_of_surjective (show Function.Surjective
      (MulEquiv.toMonoidHom (ev A)) from Spec.mapMulEquiv.surjective) Hₛ
  rw [← hh,actor_test hG]
  intro c hc hpar
  obtain ⟨d,rfl⟩ := component_lift K c hc
  obtain ⟨u,hu,hU,hl⟩ := LieCorrection.levi_conjugator j₀ hf
    (by rw [hX]; exact isZariskiClosedPoints_killSubgroup _) K (component_differential K) Hₚ
    (by rw [hX,← normaliser_points_eq]; exact hn') ha hs T red hT b p hp d hpar
  refine ⟨u,hu,?_,hl⟩
  obtain ⟨v,rfl⟩ := hU
  rw [kPointsPullHom_comp,MonoidHom.comp_apply]
  exact (inc_range K).le ⟨_,rfl⟩

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
