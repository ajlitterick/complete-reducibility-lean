import ReductiveReps.Lie.BasisDestabilisation
import CompleteReducibility.Lie.AdjointClosedOrbit
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Applications.Reductivity

/-!
# Passing from a subgroup to its Lie algebra

Theorem 6.4 uses the relative optimal parabolic directly. This avoids
assuming that a quotient map stays separable on restriction to H.
Corollary 6.3 then uses the argument of Corollary 4.1 for the reduced normaliser.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups
open VectorOrbit

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "inc" I:max => kPointsPullHom (k := k) (mkH I)
local notation:max "Lie" I:max => pointDerivationKill (k := k) I

section Connected

variable (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)]
  (H : Ideal A) [H.IsHopfIdeal k] [_root_.IsReduced (A ⧸ H)]

omit [IsAlgClosed k] [Algebra.FiniteType k A] [_root_.IsReduced (A ⧸ H)] in
private theorem stabilises_lie (g : Pt A) (hg : g ∈ V H)
    (x : PointDerivation k A) (hx : x ∈ Lie H) : AdRep k A g x ∈ Lie H := by
  obtain ⟨a,rfl⟩ := (inc_range (k := k) H).ge hg
  rw [← range_subgroupLieMap] at hx ⊢
  obtain ⟨y,rfl⟩ := hx
  exact ⟨Ad a y,PointDerivation.map_Ad (mkH H) a y⟩

private theorem lie_test_of_group (hG : IsReductive k (Spec[k] A))
    (hJ : IsReductive k (Spec[k] (A ⧸ J))) (hn : V H ≤ normaliserPoints k J)
    (h : ConjugacyTest (V J) (V H)) :
    LieConjTest (V J) (Lie H : Set (PointDerivation k A)) := by
  have := isReduced_of_isReductive hG
  let Y := Lie H
  let I := Fin (Module.finrank k Y)
  let e := Module.finBasis k Y
  let v : I → PointDerivation k A := fun i => e i
  let ρ := (adjoint k A I).comp (inc J)
  have hc : Correctable ρ v := by
    by_contra hd
    obtain ⟨c,hp,hl⟩ := destabilising_basis e J (V H) hG hJ hn (stabilises_lie H) hd
    obtain ⟨u,hu,hj,hL⟩ := h (cocharPush (mkH J) c)
      (fun t => by rw [push_eval]; exact (inc_range J).le ⟨_,rfl⟩) hp
    obtain ⟨q,rfl⟩ := (inc_range J).ge hj
    obtain ⟨hf,he⟩ := restrict_after_inclusion J c
    rw [uni_inc_iff J _ hf,he] at hu
    have hup := (mem_parSubgroup_iff k k c q).mpr ((mem_uniSubgroup_iff k k c q).mp hu).1
    have hle : dynamicLeviIdeal k A (cocharPush (mkH J) (cocharConj q c)) ≤ H := by
      apply le_of_forall_killsIdeal (k := k)
      intro x hx
      rw [killsIdeal_levi_iff,cocharPush,map_cocharConj,mem_leviSubgroup_conj_iff]
      exact hL x ((mem_killSubgroup_iff _ _).mpr hx)
    exact hl q hup fun i => pointDerivationKill_anti hle (e i).2
  have ht := (correctable_iff_conj J v).mp hc
  intro c hc' hp
  obtain ⟨u,hu,hj,hl⟩ := ht c hc' (by
    rintro _ ⟨i,rfl⟩
    exact hp _ (e i).2)
  refine ⟨u,hu,hj,fun x hx => ?_⟩
  let L := Lie (dynamicLeviIdeal k A (cocharConj u c))
  let z : Y := ⟨x,hx⟩
  change Y.subtype z ∈ L
  rw [← e.sum_repr z,map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  exact L.smul_mem _ (hl _ ⟨i,rfl⟩)

end Connected

variable (hG : IsReductive k (Spec[k] A)) (K : Ideal A) [K.IsHopfIdeal k]
  (hK : IsReductive k (Spec[k] (A ⧸ K)))
local notation "Kₛ" => ClosedSubgroupScheme.ofHopfIdeal k A K
local notation "D₀" => identityComponentIdeal k (A ⧸ K)
local notation "I₀" => Ideal.comap (Ideal.Quotient.mk K) D₀
local notation "Rₙ" => vanishingIdeal k A (normaliserPoints k I₀)
local notation "R꜀" => vanishingIdeal k A (centraliserPoints k I₀)
include hG hK

/-- Journal Theorem 6.4, with H a closed algebraic subgroup normalising K°. -/
theorem theorem_6_4 (H : Ideal A) [H.IsHopfIdeal k] [_root_.IsReduced (A ⧸ H)]
    (hn : V H ≤ normaliserPoints k I₀)
    (h : IsRelativelyGCompletelyReducible k A Kₛ ((V H).map
      (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) :
    LieCR (V K) (Lie H : Set (PointDerivation k A)) := by
  have := isReduced_of_isReductive hK
  obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) K D₀
  have : IsDomain (A ⧸ I₀) := isDomain_of_bialgEquiv e
  have hI := isReductive_of_bialgEquiv e (isReductive_quotient_identityComponentIdeal hK)
  rw [lieCR_iff_conj_actor hG,← comap_points K D₀]
  apply lie_test_of_group I₀ H hG hI hn
  exact (actor_test hG I₀ _).mp ((component_actor K _).mp h)

/-- Journal Corollary 6.3. Here 𝔫 and 𝔠 denote the Lie algebras of
the reduced normaliser and centraliser, as in the notation of Section 6. -/
theorem corollary_6_3 :
    LieCR (V K) (Lie Rₙ : Set (PointDerivation k A)) ∧
      LieCR (V K) (Lie R꜀ : Set (PointDerivation k A)) := by
  have := isReduced_of_isReductive hK
  obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) K D₀
  have : IsDomain (A ⧸ I₀) := isDomain_of_bialgEquiv e
  constructor
  · apply theorem_6_4 hG K hK Rₙ (reduced_normaliser I₀).2.le
    obtain ⟨Q,_,_,_,_,π,hs,hk⟩ := normaliser_quotient (k := k) I₀
    have h := (comparison_points hG K hK π hs hk).2 ⊤
    rw [Subgroup.map_top,inc_range,Subgroup.map_top,MonoidHom.range_eq_top.mpr hs,
      Subgroup.map_top,MonoidHom.range_eq_top.mpr
        (show Function.Surjective (Spec.mapMulEquiv (R := k) (S := Q) (T := k)).toMonoidHom from
          Spec.mapMulEquiv.surjective)] at h
    exact h.mpr (isGCompletelyReducible_top k Q)
  · rw [lieCR_iff_conj_actor hG,← comap_points K D₀]
    intro c hc _
    have hle : dynamicLeviIdeal k A c ≤ R꜀ := by
      intro a ha x hx
      apply (killsIdeal_levi_iff k _).mpr _ a ha
      exact (mem_leviSubgroup_iff_commute c x).mpr fun t =>
        ((central_iff I₀ _).mp hx _ (hc t)).eq.symm
    exact ⟨1,one_mem _,one_mem _,fun _ hx => by
      rw [cocharConj_one]
      exact pointDerivationKill_anti hle hx⟩

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
