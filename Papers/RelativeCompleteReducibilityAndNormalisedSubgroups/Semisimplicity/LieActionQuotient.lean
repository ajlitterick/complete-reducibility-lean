import AlgGroups.Structure.Disconnected.CocharacterLifts
import AlgGroups.Structure.Lie.AdjointTuples
import AlgGroups.Structure.Morphisms.QuotientRepresentation
import AlgGroups.Structure.Subgroups.NondegenerateKernel
import ReductiveReps.Lie.NormaliserAction
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Normaliser.Supplement

/-!
# The adjoint representation of the normaliser quotient on Lie K

For nondegeneracy, lift a positive multiple of a kernel cocharacter
through the supplement M. Its image in K° acts trivially on Lie K, so
it centralises K° and dies in the quotient.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups

variable {k A B : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
  [_root_.IsReduced B]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)
local notation:max "L" I:max => pointDerivationKill (k := k) I

variable (hG : IsReductive k (Spec[k] A)) (K : Ideal A) [K.IsHopfIdeal k]
  (hK : IsReductive k (Spec[k] (A ⧸ K)))
local notation "D₀" => identityComponentIdeal k (A ⧸ K)
local notation "I₀" => Ideal.comap (Ideal.Quotient.mk K) D₀
local notation "X₀" => Subgroup.map (inc K) (V D₀)
local notation "Rₙ" => vanishingIdeal k A (normaliserPoints k I₀)
local notation "Nₐ" => A ⧸ Rₙ

include hG hK in
private theorem central_cochar_of_fixes_lie
    (c : Cocharacter k (Spec[k] A)) (hc : ∀ t, cocharEval c t ∈ X₀)
    (hf : ∀ t (x : L K), Ad (cocharEval c t) x.val = x.val) :
    ∀ t, cocharEval c t ∈ centraliserPoints k I₀ := by
  have := isReduced_of_isReductive hK
  have := isReduced_of_isReductive hG
  obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) K D₀
  have : IsDomain (A ⧸ I₀) := isDomain_of_bialgEquiv e
  rw [← comap_points K D₀] at hc
  have hle : dynamicLeviIdeal k A c ≤ I₀ := by
    apply dynamicLeviIdeal_le_of_pointDerivationKill_le _ c
      ((cocharFactorsThrough_iff_forall_cocharEval _ _).mpr fun t =>
        (mem_killSubgroup_iff _ _).mp (hc t))
    rw [lie_component K]
    intro x hx
    exact (VectorOrbit.fixed_ad_iff c x).mp (fun t => hf t ⟨x,hx⟩)
  intro t
  apply (central_iff _ _).mpr
  intro x hx
  exact (killsIdeal_dynamicLeviIdeal_iff_commute c x).mp
    (fun a ha => (mem_killSubgroup_iff _ _).mp hx a (hle ha)) t

include hG hK

set_option maxHeartbeats 500000 in
private theorem lie_action_nondegenerate
    (π : B →ₐc[k] Nₐ) (hs : Function.Surjective (pull π))
    (hk : (pull π).ker = (centraliserPoints k I₀).comap (inc Rₙ))
    (ρ : Representation k (Pt B) (L K)) (hρ : IsRational ρ)
    (he : ∀ g (x : L K), (ρ (pull π g) x).val = Ad (inc Rₙ g) x.val) :
    IsTorusIdeal k B (closureIdentityIdeal ρ.ker) := by
  obtain ⟨J,_,_,hm,_,hd,_,_,⟨m,he',hres⟩,_⟩ := lemma_3_1 hG K hK
  obtain ⟨hq,hf,hfin⟩ := hres B π hs hk
  apply nondegenerate_of_central_kernel_cochars hq _ hρ
  intro c hc t
  suffices cocharEval c t = 1 by rw [this]; exact one_mem _
  obtain ⟨n,hn,d,hd'⟩ := lift_power hm (m.comp π) hf hfin c
  let l := cocharPush (mkH J) d
  have hl (s : kˣ) : cocharEval l s ∈ X₀ := by
    rw [push_eval]
    apply commutator_le_self _
    rw [← hd]
    exact ⟨_,(mem_killSubgroup_iff _ _).mpr
      (cocharEval_kills _ _ (cocharFactorsThrough_identityComponentIdeal' _) _),rfl⟩
  have eq (s : kˣ) : cocharEval l s = inc Rₙ (pull m (cocharEval d s)) := by
    rw [push_eval,← he',kPointsPullHom_comp,MonoidHom.comp_apply]
  have eq' (s : kˣ) : cocharEval c (s^n) = pull π (pull m (cocharEval d s)) := by
    rw [← hd',push_eval,kPointsPullHom_comp,MonoidHom.comp_apply]
  have hz : ∀ s, cocharEval l s ∈ centraliserPoints k I₀ := by
    apply central_cochar_of_fixes_lie hG K hK _ hl
    intro s x
    rw [eq,← he,← eq',hc]
    rfl
  obtain ⟨s,rfl⟩ := CentreQuotient.units_pow_surj _ hn t
  rw [eq',← MonoidHom.mem_ker,hk,mem_comap,← eq]
  exact hz _

/-- The quotient representation in 4.3 (2) and the precise comparison
between semisimplicity for H and for its image. -/
theorem lie_quotient_action
    (π : B →ₐc[k] Nₐ) (hs : Function.Surjective (pull π))
    (hk : (pull π).ker = (centraliserPoints k I₀).comap (inc Rₙ))
    (hr : kerIdeal π = vanishingIdeal k Nₐ (pull π).ker) :
    ∃ ρ : Representation k (Pt B) (L K), IsRational ρ ∧
      IsTorusIdeal k B (closureIdentityIdeal ρ.ker) ∧
      (∀ g (x : L K), (ρ (pull π g) x).val = Ad (inc Rₙ g) x.val) ∧
      ∀ H : Subgroup (Pt Nₐ), IsSemisimpleAd K (H.map (inc Rₙ)) ↔
        (ρ.restrict (H.map (pull π))).IsSemisimpleRepresentation := by
  have := isReduced_of_isReductive hK
  obtain ⟨τ,hτ,hact,hker⟩ := normaliser_lie_action (k := k) K
  obtain ⟨ρ,hρ,hmap⟩ := rational_quotient π hs hr τ hτ (fun g hg =>
    hker g (mem_comap.mp (hk.le hg)))
  have he (g) (x : L K) : (ρ (pull π g) x).val = Ad (inc Rₙ g) x.val := by
    rw [hmap,hact]
  exact ⟨ρ,hρ,lie_action_nondegenerate hG K hK π hs hk ρ hρ he,he,
    fun H => semisimpleAd_iff_image K _ _ H ρ he⟩


local notation "U" => ((A ⧸ K) ⧸ D₀)

omit hG hK [Algebra.FiniteType k B] [_root_.IsReduced B] in
/-- When the quotient is only specified on points, the representation on
points still pulls back to a rational representation of K°. -/
theorem lie_point_quotient_action [_root_.IsReduced (A ⧸ K)]
    (π : B →ₐc[k] Nₐ) (hs : Function.Surjective (pull π))
    (hk : (pull π).ker = (centraliserPoints k I₀).comap (inc Rₙ)) :
    ∃ ρ : Representation k (Pt B) (L K),
      IsRational (ρ.comp (pull π) : Representation k (Pt Nₐ) (L K)) ∧
      (∀ g (x : L K), (ρ (pull π g) x).val = Ad (inc Rₙ g) x.val) := by
  obtain ⟨τ,hτ,hact,hker⟩ := normaliser_lie_action (k := k) K
  obtain ⟨ρ,hmap⟩ := point_quotient_representation (pull π) hs τ (fun g hg =>
    hker g (mem_comap.mp (hk.le hg)))
  exact ⟨ρ,(MonoidHom.ext hmap : ρ.comp (pull π) = τ).symm ▸ hτ,fun g x => by rw [hmap,hact]⟩

set_option maxHeartbeats 500000 in
/-- The natural action of K° on Lie K is nondegenerate. Every
cocharacter in its kernel centralises K°. -/
private theorem lie_actor_nondegenerate [_root_.IsReduced (A ⧸ K)]
    (ρ : Representation k (Pt U) (L K)) (hρ : IsRational ρ)
    (he : ∀ g (x : L K), (ρ g x).val = Ad (inc K (inc D₀ g)) x.val) :
    IsTorusIdeal k U (closureIdentityIdeal ρ.ker) := by
  have hU : IsReductive k (Spec[k] U) := isReductive_quotient_identityComponentIdeal hK
  refine nondegenerate_of_central_kernel_cochars (k := k) (B := U) hU ρ hρ ?_
  intro c hc t
  let l := cocharPush ((mkH D₀).comp (mkH K)) c
  have hX (x : Pt U) : inc K (inc D₀ x) ∈ X₀ :=
    ⟨_,(inc_range D₀).le ⟨x,rfl⟩,rfl⟩
  have eq (s : kˣ) : cocharEval l s = inc K (inc D₀ (cocharEval c s)) := by
    rw [push_eval,kPointsPullHom_comp,MonoidHom.comp_apply]
  have h := central_cochar_of_fixes_lie hG K hK l (fun s => by rw [eq]; exact hX _)
    (fun s x => by rw [eq,← he,hc]; rfl) t
  obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) K D₀
  have : IsDomain (A ⧸ I₀) := isDomain_of_bialgEquiv e
  rw [eq,central_iff,comap_points] at h
  apply mem_center_iff.mpr
  intro x
  apply kPointsPullHom_mk_injective D₀
  apply kPointsPullHom_mk_injective K
  rw [map_mul,map_mul,map_mul,map_mul]
  exact (h _ (hX x)).eq.symm

omit [Algebra.FiniteType k B] [_root_.IsReduced B] in
theorem lie_actor_action [_root_.IsReduced (A ⧸ K)] (π : B →ₐc[k] Nₐ)
    (i : Nₐ →ₐc[k] U) (hi : i.comp (mkH Rₙ) = (mkH D₀).comp (mkH K))
    (ρ : Representation k (Pt B) (L K))
    (hρ : IsRational (ρ.comp (pull π) : Representation k (Pt Nₐ) (L K)))
    (he : ∀ g (x : L K), (ρ (pull π g) x).val = Ad (inc Rₙ g) x.val) :
    let σ : Representation k (Pt U) (L K) := ρ.comp (pull (i.comp π))
    IsRational σ ∧ IsTorusIdeal k U (closureIdentityIdeal σ.ker) ∧
      ∀ g (x : L K), (σ g x).val = Ad (inc K (inc D₀ g)) x.val := by
  intro σ
  have ha : IsRational σ := by
    intro l x
    obtain ⟨a,ha⟩ := hρ l x
    exact ⟨i a,fun g => ha (pull i g)⟩
  have h (g : Pt U) (x : L K) : (σ g x).val = Ad (inc K (inc D₀ g)) x.val := by
    change (ρ (pull π (pull i g)) x).val = _
    rw [he,← MonoidHom.comp_apply (inc Rₙ) (pull i),← kPointsPullHom_comp,hi,kPointsPullHom_comp,
      MonoidHom.comp_apply]
  exact ⟨ha,lie_actor_nondegenerate hG K hK σ ha h,h⟩

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
