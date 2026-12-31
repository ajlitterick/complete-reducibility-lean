import AlgGroups.Structure.Rationality.ScalarQuotient
import AlgGroups.Structure.Subgroups.ClosedImages
import CompleteReducibility.LinearlyReductiveSubgroupCR
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Connected

/-! # Relative complete reducibility for linear actions in a classical group -/

open AlgebraicGeometry
open LinearMap Submodule
universe u v w t

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal

open ClassicalGroups

noncomputable section

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]
  {X : Type w} [AddCommGroup X] [Module k X] {Γ : Type t} [Group Γ]

open CategoryTheory WithConv
open scoped MonoidalCategory MonObj

variable [IsAlgClosed k] {d : ℕ}

local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)
local notation "L" => GLHopf k (Fin d)

open Subgroup

variable (D : ClassicalForm k W) (e : W ≃ₗ[k] (Fin d → k))
local notation "I" => classicalIdeal D e
local notation "R" => classicalRing D e

/-- The Hopf ideal in the *classical* group corresponding to the
acting subgroup. -/
abbrev actorIdeal (X : Subgroup (W ≃ₗ[k] W)) :=
  vanishingIdeal k R ((points e X).comap (inc I))

abbrev Relative (X H : Subgroup (W ≃ₗ[k] W)) :=
  IsRelativelyGCompletelyReducible k R
    (ClosedSubgroupScheme.ofHopfIdeal k R (actorIdeal D e X)) (inside D e H)

/-- Compute in GL by the same unipotent conjugacy test. -/
lemma relative_iff (hr : ClassicalReductive D e) {X H : Subgroup (W ≃ₗ[k] W)}
    (hc : IsZariskiClosedPoints (points e X)) (hx : X ≤ classical D e) (hh : H ≤ classical D e) :
    Relative D e X H ↔ ConjugacyTest (points e X) (points e H) := by
  have hx' : points e X ≤ V I := (show points e X ≤ points e (classical D e) from
    fun _ h => hx h).trans (points_classical D e).le
  have hh' : points e H ≤ V I := (show points e H ≤ points e (classical D e) from
    fun _ h => hh h).trans (points_classical D e).le
  rw [Relative, inside, actor_test hr, killSubgroup_vanishingIdeal_eq
    (hc.comap_morphism (mkH I)), ← restrict_test I _ hx', Subgroup.map_comap_eq,
    inc_range, inf_eq_right.mpr hh']

lemma relative_iff_natural (H : Subgroup (W ≃ₗ[k] W)) (h : H ≤ isometries D) :
    ConjugacyTest (points e (classical D e)) (points e H) ↔ NullTest D (linear H.subtype) := by
  have hG : IsReductive k (Spec[k] L) := isReductive_GLScheme k (Fin d)
  rw [points_classical, ← actor_test hG]
  have hr := relative_iff_test D e (linear H.subtype) fun g => h g.property
  rwa [imageGL,action_linear,Subgroup.range_subtype] at hr

section
variable {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]

lemma test_embedding (f : B →ₐc[k] A) (hf : Function.Surjective f)
    {X H : Subgroup (Pt A)} :
    ConjugacyTest (X.map (pull f)) (H.map (pull f)) ↔ ConjugacyTest X H := by
  constructor
  · intro h c hc hp
    obtain ⟨v,hv,⟨u,hu,rfl⟩,hl⟩ := h (cocharPush f c)
      (fun t => ⟨_,hc t,(push_eval _ _ _).symm⟩) (by
        rintro _ ⟨a,ha,rfl⟩
        exact kPointsPullHom_mem_parSubgroup_cocharPush _ _ (hp ha))
    refine ⟨u,(kPointsPullHom_mem_uniSubgroup_cocharPush_iff hf c u).mp hv,hu,?_⟩
    intro g hg
    rw [← kPointsPullHom_mem_leviSubgroup_cocharPush_iff f hf, map_mul,map_mul,map_inv]
    exact hl _ ⟨g,hg,rfl⟩
  · intro h c hc hp
    have hk : CocharFactorsThrough (RingHom.ker f.toAlgHom.toRingHom) c := by
      apply (cocharFactorsThrough_iff_forall_cocharEval _ _).mpr
      intro t b hb
      obtain ⟨x,_,hx⟩ := hc t
      rw [← hx]
      change x.ofConv (f b) = 0
      rw [show f b = 0 from hb,map_zero]
    obtain ⟨a,rfl⟩ := exists_cocharPush_of_ker f hf rfl hk
    have hi : Function.Injective (pull f) := by
      intro x y h
      apply WithConv.ofConv_injective
      apply AlgHom.ext
      intro z
      obtain ⟨b,rfl⟩ := hf z
      exact congrArg (fun p : Pt B => p.ofConv b) h
    obtain ⟨u,hu,hi',hl⟩ := h a (fun t => by
      obtain ⟨x,hx,he⟩ := hc t
      rw [push_eval] at he
      exact hi he ▸ hx) (fun x hx => (kPointsPullHom_mem_parSubgroup_cocharPush_iff f hf a x).mp
        (hp ⟨x,hx,rfl⟩))
    refine ⟨pull f u,kPointsPullHom_mem_uniSubgroup_cocharPush _ _ hu,⟨u,hi',rfl⟩,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    rw [← map_inv,← map_mul,← map_mul]
    exact kPointsPullHom_mem_leviSubgroup_cocharPush _ a (hl x hx)
end

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal
