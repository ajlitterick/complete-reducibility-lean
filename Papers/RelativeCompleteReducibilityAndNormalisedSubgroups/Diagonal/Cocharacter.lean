import AlgGroups.LinearAlgebra.Classical.OppositePairing
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Unique

/-! # Cocharacters with opposite maximal isotropic weight spaces -/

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

local notation "L" => GLHopf k (Fin d)

namespace SplitPair

open ClassicalGroups.SplitPair

variable {A : ClassicalForm k X} {a : (W × W) ≃ₗ[k] X} (h : SplitPair A a)
  (e : X ≃ₗ[k] (Fin d → k))

local notation "I" => classicalIdeal A e
local notation "J" => pullback A e.symm
local notation "M" => Submodule.orderIsoMapComap e

/-- The scaling cocharacter and its parabolic and Levi in the ambient group. -/
structure Scaling (A : ClassicalForm k X) (a : (W × W) ≃ₗ[k] X) (e : X ≃ₗ[k] (Fin d → k))
    (c : Cocharacter k (Spec[k] (classicalRing A e))) : Prop where
  scales : ∀ t, action (natural A e) (cocharEval c t) = torus a t
  parabolic : dynamicParabolic k (classicalRing A e) c = stabiliser A e (plus a)
  levi : dynamicLevi k (classicalRing A e) c = stabiliser A e (plus a) ⊓ stabiliser A e (minus a)

omit [IsAlgClosed k] in
private lemma eval_torus {c : Cocharacter k (Spec[k] L)}
    (hs : «GL».ScalesPair J (M (plus a)) (M (minus a)) c) (t : kˣ) :
    coord e (cocharEval c t) = torus a t := by
  apply LinearEquiv.ext
  intro x
  obtain ⟨z,rfl⟩ := a.surjective x
  apply e.injective
  rw [← act_coord, torus_apply, decomposition a z, map_add, map_add]
  have hl := (hs t).1 _ (show e (a (z.1,0)) ∈ M (plus a) from
    ⟨_,mem_plus.mpr rfl,rfl⟩)
  have hr := (hs t).2.1 _ (show e (a (0,z.2)) ∈ M (minus a) from
    ⟨_,mem_minus.mpr rfl,rfl⟩)
  rw [«GL».atUnit] at hl hr
  rw [hl, hr, ← map_smul e, ← map_smul e, ← map_add, ← map_smul a, ← map_smul a, ← map_add]
  simp

private lemma parabolic_flag {U Z : Submodule k X} {c : Cocharacter k (Spec[k] L)}
    (hp : (J).Paired (M U) (M Z)) (hs : «GL».ScalesPair J (M U) (M Z) c)
    (hn : U ≠ ⊥) (ho : A.B.orthogonal U = U) :
    dynamicParabolic k L c = «GL».flagStab {M U} := by
  have he := «GL».flagStab_steps (show IsRParabolic k L (dynamicParabolic k L c) from ⟨c,rfl⟩)
  have hu : M U ≠ ⊥ := fun hh => hn ((Submodule.orderIsoMapComap e).injective (by simpa using hh))
  rw [hs.steps hp hu, orthogonal_transport, ho, Set.insert_eq_of_mem (Set.mem_singleton _)] at he
  exact he.symm

include h

omit [IsAlgClosed k] in
private lemma paired : (J).Paired (M (plus a)) (M (minus a)) := by
  refine ⟨null_transport.mpr h.null_plus, null_transport.mpr h.null_minus, ?_, ?_⟩
  · rw [orthogonal_transport, h.orthogonal_minus]
    exact (Submodule.orderIsoMapComap e).isCompl_iff.mp (compl a)
  · rw [orthogonal_transport, h.orthogonal_plus]
    exact (Submodule.orderIsoMapComap e).isCompl_iff.mp (compl a).symm

theorem exists_scaling [Nontrivial W] : ∃ c, Scaling A a e c := by
  obtain ⟨c,hs⟩ := «GL».exists_scale_cocharacter (paired h e)
  have hc : CocharFactorsThrough I c := by
    apply cochar_factors e (S := isometries A)
    intro t
    rw [eval_torus e hs]
    exact h.torus_mem t
  have hn : minus a ≠ ⊥ := by
    intro hh
    apply h.null_plus.orthogonal_ne_top (plus_ne_bot a)
    rw [h.orthogonal_plus]
    simpa [hh] using (compl a).sup_eq_top
  have hp := parabolic_flag e (paired h e) hs (plus_ne_bot a) h.orthogonal_plus
  have hz := parabolic_flag e (paired h e).symm hs.neg hn h.orthogonal_minus
  refine ⟨cocharRestrict I c hc, ?_, ?_, ?_⟩
  · intro t
    rw [natural_action, kPointsPullHom_cocharEval_cocharRestrict, eval_torus e hs]
  · rw [parabolic_eq, restrict_push, hp]
    rfl
  · rw [levi_eq, restrict_push, ← dynamicParabolic_inter_neg, hp, hz]
    rfl

end SplitPair

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal
