import AlgGroups.LinearAlgebra.Classical.OppositeActions
import ReductiveReps.Weights.BlockEmbedding
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Cocharacter

/-! # The classical Levi as a closed general linear subgroup -/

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
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)
local notation:max "ev" Z:max => Spec.mapMulEquiv (R := k) (S := Z) (T := k)
local notation "L" => GLHopf k (Fin d)

variable {A : ClassicalForm k X} {a : (W × W) ≃ₗ[k] X}
  {e : X ≃ₗ[k] (Fin d → k)}

lemma stabiliser_action {U : Submodule k X} {g : Pt (classicalRing A e)}
    (hg : (ev (classicalRing A e)) g ∈ stabiliser A e U) (x : X) (hx : x ∈ U) :
    action (natural A e) g x ∈ U := by
  have h : incl A e ((ev (classicalRing A e)) g) ∈ «GL».flagStab {Submodule.orderIsoMapComap e U} := hg
  rw [show incl A e ((ev (classicalRing A e)) g) = (ev L) (inc (classicalIdeal A e) g)
    by simp [incl]] at h
  have hy := («GL».stable_iff.mpr le_rfl) _ (Set.mem_singleton _) _ h (e x)
    (show e x ∈ Submodule.orderIsoMapComap e U from ⟨x,hx,rfl⟩)
  rw [act_coord, Submodule.orderIsoMapComap_apply, Submodule.mem_map_equiv,
    e.symm_apply_apply] at hy
  rwa [natural_action]

namespace SplitPair

open ClassicalGroups.SplitPair

open Module

variable [FiniteDimensional k W] (h : SplitPair A a) (e : X ≃ₗ[k] (Fin d → k))

lemma embedding {n : ℕ} (b : W ≃ₗ[k] (Fin n → k)) : BlockEmbedding b h.generalLinear := by
  refine ⟨?_, a.toLinearMap.comp (LinearMap.inl k W W),
    (LinearMap.fst k W W).comp a.symm.toLinearMap, ?_⟩
  · exact transport_rational a (prod_rational (coord_rational b)
      (transport_rational ((cross A a).toDual h.cross_nd).symm (coord_rational b).dual))
  · intro g x
    simp [generalLinear_left]

lemma generalLinear_le : h.generalLinear.range ≤ classical A e := by
  let b := (Module.finBasis k W).equivFun
  have hr := (embedding h b).rational
  have he : ∀ g, action (linear (h.generalLinear.comp (coord b).toMonoidHom)) g ∈ isometries A := by
    intro g
    rw [action_linear]
    exact h.generalLinear_isometry _
  have hle := rational_le_component e hr he
  rw [action_linear] at hle
  rintro _ ⟨f,rfl⟩
  obtain ⟨g,rfl⟩ := (coord b).surjective f
  exact hle ⟨g,rfl⟩

omit [IsAlgClosed k] in
lemma first_block {f : X ≃ₗ[k] X} (hf : ∀ x, f (a (x,0)) ∈ plus a) :
    ∃ g : W ≃ₗ[k] W, ∀ x, f (a (x,0)) = a (g x,0) := by
  let r := (LinearMap.fst k W W).comp
    (a.symm.toLinearMap.comp (f.toLinearMap.comp (a.toLinearMap.comp (LinearMap.inl k W W))))
  have hr (x : W) : f (a (x,0)) = a (r x,0) := by
    have he : a (a.symm (f (a (x,0)))) ∈ plus a := by rw [a.apply_symm_apply]; exact hf x
    have hy : (a.symm (f (a (x,0)))).2 = 0 := mem_plus.mp he
    apply a.symm.injective
    rw [a.symm_apply_apply]
    exact Prod.ext rfl hy
  have hi : Function.Injective r := by
    intro x y he
    have he' := (hr x).trans ((congrArg (fun u => a (u,0)) he).trans (hr y).symm)
    have hh : (x,(0:W)) = (y,0) := a.injective (f.injective he')
    exact congrArg Prod.fst hh
  exact ⟨LinearEquiv.ofBijective r ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩,hr⟩

variable {e : X ≃ₗ[k] (Fin d → k)} {c : Cocharacter k (Spec[k] (classicalRing A e))}

theorem generalLinear_levi (hc : Scaling A a e c) :
    dynamicLevi k (classicalRing A e) c = inside A e h.generalLinear.range := by
  rw [hc.levi]
  apply le_antisymm
  · intro x hx
    obtain ⟨g,rfl⟩ := (ev (classicalRing A e)).surjective x
    have hl := fun y : W => stabiliser_action hx.1 (a (y,0)) (mem_plus.mpr rfl)
    have hr := fun y : W => stabiliser_action hx.2 (a (0,y)) (mem_minus.mpr rfl)
    obtain ⟨u,hu⟩ := first_block hl
    have he := h.eq_generalLinear (f := action (natural A e) g) (natural_preserves A e g) hu hr
    rw [natural_action] at he
    exact ⟨g,⟨u,he.symm⟩,rfl⟩
  · have he : (action (linear h.generalLinear)).range ≤ classical A e :=
      by rw [action_linear]; exact generalLinear_le h e
    rw [← action_linear h.generalLinear, le_inf_iff, stabiliser_iff A e he, stabiliser_iff A e he]
    constructor
    · intro g x hx
      obtain ⟨z,rfl⟩ := a.surjective x
      rw [linear_apply, generalLinear_apply, mem_plus, mem_plus.mp hx, map_zero]
    · intro g x hx
      obtain ⟨z,rfl⟩ := a.surjective x
      rw [linear_apply, generalLinear_apply, mem_minus, mem_minus.mp hx, map_zero]

end SplitPair

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal
