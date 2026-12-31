import AlgGroups.Structure.Classical.Isometries
import Papers.OnRelativeCompleteReducibility.Classical.Groups

/-! # The classical cocharacter family and the module criterion -/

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
local notation:max "ev" Z:max => Spec.mapMulEquiv (R := k) (S := Z) (T := k)
local notation "L" => GLHopf k (Fin d)

variable (D : ClassicalForm k W) (e : W ≃ₗ[k] (Fin d → k))

lemma cochar_factors {S : Subgroup (W ≃ₗ[k] W)} {c : Cocharacter k (Spec[k] L)}
    (h : ∀ t, coord e (cocharEval c t) ∈ S) :
    CocharFactorsThrough (closureIdentityIdeal (points e S)) c := by
  have hv : CocharFactorsThrough (vanishingIdeal k L (points e S)) c :=
    (cocharFactorsThrough_iff_eval_of_infinite _ _).mpr fun t a ha =>
      (mem_vanishingIdeal_iff _ _ _ _).mp ha _ (h t)
  exact fun x hx => «GL».cochar_mem_identity_quotient _ hv x hx

omit [IsAlgClosed k] in
lemma isometry_coord (g : Pt L) :
    (pullback D e.symm).Isometry («GL».act ((ev L) g)) ↔ coord e g ∈ isometries D := by
  change _ ↔ Preserves D (coord e g).toLinearMap
  simp only [ClassicalForm.Isometry, Preserves, LinearEquiv.coe_toLinearMap,
    e.surjective.forall, act_coord, pullback_B, pullback_Q, e.symm_apply_apply]

theorem classical_actions :
    «GL».ClassicalActions (pullback D e.symm)
      (ClosedSubgroupScheme.ofHopfIdeal k L (classicalIdeal D e)) := by
  apply «GL».classicalActions_of_iff
  intro c
  constructor
  · intro h t
    apply (isometry_coord D e _).mpr
    apply classical_le D e
    change cocharEval c t ∈ points e (classical D e)
    rw [points_classical, mem_killSubgroup_iff]
    exact (cocharFactorsThrough_iff_eval_of_infinite _ _).mp h t
  · intro h
    exact cochar_factors e fun t => (isometry_coord D e _).mp (h t)

variable (ρ : Representation k Γ W)

/-- The image of a linear group action in the matrix coordinates. -/
def imageGL : Subgroup («GL».Pt k (Fin d)) :=
  (points e (action ρ).range).map (ev L).toMonoidHom

omit [IsAlgClosed k] in
lemma mem_imageGL (a : «GL».Pt k (Fin d)) :
    a ∈ imageGL e ρ ↔ ∃ g, ∀ x, «GL».act a (e x) = e (ρ g x) := by
  constructor
  · rintro ⟨p,⟨g,hg⟩,rfl⟩
    change action ρ g = coord e p at hg
    exact ⟨g,fun x => by rw [MulEquiv.coe_toMonoidHom, act_coord, ← hg]; rfl⟩
  · rintro ⟨g,hg⟩
    obtain ⟨p,rfl⟩ := (ev L).surjective a
    refine ⟨p,⟨g,?_⟩,rfl⟩
    apply LinearEquiv.ext
    intro x
    exact e.injective ((hg x).symm.trans (act_coord e p x))

omit [IsAlgClosed k] in
lemma stable_orthogonal (hρ : ∀ g, Preserves D (ρ g)) {U : Submodule k W} (h : Stable ρ U) :
    Stable ρ (D.B.orthogonal U) := by
  intro g x hx y hy
  have he : ρ g (ρ g⁻¹ y) = y := by
    change (ρ g * ρ g⁻¹) y = y
    rw [← map_mul,mul_inv_cancel,map_one]
    rfl
  exact (congrArg (fun z => D.B z (ρ g x)) he.symm).trans
    (((hρ g).1 _ _).trans (hx _ (h _ _ hy)))

omit [IsAlgClosed k] in
lemma stable_one_iff (U : Submodule k W) :
    (∀ a ∈ imageGL e ρ, ∀ x ∈ Submodule.orderIsoMapComap e U,
      «GL».act a x ∈ Submodule.orderIsoMapComap e U) ↔ Stable ρ U := by
  constructor
  · intro h g x hx
    let a := (ev L) ((coord e).symm (action ρ g))
    have he (x : W) : «GL».act a (e x) = e (ρ g x) := by
      rw [show a = _ from rfl, act_coord, MulEquiv.apply_symm_apply, action_apply]
    have hy := h a ((mem_imageGL e ρ a).mpr ⟨g,he⟩) (e x)
      (show e x ∈ Submodule.orderIsoMapComap e U from ⟨x, hx, rfl⟩)
    rw [he, Submodule.orderIsoMapComap_apply, Submodule.mem_map_equiv, e.symm_apply_apply] at hy
    exact hy
  · rintro h a ha _ ⟨x,hx,rfl⟩
    obtain ⟨g,hg⟩ := (mem_imageGL e ρ a).mp ha
    exact ⟨_, h g x hx, (hg x).symm⟩

omit [IsAlgClosed k] in
lemma stable_pair_iff (hρ : ∀ g, Preserves D (ρ g)) (U : Submodule k W) :
    «GL».Stable (imageGL e ρ) {Submodule.orderIsoMapComap e U,
      Submodule.orderIsoMapComap e (D.B.orthogonal U)} ↔ Stable ρ U := by
  constructor
  · exact fun h => (stable_one_iff e ρ U).mp (h _ (.inl rfl))
  · rintro h _ (rfl|he)
    · exact (stable_one_iff e ρ U).mpr h
    · rw [show _ = Submodule.orderIsoMapComap e (D.B.orthogonal U) from he]
      exact (stable_one_iff e ρ _).mpr (stable_orthogonal D ρ hρ h)

theorem relative_iff_test (hρ : ∀ g, Preserves D (ρ g)) :
    IsRelativelyGCompletelyReducible k L (ClosedSubgroupScheme.ofHopfIdeal k L
      (classicalIdeal D e)) (imageGL e ρ) ↔ NullTest D ρ := by
  rw [(classical_actions D e).relativeCR_iff, «GL».NullTest, NullTest,
    (Submodule.orderIsoMapComap e).surjective.forall]
  apply forall_congr'
  intro U
  rw [null_transport, orthogonal_transport, stable_pair_iff D e ρ hρ]
  apply forall_congr'
  intro _
  apply forall_congr'
  intro _
  rw [(Submodule.orderIsoMapComap e).surjective.exists]
  simp only [null_transport, orthogonal_transport, stable_pair_iff D e ρ hρ,
    (Submodule.orderIsoMapComap e).isCompl_iff]

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal
