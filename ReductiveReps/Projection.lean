/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import Mathlib.RepresentationTheory.Semisimple
import Mathlib.LinearAlgebra.Projection

/-!
# Semisimple representations and equivariant projections

A representation is semisimple iff every invariant subspace is the image of an equivariant projection.

* `Representation.IsSemisimpleRepresentation.exists_projection`
* `Representation.isSemisimpleRepresentation_of_exists_projection`
-/

namespace Representation

variable {k G V : Type*} [Monoid G] [Field k] [AddCommGroup V] [Module k V] {ρ : Representation k G V}

/-- An invariant subspace of a semisimple representation is the image of an equivariant projection. -/
theorem IsSemisimpleRepresentation.exists_projection (h : ρ.IsSemisimpleRepresentation)
    (E : Submodule k V) (hE : ∀ g, ∀ v ∈ E, ρ g v ∈ E) :
    ∃ π : V →ₗ[k] V, (∀ v, π v ∈ E) ∧ (∀ v ∈ E, π v = v) ∧ ∀ g v, π (ρ g v) = ρ g (π v) := by
  obtain ⟨F, hF⟩ := h.exists_isCompl (⟨E, fun g v hv => hE g v hv⟩ : Subrepresentation ρ)
  have hc : IsCompl E F.toSubmodule := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    exact ⟨congrArg Subrepresentation.toSubmodule hF.inf_eq_bot,
      congrArg Subrepresentation.toSubmodule hF.sup_eq_top⟩
  have h1 : ∀ x ∈ E, E.projection F.toSubmodule hc x = x := fun x hx =>
    Submodule.projection_apply_left hc ⟨x, hx⟩
  have h2 : ∀ y ∈ F.toSubmodule, E.projection F.toSubmodule hc y = 0 :=
    fun y hy => (Submodule.projection_apply_eq_zero_iff hc).2 hy
  refine ⟨E.projection F.toSubmodule hc, Submodule.projection_apply_mem hc, h1, fun g v => ?_⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top (x := v))
  rw [map_add, map_add, map_add, h1 x hx, h2 y hy, h1 _ (hE g x hx),
    h2 _ (F.apply_mem_toSubmodule g hy), add_zero, add_zero]

/-- If every invariant subspace is the image of an equivariant projection, the representation is
semisimple. -/
theorem isSemisimpleRepresentation_of_exists_projection
    (h : ∀ E : Submodule k V, (∀ g, ∀ v ∈ E, ρ g v ∈ E) →
      ∃ π : V →ₗ[k] V, (∀ v, π v ∈ E) ∧ (∀ v ∈ E, π v = v) ∧ ∀ g v, π (ρ g v) = ρ g (π v)) :
    ρ.IsSemisimpleRepresentation := by
  refine ⟨fun E => ?_⟩
  obtain ⟨π, h1, h2, h3⟩ := h E.toSubmodule fun g v hv => E.apply_mem_toSubmodule g hv
  refine ⟨⟨LinearMap.ker π, fun g v hv => ?_⟩, ?_⟩
  · rw [LinearMap.mem_ker] at hv ⊢
    rw [h3, hv, map_zero]
  · rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    constructor <;> apply Subrepresentation.toSubmodule_injective
    · refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
      have hv' : v ∈ E.toSubmodule ∧ π v = 0 := hv
      rw [← h2 v hv'.1, hv'.2]
    · refine Submodule.eq_top_iff'.2 fun v => ?_
      refine Submodule.mem_sup.2 ⟨π v, h1 v, v - π v, ?_, by abel⟩
      change π (v - π v) = 0
      rw [map_sub, h2 _ (h1 v), sub_self]

end Representation
