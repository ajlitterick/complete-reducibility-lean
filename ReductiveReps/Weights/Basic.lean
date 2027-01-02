/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Foundations.Hopf.Characters
import AlgGroups.Foundations.Rational.Basic

/-! # Weight spaces of representations on points

Use `mem_wt` for the pointwise test or `mem_wt_iff_forall_torusPts`
when the torus points are bundled. For a direct sum decomposition of
a rational representation, import `ReductiveReps.Weights`.
-/

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {V : Type*} [AddCommGroup V] [Module k V]

variable (I : Ideal A) [I.IsHopfIdeal k]

/-- The weight space of `μ` in `ρ`. -/
def wt (ρ : Representation k (WithConv (A →ₐ[k] k)) V) (μ : CharLattice k I) : Submodule k V where
  carrier := {v | ∀ (t : WithConv (A →ₐ[k] k)) (ht : ∀ a ∈ I, t.ofConv a = 0), ρ t v = torusPtChar I t ht (Multiplicative.ofAdd μ) • v}
  zero_mem' := fun t ht => by simp
  add_mem' := fun hv hw t ht => by rw [map_add, hv t ht, hw t ht, smul_add]
  smul_mem' := fun c v hv t ht => by rw [map_smul, hv t ht, smul_comm]

variable {I}

theorem mem_wt {ρ : Representation k (WithConv (A →ₐ[k] k)) V} {μ : CharLattice k I} {v : V} : v ∈ wt I ρ μ ↔
    ∀ (t : WithConv (A →ₐ[k] k)) (ht : ∀ a ∈ I, t.ofConv a = 0), ρ t v = torusPtChar I t ht (Multiplicative.ofAdd μ) • v := Iff.rfl

/-- Test the weight-space condition on bundled points instead of supplying
an algebra map and a separate proof that it kills the torus ideal. -/
theorem mem_wt_iff_forall_torusPts {ρ : Representation k (GPoints k A) V}
    {χ : CharLattice k I} {v : V} :
    v ∈ wt I ρ χ ↔ ∀ t : torusPts (k := k) I, ρ t.1 v = torusVal χ t • v := by
  constructor
  · exact fun h t => (mem_wt.mp h) t.1 (kills_torusPts t)
  · intro h
    refine mem_wt.mpr fun t ht => ?_
    exact h ⟨t, (mem_killSubgroup_iff I t).2 ht⟩

end AlgebraicGeometry.GroupScheme
