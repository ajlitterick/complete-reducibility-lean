/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Dynamic.ParabolicIntersection
import AlgGroups.Structure.Tori.SolvableConjugacy
import AlgGroups.Foundations.HopfPoints

/-! # Contraction by a cocharacter of a closed normal subgroup -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u


namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

omit [Algebra.FiniteType k A] in
/-- If `c` is a cocharacter of a closed normal subgroup `N` then `U_c ≤ N`. -/
theorem mem_killSubgroup_of_mem_uniSubgroup (K : Ideal A) [K.IsHopfIdeal k]
    (hK : ∀ g : WithConv (A →ₐ[k] k), ∀ n ∈ killSubgroup (k := k) K, g * n * g⁻¹ ∈ killSubgroup (k := k) K)
    {c : Cocharacter k (Spec[k] A)} (hc : ∀ t, cocharEval (k := k) c t ∈ killSubgroup (k := k) K)
    {u : WithConv (A →ₐ[k] k)} (hu : u ∈ uniSubgroup k k c) : u ∈ killSubgroup (k := k) K := by
  have key : ∀ y : WithConv (A →ₐ[k] k), KillsIdeal k A (K.map (leftTransAlgHom u⁻¹)) y ↔ KillsIdeal k A K (u⁻¹ * y) := by
    intro y
    have hy : ∀ a, y.ofConv (leftTransAlgHom u⁻¹ a) = (u⁻¹ * y).ofConv a := fun a => AlgHom.congr_fun (comp_leftTransAlgHom y u⁻¹) a
    refine ⟨fun h a ha => by rw [← hy]; exact h _ (Ideal.mem_map_of_mem _ ha), fun h => ?_⟩
    have hle : K.map (leftTransAlgHom u⁻¹) ≤ RingHom.ker y.ofConv.toRingHom := Ideal.map_le_iff_le_comap.mpr fun a ha => by
      rw [Ideal.mem_comap, RingHom.mem_ker]
      exact (hy a).trans (h a ha)
    exact fun a ha => RingHom.mem_ker.mp (hle ha)
  have h1 := BMR.killsIdeal_limit_of_conj c (K.map (leftTransAlgHom u⁻¹)) (g := u) (ℓ := 1)
    (fun a => (((mem_uniSubgroup_iff k k c u).mp hu).2 a).symm) fun t => by
      rw [key]
      have e : u⁻¹ * (cocharEval (k := k) c t * u * (cocharEval (k := k) c t)⁻¹) =
          (u⁻¹ * cocharEval (k := k) c t * u⁻¹⁻¹) * (cocharEval (k := k) c t)⁻¹ := by group
      rw [e, ← mem_killSubgroup_iff]
      exact mul_mem (hK _ _ (hc t)) (inv_mem (hc t))
  rw [key, mul_one, ← mem_killSubgroup_iff] at h1
  exact inv_mem_iff.1 h1

end AlgebraicGeometry.GroupScheme
