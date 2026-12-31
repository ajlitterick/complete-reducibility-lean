/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Rationality.Transport
import AlgGroups.Structure.Dynamic.Units.Centraliser

/-! # The difference of two extensions of a conjugator -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

variable {H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))} {c : Cocharacter k (Spec[k] (k ⊗[F] A₀))}
  {u : WithConv ((k ⊗[F] A₀) →ₐ[k] k)} {T : Type u} [CommRing T] [Algebra F T] [Algebra k T]
  [IsScalarTower F k T]

/-- Evaluate the same geometric point through an arbitrary map k → T
over F while retaining the given k-algebra structure on T. -/
noncomputable def transportPoint (φ : k →ₐ[F] T) (u : WithConv ((k ⊗[F] A₀) →ₐ[k] k)) :
    WithConv ((k ⊗[F] A₀) →ₐ[k] T) :=
  (extPts F k A₀ T).symm (convPost F A₀ φ (extPts F k A₀ k u))

theorem extPts_transportPoint (φ : k →ₐ[F] T) :
    extPts F k A₀ T (transportPoint φ u) = convPost F A₀ φ (extPts F k A₀ k u) :=
  (extPts F k A₀ T).apply_symm_apply _

theorem transportPoint_mem_uni (φ : k →ₐ[F] T) (hd : RationalCochar F c)
    (hu : Spec.mapMulEquiv u ∈ dynamicUnipotent k (k ⊗[F] A₀) c) :
    transportPoint φ u ∈ uniSubgroup k T c := by
  obtain ⟨c₀, rfl⟩ := hd
  rw [← extPts_mem_uniSubgroup_iff, extPts_transportPoint, ← killsIdeal_unipotent_iff]
  rw [mem_dynamicUnipotent_mapMulEquiv_iff, ← extPts_mem_uniSubgroup_iff,
    ← killsIdeal_unipotent_iff] at hu
  intro a ha
  rw [convPost_ofConv_apply, hu a ha, map_zero]

private theorem commutator_eq {Γ : Type*} [Group Γ] {v w y : Γ}
    (h : v⁻¹ * y * v = w⁻¹ * y * w) : y * (v * w⁻¹) * y⁻¹ = v * w⁻¹ := by
  calc
    _ = v * (v⁻¹ * y * v) * w⁻¹ * y⁻¹ := by group
    _ = _ := by rw [h]; group

/-- If the action of u⁻¹ on H is defined over F, the two extensions
of u differ by an element centralizing every cocharacter in H, even
on nonreduced test algebras. The cocharacter can be geometric. -/
theorem transportPoint_mul_inv_mem_levi [Infinite k] (φ ψ : k →ₐ[F] T)
    (hH : IsDefinedOver F H)
    {f : A₀ → A₀} (h : ∀ x : WithConv ((k ⊗[F] A₀) →ₐ[k] k), Spec.mapMulEquiv x ∈ H →
      ∀ a : A₀, (u⁻¹ * x * u).ofConv (1 ⊗ₜ[F] a) = x.ofConv (1 ⊗ₜ[F] f a))
    (hc : ∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) c t) ∈ H) :
    transportPoint φ u * (transportPoint ψ u)⁻¹ ∈ leviSubgroup k T c := by
  obtain ⟨-, I, hI⟩ := hH
  have hc' : CocharFactorsThrough (vanishingIdeal k (k ⊗[F] A₀) (algPoints (A := (k ⊗[F] A₀)) H)) c :=
    (cocharFactorsThrough_iff_eval_of_infinite _ _).mpr fun t a ha => ha _ (hc t)
  rw [hI] at hc'
  let y := extPts F k A₀ (GmHopf T) (cocharT k T c)
  have hy : KillsIdeal F A₀ I y := by
    apply (killsIdeal_map_includeRight_iff k I (cocharT k T c)).mp
    intro a ha
    change laurentMap k (Algebra.ofId k T) (cocharAlg k c a) = 0
    rw [hc' a ha, map_zero]
  let j := (laurentConst k T).restrictScalars F
  have he := conj_eq_of_vanishingIdeal hI h (j.comp φ) (j.comp ψ) y hy
  change cocharT k T c * convPost k (k ⊗[F] A₀) (laurentConst k T)
      (transportPoint φ u * (transportPoint ψ u)⁻¹) * (cocharT k T c)⁻¹ =
    convPost k (k ⊗[F] A₀) (laurentConst k T) (transportPoint φ u * (transportPoint ψ u)⁻¹)
  apply (extPts F k A₀ (GmHopf T)).injective
  rw [map_mul, map_mul, map_inv, extPts_convPost, map_mul, map_inv, map_mul, map_inv,
    extPts_transportPoint, extPts_transportPoint, convPost_comp, convPost_comp]
  exact commutator_eq he

end AlgebraicGeometry.GroupScheme
