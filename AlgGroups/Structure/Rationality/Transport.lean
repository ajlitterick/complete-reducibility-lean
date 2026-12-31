/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Rationality.Points
import AlgGroups.Structure.Weyl.Reflections

/-! # Transport of a conjugation identity

If a geometric conjugation agrees on H with a map given on coordinates
over F, the same identity holds on all test algebras over F equipped
with a lift from k. In particular the conjugator has the same action on
H under any two choices of lift. The geometric image of a cocharacter
in H can then detect the difference of the two conjugators.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

variable {H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))} {I : Ideal A₀} {u : WithConv ((k ⊗[F] A₀) →ₐ[k] k)}

/-- The relation is required only on geometric points of H. It is
enough to give a set map on coordinates, without a multiplicativity
hypothesis or even a linearity hypothesis. -/
theorem transport_conj_of_vanishingIdeal
    (hI : vanishingIdeal k (k ⊗[F] A₀) (algPoints (A := (k ⊗[F] A₀)) H) =
      I.map (Algebra.TensorProduct.includeRight : A₀ →ₐ[F] (k ⊗[F] A₀)))
    {f : A₀ → A₀} (h : ∀ x : WithConv ((k ⊗[F] A₀) →ₐ[k] k), Spec.mapMulEquiv x ∈ H →
      ∀ a : A₀, (u⁻¹ * x * u).ofConv (1 ⊗ₜ[F] a) = x.ofConv (1 ⊗ₜ[F] f a))
    {S : Type u} [CommRing S] [Algebra F S] (φ : k →ₐ[F] S)
    (y : WithConv (A₀ →ₐ[F] S)) (hy : KillsIdeal F A₀ I y) (a : A₀) :
    let v := convPost F A₀ φ (extPts F k A₀ k u)
    (v⁻¹ * y * v).ofConv a = y.ofConv (f a) := by
  have hv : conjAlgEquiv u⁻¹ (1 ⊗ₜ[F] a) - 1 ⊗ₜ[F] f a ∈
      vanishingIdeal k (k ⊗[F] A₀) (algPoints (A := (k ⊗[F] A₀)) H) := by
    intro x hx
    rw [map_sub, sub_eq_zero]
    have he := AlgHom.congr_fun (comp_conjAlgEquiv x u⁻¹) (1 ⊗ₜ[F] a)
    rw [inv_inv] at he
    exact he.trans (h x hx a)
  rw [hI] at hv
  let : Algebra k S := φ.toRingHom.toAlgebra
  let : IsScalarTower F k S := IsScalarTower.of_algebraMap_eq fun r => (φ.commutes r).symm
  let z := (extPts F k A₀ S).symm y
  have hz : extPts F k A₀ S z = y := (extPts F k A₀ S).apply_symm_apply _
  have hk := (killsIdeal_map_includeRight_iff k I z).mpr (hz.symm ▸ hy) _ hv
  have he := AlgHom.congr_fun (comp_conjAlgEquiv_of_algebra z u⁻¹) (1 ⊗ₜ[F] a)
  rw [map_inv, inv_inv] at he
  rw [map_sub, sub_eq_zero] at hk
  have hd := he.symm.trans hk
  change (extPts F k A₀ S ((convPost k (k ⊗[F] A₀) (Algebra.ofId k S) u)⁻¹ * z *
    convPost k (k ⊗[F] A₀) (Algebra.ofId k S) u)).ofConv a = (extPts F k A₀ S z).ofConv (f a) at hd
  rw [map_mul, map_mul, map_inv, extPts_convPost, hz] at hd
  exact hd

/-- Two extensions of u have identical conjugation on H. -/
theorem conj_eq_of_vanishingIdeal
    (hI : vanishingIdeal k (k ⊗[F] A₀) (algPoints (A := (k ⊗[F] A₀)) H) =
      I.map (Algebra.TensorProduct.includeRight : A₀ →ₐ[F] (k ⊗[F] A₀)))
    {f : A₀ → A₀} (h : ∀ x : WithConv ((k ⊗[F] A₀) →ₐ[k] k), Spec.mapMulEquiv x ∈ H →
      ∀ a : A₀, (u⁻¹ * x * u).ofConv (1 ⊗ₜ[F] a) = x.ofConv (1 ⊗ₜ[F] f a))
    {S : Type u} [CommRing S] [Algebra F S] (φ ψ : k →ₐ[F] S)
    (y : WithConv (A₀ →ₐ[F] S)) (hy : KillsIdeal F A₀ I y) :
    let v := convPost F A₀ φ (extPts F k A₀ k u)
    let w := convPost F A₀ ψ (extPts F k A₀ k u)
    v⁻¹ * y * v = w⁻¹ * y * w := by
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro a
  exact (transport_conj_of_vanishingIdeal hI h φ y hy a).trans
    (transport_conj_of_vanishingIdeal hI h ψ y hy a).symm

end AlgebraicGeometry.GroupScheme
