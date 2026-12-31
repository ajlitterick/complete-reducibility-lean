/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Rationality.Arithmetic
import CompleteReducibility.Relative.Rationality.Family

/-! # Opposite rational witnesses

Opposite partners in the rational family and their representatives.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

variable {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))} {c d e : Cocharacter k (Spec[k] (k ⊗[F] A₀))}
  {P Q H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

theorem rationalWitness_top : RationalWitness F K ⊤ H := by
  exact ⟨_, rationalIn_trivial, (dynamicParabolic_trivial _ _).symm,
    by rw [dynamicLevi_trivial]; exact le_top⟩

theorem RationalIn.neg (hc : RationalIn F K c) : RationalIn F K c.neg := by
  refine ⟨?_, (K.exists_cocharacter_iff_hom_mem _).mp ?_⟩
  · obtain ⟨c₀, rfl⟩ := hc.1
    exact ⟨c₀.neg, cocharExt_neg _⟩
  · obtain ⟨d, rfl⟩ := hc.lift
    exact ⟨d.neg, K.cocharacter_neg k d⟩

theorem RationalPartner.symm (h : RationalPartner F K P Q) : RationalPartner F K Q P := by
  obtain ⟨c, hc, rfl, rfl⟩ := h
  exact ⟨c.neg, hc.neg, rfl, (congrArg (dynamicParabolic k (k ⊗[F] A₀))
    (Cocharacter.neg_involutive k c)).symm⟩

theorem RationalPartner.left (h : RationalPartner F K P Q) : IsRationalParabolic F K P := by
  obtain ⟨c, hc, rfl, -⟩ := h
  exact ⟨c, hc, rfl⟩

theorem RationalPartner.right (h : RationalPartner F K P Q) : IsRationalParabolic F K Q :=
  h.symm.left

end AlgebraicGeometry.GroupScheme
