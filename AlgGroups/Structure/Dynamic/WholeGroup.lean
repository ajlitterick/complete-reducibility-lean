/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Levi.LeviConjugacy
import AlgGroups.Foundations.IdentityComponent

/-! # Detecting the whole parabolic on points -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- Equality to the whole group on points detects the zero ideal. -/
theorem dynamicParabolic_eq_top_iff_ideal_eq_bot [Algebra.FiniteType k A] [_root_.IsReduced A]
    (c : Cocharacter k (Spec[k] A)) :
    dynamicParabolic k A c = ⊤ ↔ dynamicParabolicIdeal k A c = ⊥ := by
  constructor
  · intro h
    apply eq_bot_iff.mpr
    intro a ha
    rw [Ideal.mem_bot]
    exact IsNilpotent.eq_zero (isNilpotent_of_forall_algHom_eq_zero (k := k) fun g =>
      (killsIdeal_parabolic_iff_mem c (toConv g)).mpr (h.ge (Subgroup.mem_top _)) a ha)
  · intro h
    apply top_unique
    intro x _
    obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective x
    rw [← killsIdeal_parabolic_iff_mem, h]
    intro a ha
    rw [Ideal.mem_bot.mp ha, map_zero]

end AlgebraicGeometry.GroupScheme
