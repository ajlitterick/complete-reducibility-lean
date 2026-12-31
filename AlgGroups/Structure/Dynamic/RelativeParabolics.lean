/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Dynamic.RParabolic

/-! # Parabolics and Levi subgroups defined by cocharacters of a subgroup

K supplies the cocharacter. Both the parabolic and the Levi subgroup are
taken in the ambient group. No reductivity assumption is needed.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {R : Type u} [CommRing R] {A : Type u} [CommRing A] [HopfAlgebra R A]
  {K : ClosedSubgroupScheme (Spec[R] A)}
  {H P Q : Subgroup (Points (Spec[R] A) (baseSpec R))}

section Families

variable (R A K)

/-- Parabolics obtained from cocharacters of K, including the whole group. -/
def IsRelativeRParabolic (P : Subgroup (Points (Spec[R] A) (baseSpec R))) : Prop :=
  ∃ c : Cocharacter R K.carrier, P = dynamicParabolic R A (K.cocharacter R c)

end Families

/-- An ambient Levi given by a cocharacter of K. -/
def IsRelativeRLevi (R A : Type u) [CommRing R] [CommRing A] [HopfAlgebra R A]
    (K : ClosedSubgroupScheme (Spec[R] A)) (L : Subgroup (Points (Spec[R] A) (baseSpec R))) : Prop :=
  ∃ c : Cocharacter R K.carrier, L = dynamicLevi R A (K.cocharacter R c)

theorem IsRelativeRParabolic.isRParabolic (h : IsRelativeRParabolic R A K P) :
    IsRParabolic R A P := by
  obtain ⟨c, hc⟩ := h
  exact ⟨_, hc⟩

theorem top_isRelativeRParabolic : IsRelativeRParabolic R A K ⊤ := by
  refine ⟨trivialCocharacter R K.carrier, ?_⟩
  rw [K.cocharacter_trivial, dynamicParabolic_trivial]

end AlgebraicGeometry.GroupScheme
