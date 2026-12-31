/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Dynamic.OppositeLimits
import AlgGroups.Structure.Dynamic.RelativeParabolics
import CompleteReducibility.RelativeCR

/-! # Opposite partners for relative parabolics -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {R : Type u} [CommRing R] {A : Type u} [CommRing A] [HopfAlgebra R A]
  {K : ClosedSubgroupScheme (Spec[R] A)}
  {H P Q : Subgroup (Points (Spec[R] A) (baseSpec R))}

section Families

variable (R A K)

/-- The pair is represented by the two signs of a single cocharacter of K.
In particular we may choose a new representative of P when looking for Q. -/
def IsRelativeParabolicPartner (P Q : Subgroup (Points (Spec[R] A) (baseSpec R))) : Prop :=
  ∃ c : Cocharacter R K.carrier,
    P = dynamicParabolic R A (K.cocharacter R c) ∧
    Q = dynamicParabolic R A (K.cocharacter R c).neg

end Families

namespace IsRelativeParabolicPartner

theorem left (h : IsRelativeParabolicPartner R A K P Q) : IsRelativeRParabolic R A K P := by
  obtain ⟨c, hP, -⟩ := h
  exact ⟨c, hP⟩

theorem symm (h : IsRelativeParabolicPartner R A K P Q) :
    IsRelativeParabolicPartner R A K Q P := by
  obtain ⟨c, hP, hQ⟩ := h
  refine ⟨c.neg, ?_, ?_⟩
  · rwa [K.cocharacter_neg]
  · rw [K.cocharacter_neg, Cocharacter.neg_involutive R _, hP]

theorem right (h : IsRelativeParabolicPartner R A K P Q) : IsRelativeRParabolic R A K Q :=
  h.symm.left

/-- The intersection is an R-Levi of P, with an explicit cocharacter witness. -/
theorem isRLeviOf_left (h : IsRelativeParabolicPartner R A K P Q) :
    IsRLeviOf R A (P ⊓ Q) P := by
  obtain ⟨c, rfl, rfl⟩ := h
  exact ⟨_, rfl, dynamicParabolic_inter_neg R A _⟩

theorem isRLeviOf_right (h : IsRelativeParabolicPartner R A K P Q) :
    IsRLeviOf R A (P ⊓ Q) Q := by
  rw [inf_comm]
  exact h.symm.isRLeviOf_left

theorem isRLevi (h : IsRelativeParabolicPartner R A K P Q) : IsRLevi R A (P ⊓ Q) := by
  obtain ⟨c, -, he⟩ := h.isRLeviOf_left
  exact ⟨c, he⟩

end IsRelativeParabolicPartner

end AlgebraicGeometry.GroupScheme
