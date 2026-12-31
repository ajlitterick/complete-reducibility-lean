/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Dynamic.MinimalParabolic
import AlgGroups.Structure.Dynamic.RelativeParabolics

/-! # Minimal relative parabolics and Levi subgroups

Minimise among subgroups containing H, with the cocharacter restricted to K.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

section Noetherian

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {P H : Subgroup (Points (Spec[k] A) (baseSpec k))}

/-- Minimal among all allowed parabolics containing H. -/
def IsMinimalRelativeOvergroup (k : Type u) [CommRing k] (A : Type u) [CommRing A]
    [HopfAlgebra k A] (K : ClosedSubgroupScheme (Spec[k] A))
    (H P : Subgroup (Points (Spec[k] A) (baseSpec k))) : Prop :=
  Minimal (fun Q => IsRelativeRParabolic k A K Q ∧ H ≤ Q) P

theorem IsRelativeRParabolic.exists_minimal_overgroup [IsNoetherianRing A]
    (hp : IsRelativeRParabolic k A K P) (h : H ≤ P) :
    ∃ Q, IsMinimalRelativeOvergroup k A K H Q ∧ Q ≤ P := by
  let D := {Q | IsRelativeRParabolic k A K Q ∧ H ≤ Q ∧ Q ≤ P}
  obtain ⟨Q, hq⟩ := exists_minimal_of_isRParabolic (D := D)
    (fun _ hQ => hQ.1.isRParabolic) ⟨P, hp, h, le_rfl⟩
  exact ⟨Q, ⟨⟨hq.prop.1, hq.prop.2.1⟩, fun _ hx hl =>
    hq.2 ⟨hx.1, hx.2, hl.trans hq.prop.2.2⟩ hl⟩, hq.prop.2.2⟩

end Noetherian

section General

variable {R A : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A]
  {K : ClosedSubgroupScheme (Spec[R] A)}
  {H L : Subgroup (Points (Spec[R] A) (baseSpec R))}

/-- Minimal among the allowed Levi point groups containing H. -/
def IsMinimalRelativeLevi (R A : Type u) [CommRing R] [CommRing A] [HopfAlgebra R A]
    (K : ClosedSubgroupScheme (Spec[R] A)) (H L : Subgroup (Points (Spec[R] A) (baseSpec R))) : Prop :=
  Minimal (fun M => IsRelativeRLevi R A K M ∧ H ≤ M) L

theorem IsRelativeRLevi.exists_minimal [IsNoetherianRing A]
    (hl : IsRelativeRLevi R A K L) (h : H ≤ L) :
    ∃ M, IsMinimalRelativeLevi R A K H M ∧ M ≤ L := by
  let D := {M | IsRelativeRLevi R A K M ∧ H ≤ M ∧ M ≤ L}
  have he : ∃ M, Minimal (· ∈ D) M := by
    refine exists_minimal_of_closed_points (fun M hm => ?_) ⟨L, hl, h, le_rfl⟩
    obtain ⟨c, rfl⟩ := hm.1
    refine ⟨dynamicLeviIdeal R A (K.cocharacter R c), fun g => ?_⟩
    rw [killsIdeal_levi_iff, mem_dynamicLevi_mapMulEquiv_iff]
  obtain ⟨M, hm⟩ := he
  exact ⟨M, ⟨⟨hm.prop.1, hm.prop.2.1⟩, fun _ hx hle =>
    hm.2 ⟨hx.1, hx.2, hle.trans hm.prop.2.2⟩ hle⟩, hm.prop.2.2⟩

theorem exists_minimal_relative_levi [IsNoetherianRing A] :
    ∃ c : Cocharacter R K.carrier, IsMinimalRelativeLevi R A K H (dynamicLevi R A (K.cocharacter R c)) := by
  have ht : IsRelativeRLevi R A K ⊤ := by
    refine ⟨trivialCocharacter R K.carrier, ?_⟩
    rw [K.cocharacter_trivial, dynamicLevi_trivial]
  obtain ⟨M, hm, -⟩ := ht.exists_minimal (show H ≤ ⊤ from le_top)
  obtain ⟨c, rfl⟩ := hm.1.1
  exact ⟨c, hm⟩

end General

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

theorem exists_minimal_relative_cocharacter [IsNoetherianRing A]
    (K : ClosedSubgroupScheme (Spec[k] A)) (H : Subgroup (Points (Spec[k] A) (baseSpec k))) :
    ∃ c : Cocharacter k K.carrier,
      IsMinimalRelativeOvergroup k A K H (dynamicParabolic k A (K.cocharacter k c)) := by
  obtain ⟨P,hP,_⟩ := (top_isRelativeRParabolic (R := k) (A := A) (K := K)).exists_minimal_overgroup
    (show H ≤ ⊤ from le_top)
  obtain ⟨c,rfl⟩ := hP.prop.1
  exact ⟨c,hP⟩

end AlgebraicGeometry.GroupScheme
