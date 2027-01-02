/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Foundations.HopfPoints
import AlgGroups.Foundations.IdentityComponent

/-! # Rational points of a Zariski closure

The equations cutting out the Zariski closure of a subgroup are given by `vanishingIdeal`.
Use `killSubgroup` for their solutions and `zariskiClosure` for the closed subgroup scheme.
-/

open WithConv

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

/-- `J` lies in its Zariski closure `killSubgroup (vanishingIdeal J)`. -/
lemma le_killSubgroup_vanishingIdeal (J : Subgroup (WithConv (A →ₐ[k] k))) :
    J ≤ killSubgroup (k := k) (vanishingIdeal k A J) := fun g hg =>
  (mem_killSubgroup_iff (k := k) _ g).mpr fun _ ha => ha g hg

/-- A closed condition holding on `J` holds on its Zariski closure. -/
lemma killsIdeal_of_mem_killSubgroup_vanishingIdeal {J : Subgroup (WithConv (A →ₐ[k] k))}
    {I : Ideal A} (hJ : ∀ g ∈ J, KillsIdeal k A I g) {h : WithConv (A →ₐ[k] k)}
    (hh : h ∈ killSubgroup (k := k) (vanishingIdeal k A J)) : KillsIdeal k A I h := fun a ha =>
  (mem_killSubgroup_iff (k := k) _ h).mp hh a fun g hg => hJ g hg a ha

-- Keep the hypotheses of the original public lemma on closed subgroups.
/-- If `Γ ≤ killSubgroup I` then the Zariski closure of `Γ` lies in `killSubgroup I`. -/
lemma killSubgroup_vanishingIdeal_le
    {k : Type u} [Field k] [IsAlgClosed k]
    {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    {Γ : Subgroup (WithConv (A →ₐ[k] k))} {I : Ideal A}
    [I.IsHopfIdeal k] (hΓ : Γ ≤ killSubgroup (k := k) I) :
    killSubgroup (k := k) (vanishingIdeal k A Γ) ≤ killSubgroup (k := k) I := fun h hh =>
  (mem_killSubgroup_iff _ h).mpr (killsIdeal_of_mem_killSubgroup_vanishingIdeal
    (fun j hj => (mem_killSubgroup_iff _ j).mp (hΓ hj)) hh)

end AlgebraicGeometry.GroupScheme
