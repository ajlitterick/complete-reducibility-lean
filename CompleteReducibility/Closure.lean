/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Foundations.Hopf.Closure
import AlgGroups.Structure.Dynamic.DynamicScheme
import CompleteReducibility.GCR

/-! # Complete reducibility and Zariski closure

Use `isGCR_iff_closure` to work directly with a subgroup of algebra maps.
The statement compares two tests on rational points over an algebraically closed field.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

/-- **`G`-complete reducibility passes to and from the Zariski closure.** An abstract subgroup
`J ≤ G(k)` is `G`-completely reducible iff its Zariski closure `killSubgroup (vanishingIdeal J)` is.
(BMR, *Complete reducibility in algebraic groups*, Remark 4.1.2; proved here directly.) -/
theorem isGCompletelyReducible_map_iff_closure
    {k : Type u} [Field k] [IsAlgClosed k]
    {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    (J : Subgroup (WithConv (A →ₐ[k] k))) :
    IsGCompletelyReducible k A (J.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) ↔
      IsGCompletelyReducible k A ((killSubgroup (k := k) (vanishingIdeal k A J)).map
        (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
  constructor
  · intro hJ c hc
    obtain ⟨L, ⟨c', hP, hL⟩, hJL⟩ :=
      hJ c ((Subgroup.map_mono (le_killSubgroup_vanishingIdeal J)).trans hc)
    refine ⟨L, ⟨c', hP, hL⟩, ?_⟩
    rintro _ ⟨h, hh, rfl⟩
    subst hL
    exact (killsIdeal_levi_iff_mem c' h).mp (killsIdeal_of_mem_killSubgroup_vanishingIdeal
      (fun j hj => (killsIdeal_levi_iff_mem c' j).mpr (hJL ⟨j, hj, rfl⟩)) hh)
  · intro hcl c hc
    have hc' : (killSubgroup (k := k) (vanishingIdeal k A J)).map
        (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom ≤ dynamicParabolic k A c := by
      rintro _ ⟨h, hh, rfl⟩
      exact (killsIdeal_parabolic_iff_mem c h).mp (killsIdeal_of_mem_killSubgroup_vanishingIdeal
        (fun j hj => (killsIdeal_parabolic_iff_mem c j).mpr (hc ⟨j, hj, rfl⟩)) hh)
    obtain ⟨L, hL, hle⟩ := hcl c hc'
    exact ⟨L, hL, (Subgroup.map_mono (le_killSubgroup_vanishingIdeal J)).trans hle⟩

/-- The closure test expressed in terms of subgroups of algebra maps. -/
theorem isGCR_iff_closure {k : Type u} [Field k] [IsAlgClosed k]
    {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    (J : Subgroup (GPoints k A)) :
    IsGCR J ↔ IsGCR (killSubgroup (k := k) (vanishingIdeal k A J)) :=
  isGCompletelyReducible_map_iff_closure J

end AlgebraicGeometry.GroupScheme
