/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.SimpleFactors.OfType
import AlgGroups.Structure.Subgroups.SubgroupClassSurjective

/-!
# Connected normal subgroups of a group of simple type

Let `G` be connected reductive of Dynkin type `t`, with `t` canonical.

* `IsOfDynkinType.subsingleton_groupRootComponent`: `G` has only one simple factor;
* `radicalPoints_eq_bot_of_finite`: if the centre of `G(k)` is finite, the radical of `G` is trivial;
* `IsOfDynkinType.eq_bot_or_eq_top_of_normal`: if the centre of `G(k)` is finite, a closed connected normal subgroup of `G` is
  trivial or equal to `G`.
-/

universe u

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}

/-- A group of canonical Dynkin type has only one simple factor. -/
theorem IsOfDynkinType.subsingleton_groupRootComponent {t : SimpleDynkinType} (h : IsOfDynkinType I hred hT t)
    (ht : t.IsCanonical) : Subsingleton (GroupRootComponent I hred hT) := by
  have := finite_rootSet_subtype I hT
  obtain ⟨b, e, he⟩ := h
  have := subsingleton_component_of_cartanMatrix b ht e he
  refine ⟨fun C D => ?_⟩
  obtain ⟨i, rfl⟩ := Quotient.exists_rep C
  obtain ⟨j, rfl⟩ := Quotient.exists_rep D
  exact (rootComp_eq_iff_compOfRoot_eq b).2 (Subsingleton.elim _ _)

/-- If the centre of `G(k)` is finite, the radical of `G` is trivial. -/
theorem radicalPoints_eq_bot_of_finite (hred : IsReductive k (Spec[k] A))
    (hZ : (Subgroup.center (WithConv (A →ₐ[k] k)) : Set (WithConv (A →ₐ[k] k))).Finite) : radicalPoints k A = ⊥ := by
  have hk : ∀ r, r ∈ killSubgroup (k := k) (radicalIdeal k A) ↔ r ∈ radicalPoints k A := fun r =>
    (mem_killSubgroup_iff _ r).trans (killsIdeal_radicalIdeal_iff r)
  have h := killSubgroup_eq_bot_of_finite (radicalIdeal k A) (hZ.subset fun r hr =>
    Subgroup.mem_center_iff.2 fun g => radicalPoints_central hred g ((hk r).1 hr))
  rw [eq_bot_iff]
  intro r hr
  rw [← h]
  exact (hk r).2 hr

/-- **A group of simple type with finite centre is simple**: its closed connected normal subgroups are `1` and `G`. -/
theorem IsOfDynkinType.eq_bot_or_eq_top_of_normal {t : SimpleDynkinType} (h : IsOfDynkinType I hred hT t) (ht : t.IsCanonical)
    (hZ : (Subgroup.center (WithConv (A →ₐ[k] k)) : Set (WithConv (A →ₐ[k] k))).Finite)
    (Z : Subgroup (WithConv (A →ₐ[k] k))) (hZc : IsConnectedClosedPoints Z) (hn : Z.Normal) : Z = ⊥ ∨ Z = ⊤ := by
  have hD : derivedPoints k A = ⊤ := by
    have h1 := radicalPoints_sup_derivedPoints hred
    rwa [radicalPoints_eq_bot_of_finite hred hZ, bot_sup_eq] at h1
  by_cases h0 : Z = ⊥
  · exact Or.inl h0
  right
  have hk : killSubgroup (k := k) (vanishingIdeal k A Z) = Z := killSubgroup_vanishingIdeal_eq hZc.1
  have : (vanishingIdeal k A Z).IsPrime := hZc.2
  have : IsDomain (A ⧸ vanishingIdeal k A Z) := Ideal.Quotient.isDomain _
  obtain ⟨β, hβ, hU⟩ := exists_rootPt_mem_of_isNormal I hred hT (vanishingIdeal k A Z) (hk.symm ▸ hn)
    (by rw [hD]; exact le_top) (by rwa [hk])
  rw [hk] at hU
  have h2 := simpleFactorPoints_le_of_rootPt_mem I hred hT Z hn hβ hU
  have := h.subsingleton_groupRootComponent ht
  rw [eq_top_iff, ← hD, derivedPoints_eq_iSup_simpleFactorPoints I hred hT]
  exact iSup_le fun C => (Subsingleton.elim (rootCompOf I hred hT hβ) C) ▸ h2

end GroupScheme
end AlgebraicGeometry
