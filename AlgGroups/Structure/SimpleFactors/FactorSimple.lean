/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.SimpleFactors.Classification
import AlgGroups.Structure.Subgroups.SubgroupClassSurjective

/-!
# Simple factors are simple groups

Let `G = Spec A` be connected reductive and let `H_C = Spec (A ⧸ N)` be a simple factor of `G`, as a group in its own right.

* `range_pull_simpleFactorIdeal`: the points of `H_C`, embedded in `G(k)`, are `simpleFactorPoints`;
* `simpleFactor_eq_bot_or_eq_top_of_normal`: the closed connected normal subgroups of `H_C` are `1` and `H_C`;
* `exists_mul_ne_mul_simpleFactor`: `H_C(k)` is not commutative;
* `derivedPoints_simpleFactor_eq_top`: `H_C(k)` is perfect.
-/

universe u

open CategoryTheory AlgebraicGeometry
open scoped commutatorElement

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)

local notation "pullC" C => kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) (simpleFactorIdeal I hred hT C))

/-- The points of the group `H_C`, embedded in `G(k)`. -/
theorem range_pull_simpleFactorIdeal (C : GroupRootComponent I hred hT) : (pullC C).range = simpleFactorPoints I hred hT C := by
  rw [← killSubgroup_simpleFactorIdeal]
  ext g
  rw [mem_killSubgroup_iff]
  constructor
  · rintro ⟨g', rfl⟩ a ha
    change g'.ofConv (Ideal.Quotient.mk _ a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]
  · intro hg
    exact ⟨WithConv.toConv (Ideal.Quotient.liftₐ _ g.ofConv hg), rfl⟩

/-- **The closed connected normal subgroups of a simple factor are trivial or everything.** -/
theorem simpleFactor_eq_bot_or_eq_top_of_normal (C : GroupRootComponent I hred hT)
    (Z : Subgroup (WithConv ((A ⧸ simpleFactorIdeal I hred hT C) →ₐ[k] k))) (hZ : IsConnectedClosedPoints Z) (hn : Z.Normal) :
    Z = ⊥ ∨ Z = ⊤ := by
  have hinj := kPointsPullHom_mk_injective (k := k) (simpleFactorIdeal I hred hT C)
  by_cases h0 : Z = ⊥
  · exact Or.inl h0
  right
  set Z' := Z.map (pullC C) with hZ'
  have hZle : Z' ≤ simpleFactorPoints I hred hT C := by
    rw [← range_pull_simpleFactorIdeal]; exact Subgroup.map_le_range _ _
  have hZ'c : IsConnectedClosedPoints Z' :=
    isConnectedClosedPoints_map_pullHom_of_surjective _ Ideal.Quotient.mk_surjective Z hZ
  have hk : killSubgroup (k := k) (vanishingIdeal k A Z') = Z' := killSubgroup_vanishingIdeal_eq hZ'c.1
  -- `Z'` is normalised by `H_C`, and it commutes with the complement of `H_C`
  have hZ'n : Z'.Normal := by
    rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff, ← simpleFactorPoints_sup_complementPoints I hred hT C]
    refine sup_le ?_ ?_
    · rw [← range_pull_simpleFactorIdeal]
      rintro _ ⟨x, rfl⟩
      rw [Subgroup.mem_normalizer_iff]
      intro g
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨x * z * x⁻¹, hn.conj_mem z hz x, by simp⟩
      · rintro ⟨z, hz, h⟩
        exact ⟨x⁻¹ * z * x, by simpa using hn.conj_mem z hz x⁻¹, by rw [map_mul, map_mul, h, map_inv]; group⟩
    · intro x hx
      rw [Subgroup.mem_normalizer_iff]
      intro g
      constructor
      · intro hg
        have h := commute_of_mem_simpleFactorPoints_of_mem_complementPoints I hred hT (hZle hg) hx
        rwa [← h.eq, mul_inv_cancel_right]
      · intro hg
        have h := commute_of_mem_simpleFactorPoints_of_mem_complementPoints I hred hT (hZle hg) hx
        have h2 : g = x * g * x⁻¹ := by
          have h3 : x * g * x⁻¹ * x = x * (x * g * x⁻¹) := h.eq
          rw [inv_mul_cancel_right] at h3
          exact mul_left_cancel h3
        rwa [h2]
  have hdom : IsDomain (A ⧸ vanishingIdeal k A Z') := (Ideal.Quotient.isDomain_iff_prime _).2 hZ'c.2
  have hmin := (isSimpleFactor_simpleFactorIdeal I hred hT C).2 (vanishingIdeal k A Z')
    ⟨inferInstance, hdom, hk.symm ▸ hZ'n, by rw [hk]; exact hZle.trans (simpleFactorPoints_le_derivedPoints I hred hT C), by
      rw [hk]
      intro h
      exact h0 ((Subgroup.map_eq_bot_iff_of_injective _ hinj).1 h)⟩
    (fun g hg => (killsIdeal_simpleFactorIdeal_iff I hred hT C g).2 (hZle (by
      rw [← hk]; exact (mem_killSubgroup_iff _ g).2 hg)))
  rw [eq_top_iff]
  intro x _
  have hx : (pullC C) x ∈ simpleFactorPoints I hred hT C := by
    rw [← range_pull_simpleFactorIdeal]; exact ⟨x, rfl⟩
  have h2 := (mem_killSubgroup_iff _ _).2 (hmin _ ((killsIdeal_simpleFactorIdeal_iff I hred hT C _).2 hx))
  rw [hk] at h2
  obtain ⟨z, hz, hzx⟩ := h2
  exact hinj hzx ▸ hz

/-- A simple factor is not commutative. -/
theorem exists_mul_ne_mul_simpleFactor (C : GroupRootComponent I hred hT) :
    ∃ x y : WithConv ((A ⧸ simpleFactorIdeal I hred hT C) →ₐ[k] k), x * y ≠ y * x := by
  by_contra h
  push Not at h
  have hcomm : ∀ x ∈ simpleFactorPoints I hred hT C, ∀ y ∈ simpleFactorPoints I hred hT C, x * y = y * x := by
    rw [← range_pull_simpleFactorIdeal]
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [← map_mul, h, map_mul]
  obtain ⟨α, hα, rfl⟩ := rootCompOf_surjective C
  refine (Set.infinite_of_injective_forall_mem (rootPt_injective I hred hT hα) fun u => ?_) (finite_centre_inf_derivedPoints I hred hT)
  have hu := rootPt_mem_simpleFactorPoints I hred hT hα u
  refine ⟨Subgroup.mem_center_iff.2 fun g => ?_, simpleFactorPoints_le_derivedPoints I hred hT _ hu⟩
  suffices ⊤ ≤ Subgroup.centralizer {rootPt I hred hT hα u} from
    (Subgroup.mem_centralizer_iff.1 (this (Subgroup.mem_top g)) _ rfl).symm
  rw [← simpleFactorPoints_sup_complementPoints I hred hT (rootCompOf I hred hT hα)]
  refine sup_le (fun x hx => ?_) (fun x hx => ?_) <;> rw [Subgroup.mem_centralizer_iff] <;> rintro _ rfl
  · exact hcomm _ hu _ hx
  · exact commute_of_mem_simpleFactorPoints_of_mem_complementPoints I hred hT hu hx

/-- A simple factor is perfect. -/
theorem derivedPoints_simpleFactor_eq_top (C : GroupRootComponent I hred hT) :
    derivedPoints k (A ⧸ simpleFactorIdeal I hred hT C) = ⊤ := by
  set B := A ⧸ simpleFactorIdeal I hred hT C
  have hc : IsConnectedClosedPoints (derivedPoints k B) :=
    ⟨fun g hg => (killsIdeal_derivedIdeal_iff g).1 hg,
      (Ideal.Quotient.isDomain_iff_prime _).1 (isDomain_quotient_derivedIdeal (k := k) (A := B))⟩
  refine (simpleFactor_eq_bot_or_eq_top_of_normal I hred hT C _ hc (Subgroup.commutator_normal ⊤ ⊤)).resolve_left fun h => ?_
  obtain ⟨x, y, hxy⟩ := exists_mul_ne_mul_simpleFactor I hred hT C
  have h2 : ⁅x, y⁆ ∈ derivedPoints k B := Subgroup.commutator_mem_commutator trivial trivial
  rw [h, Subgroup.mem_bot] at h2
  exact hxy (commutatorElement_eq_one_iff_mul_comm.1 h2)

end GroupScheme
end AlgebraicGeometry
