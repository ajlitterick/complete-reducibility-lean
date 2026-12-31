/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Subgroups.ClosedPoints

/-! # Closed subgroups of finite index and finite normal subgroups -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

/-- A finite normal subgroup of the `k`-points of a connected group is central. -/
lemma commute_of_mem_finite_normal [IsDomain A] {N : Subgroup (WithConv (A →ₐ[k] k))} (hN : N.Normal)
    (hfin : (N : Set (WithConv (A →ₐ[k] k))).Finite) {n : WithConv (A →ₐ[k] k)} (hn : n ∈ N) (g : WithConv (A →ₐ[k] k)) : Commute n g := by
  refine commute_of_mem_killSubgroup_closureIdentityIdeal (Γ := N) (Δ := ⊤) hfin (fun a ha b _ => ?_) hn ?_
  · rw [mul_assoc, mul_assoc, ← mul_assoc b]
    exact mul_mem ha (hN.conj_mem _ (inv_mem ha) b)
  · have h0 : closureIdentityIdeal (⊤ : Subgroup (WithConv (A →ₐ[k] k))) ≤ ⊥ := by
      have : (⊥ : Ideal A).IsPrime := Ideal.isPrime_bot
      refine closureIdentityIdeal_le ⊤ ⊥ (fun a ha => ?_) (fun a ha => by rw [(Submodule.mem_bot A).mp ha, map_zero])
      by_contra h
      obtain ⟨χ, hχ⟩ := exists_algHom_ne_zero_of_isReduced (k := k) (a := a) h
      exact hχ ((mem_vanishingIdeal_iff k A ⊤ a).mp ha (WithConv.toConv χ) trivial)
    refine (mem_killSubgroup_iff _ _).mpr fun a ha => ?_
    rw [(Submodule.mem_bot A).mp (h0 ha), map_zero]

variable (K : Ideal A) [K.IsHopfIdeal k]

/-- A closed subgroup of finite index contains the identity component. -/
theorem le_identityComponentIdeal_of_index_ne_zero (h : (killSubgroup (k := k) K).index ≠ 0) : K ≤ identityComponentIdeal k A := by
  have hp : (identityComponentIdeal k A).IsPrime := (identityComponentIdeal_mem_minimalPrimes k A).1.1
  have hdom : IsDomain (A ⧸ identityComponentIdeal k A) := (Ideal.Quotient.isDomain_iff_prime _).2 hp
  obtain ⟨S, -, hS⟩ := exists_finset_cover_of_relIndex_ne_zero (K := (⊤ : Subgroup (WithConv (A →ₐ[k] k)))) (by rwa [Subgroup.relIndex_top_right])
  have h1 := closureIdentityIdeal_eq_of_finset_cover le_top S hS
  have h2 : K ≤ closureIdentityIdeal (killSubgroup (k := k) K) := fun a ha =>
    vanishingIdeal_le_closureIdentityIdeal _ ((mem_vanishingIdeal_iff k A _ a).2 fun g hg => (mem_killSubgroup_iff _ g).1 hg a ha)
  refine (h2.trans h1.ge).trans (closureIdentityIdeal_le _ _ (fun a ha => ?_) (killsIdeal_one _))
  exact mem_of_forall_killsIdeal (k := k) _ fun g _ => (mem_vanishingIdeal_iff k A _ a).1 ha g trivial

variable {K} in
/-- Every connected closed subgroup lies in every closed subgroup of finite index. -/
theorem le_of_index_ne_zero (h : (killSubgroup (k := k) K).index ≠ 0) (P : Ideal A) [P.IsHopfIdeal k] [IsDomain (A ⧸ P)] : K ≤ P := by
  have _ : P.IsPrime := (Ideal.Quotient.isDomain_iff_prime P).mp inferInstance
  exact (le_identityComponentIdeal_of_index_ne_zero K h).trans (identityComponentIdeal_le_of_isPrime P)

/-- **A closed subgroup of finite index in a reductive group is reductive.** -/
theorem isReductive_quotient_of_index_ne_zero (hred : IsReductive k (Spec[k] A)) [_root_.IsReduced (A ⧸ K)]
    (h : (killSubgroup (k := k) K).index ≠ 0) : IsReductive k (Spec[k] (A ⧸ K)) := by
  have _ := isReduced_of_isReductive hred
  exact isReductive_quotient_of_forall_isPrime_le (le_identityComponentIdeal_of_index_ne_zero K h)
    (fun p _ _ _ => identityComponentIdeal_le_of_isPrime p) (isReductive_quotient_identityComponentIdeal hred)

end AlgebraicGeometry.GroupScheme
