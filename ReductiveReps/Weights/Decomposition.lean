/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Foundations.Rational.Operations
import AlgGroups.Structure.Tori.Characters
import ReductiveReps.Weights.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Rational representations and their weight spaces

Let `G = Spec A` be an algebraic group over an algebraically closed field `k` and let `ρ` be a finite-dimensional representation of `G(k)`.

* `IsRational ρ`: the matrix coefficients of `ρ` are regular functions on `G`. This passes to subrepresentations, quotients, duals and tensor
  products.
* `wt I ρ μ`: the weight space of the weight `μ ∈ X(T)`, where `T = Spec (A ⧸ I)`.
* `iSup_wt_eq_top`, `iSupIndep_wt`: if `T` is a torus, a rational representation is the direct sum of its weight spaces.
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

variable {I : Ideal A} [I.IsHopfIdeal k] [IsAlgClosed k]

section Decomposition

variable [Algebra.FiniteType k A] [IsDomain A] [IsDomain (A ⧸ I)] (hT : IsTorus k (Spec[k] (A ⧸ I)))
  {ρ : Representation k (WithConv (A →ₐ[k] k)) V}

include hT

/-- Distinct characters are linearly independent, with coefficients in a vector space. -/
theorem eq_zero_of_sum_torusVal {S : Finset (CharLattice k I)} {w : CharLattice k I → V}
    (h : ∀ t : torusPts (k := k) I, ∑ μ ∈ S, torusVal μ t • w μ = 0) {μ : CharLattice k I} (hμ : μ ∈ S) : w μ = 0 := by
  rw [← Module.forall_dual_apply_eq_zero_iff k]
  intro f
  have hli : LinearIndependent k (fun μ : CharLattice k I => (torusVal μ : torusPts (k := k) I → k)) :=
    (linearIndependent_monoidHom (torusPts (k := k) I) k).comp _ (torusVal_injective hT)
  refine linearIndependent_iff'.1 hli S (fun μ => f (w μ)) (funext fun t => ?_) μ hμ
  have h1 := congrArg f (h t)
  rw [map_sum, map_zero] at h1
  rw [Finset.sum_apply]
  refine Eq.trans ?_ h1
  exact Finset.sum_congr rfl fun ν _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]

theorem exists_wt_decomp [FiniteDimensional k V] (hρ : IsRational ρ) (v : V) : ∃ (S : Finset (CharLattice k I)) (w : CharLattice k I → V),
    (∀ μ, w μ ∈ wt I ρ μ) ∧ v = ∑ μ ∈ S, w μ := by
  classical
  let b := Module.finBasis k V
  choose F hF using fun i => hρ (b.coord i) v
  let S : Finset (CharLattice k I) := Finset.univ.biUnion fun i => (torusChar I hT (F i)).coeff.support
  let w : CharLattice k I → V := fun μ => ∑ i, (torusChar I hT (F i)).coeff μ • b i
  have hw : ∀ t : torusPts (k := k) I, ρ t.1 v = ∑ μ ∈ S, torusVal μ t • w μ := fun t => by
    conv_lhs => rw [← b.sum_repr (ρ t.1 v)]
    simp only [w, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : b.repr (ρ t.1 v) i = t.1.ofConv (F i) := hF i t.1
    rw [h1, ofConv_eq_sum_torusVal hT, Finsupp.sum, Finset.sum_smul]
    refine Finset.sum_subset_zero_on_sdiff (fun μ hμ => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hμ⟩) (fun μ hμ => ?_) (fun μ _ => ?_)
    · rw [Finsupp.notMem_support_iff.1 (Finset.mem_sdiff.1 hμ).2, zero_smul, smul_zero]
    · rw [smul_smul, mul_comm]
  refine ⟨S, fun μ => if μ ∈ S then w μ else 0, fun μ => ?_, ?_⟩
  · by_cases hμ : μ ∈ S
    · beta_reduce; rw [ite_eq_left hμ]
      intro s hs
      let s' : torusPts (k := k) I := ⟨s, (mem_killSubgroup_iff I s).2 hs⟩
      have h1 : ∀ t : torusPts (k := k) I, ∑ μ ∈ S, torusVal μ t • (ρ s (w μ) - torusVal μ s' • w μ) = 0 := fun t => by
        have h2 : ρ (s * t.1) v = ∑ μ ∈ S, torusVal μ (s' * t) • w μ := hw (s' * t)
        rw [map_mul, mul_apply_eq_comp, hw t, map_sum] at h2
        rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h2
        rw [← h2]
        exact Finset.sum_congr rfl fun ν _ => by rw [smul_sub, map_smul, map_mul, smul_smul, mul_comm]
      exact sub_eq_zero.1 (eq_zero_of_sum_torusVal hT h1 hμ)
    · beta_reduce; rw [ite_eq_right hμ]; exact zero_mem _
  · have h1 := hw 1
    rw [show ((1 : torusPts (k := k) I) : WithConv (A →ₐ[k] k)) = 1 from rfl, map_one] at h1
    refine (h1.trans (Finset.sum_congr rfl fun μ hμ => ?_))
    beta_reduce; rw [map_one, one_smul, ite_eq_left hμ]

theorem iSup_wt_eq_top [FiniteDimensional k V] (hρ : IsRational ρ) : ⨆ μ, wt I ρ μ = ⊤ := by
  rw [eq_top_iff]
  intro v _
  obtain ⟨S, w, hw, rfl⟩ := exists_wt_decomp hT hρ v
  exact Submodule.sum_mem _ fun μ _ => Submodule.mem_iSup_of_mem μ (hw μ)

/-- A vanishing sum of weight vectors vanishes termwise. -/
theorem eq_zero_of_sum_wt {S : Finset (CharLattice k I)} {w : CharLattice k I → V} (hw : ∀ μ ∈ S, w μ ∈ wt I ρ μ)
    (h : ∑ μ ∈ S, w μ = 0) {μ : CharLattice k I} (hμ : μ ∈ S) : w μ = 0 :=
  eq_zero_of_sum_torusVal hT (S := S) (fun t => by
    have h1 := congrArg (ρ t.1) h
    rw [map_sum, map_zero] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun ν hν => (hw ν hν t.1 (kills_torusPts t)).symm) hμ

theorem iSupIndep_wt : iSupIndep (wt I ρ) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  exact fun S w hw h μ hμ => eq_zero_of_sum_wt hT (ρ := ρ) hw h hμ

end Decomposition

end GroupScheme
end AlgebraicGeometry
