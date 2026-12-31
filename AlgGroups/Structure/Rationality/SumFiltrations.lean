/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Rationality.SumDynamics

/-! # The filtration of a finite sum

Compute the convolution of the filtrations without restricting the
ambient group to its identity component. The first inclusion uses a
joint decomposition of the filtration step of the sum. The second
uses one for each intersection of individual steps.
-/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]

namespace WeightFiltration

variable {κ : Type*} [Fintype κ] {ν : κ → Cocharacter k (Spec[k] A)}
  {c : Cocharacter k (Spec[k] A)}

omit [IsAlgClosed k] in
/-- Every nonzero weight vector in a filtration step has weight at
least the index of that step. -/
theorem IsWt.le_weight_of_mem {x : A} {m n : ℤ} (hm : IsWt c m x) (hx : x ≠ 0)
    (hn : x ∈ wtFil c n) : n ≤ m :=
  le_of_not_gt fun h => hx (hm.symm.trans (WeightFiltration.mem_wtFil.mp hn m h))

theorem CommuteFamily.convolution (h : CommuteFamily ν)
    (hc : ∀ i, ∀ t r : kˣ, cocharEval (k := k) c t * cocharEval (k := k) (ν i) r =
      cocharEval (k := k) (ν i) r * cocharEval (k := k) c t)
    (hw : ∀ (x : A) (m : κ → ℤ), (∀ i, IsWt (ν i) (m i) x) → IsWt c (∑ i, m i) x)
    (n : ℤ) :
    wtFil c n = Submodule.span k {x | ∃ m : κ → ℤ, n ≤ ∑ i, m i ∧ ∀ i, x ∈ wtFil (ν i) (m i)} := by
  have decompose (V : Submodule k A)
      (hv : ∀ i j, ∀ x ∈ V, wtProj (ν i) j x ∈ V)
      (W : Submodule k A)
      (hh : ∀ x ∈ V, x ≠ 0 → ∀ m : κ → ℤ, (∀ i, IsWt (ν i) (m i) x) → x ∈ W) :
      V ≤ W := by
    intro x hx
    refine Submodule.span_le.mpr ?_ (joint_induction h Finset.univ hv hx)
    rintro z ⟨hz, hz'⟩
    by_cases he : z = 0
    · exact he.symm ▸ W.zero_mem
    choose m hm using fun i => hz' i (Finset.mem_univ i)
    exact hh z hz he m hm
  apply le_antisymm
  · apply decompose _ (fun i j _ hx => wtProj_mem_wtFil_commute (hc i) hx j)
    intro x hx hnz m hm
    exact Submodule.subset_span ⟨m, (hw x m hm).le_weight_of_mem hnz hx,
      fun i => (hm i).mem_wtFil le_rfl⟩
  · apply Submodule.span_le.mpr
    rintro y ⟨m, hm, hy⟩
    let V := ⨅ i, wtFil (ν i) (m i)
    have hv : ∀ i j, ∀ x ∈ V, wtProj (ν i) j x ∈ V := fun i j x hx =>
      (Submodule.mem_iInf _).mpr fun a =>
        wtProj_mem_wtFil_commute (h a i) ((Submodule.mem_iInf _).mp hx a) j
    refine decompose V hv _ ?_ ((Submodule.mem_iInf _).mpr hy)
    intro x hx hnz l hl
    exact (hw x l hl).mem_wtFil (hm.trans (Finset.sum_le_sum fun i _ =>
      (hl i).le_weight_of_mem hnz ((Submodule.mem_iInf _).mp hx i)))

/-- Preserve common incidence constraints on the parabolic and
unipotent factors and on the image of the cocharacter itself. -/
theorem CommuteFamily.exists_sum [Nonempty κ] (h : CommuteFamily ν)
    (J P U : Subgroup (Points (Spec[k] A) (baseSpec k)))
    (hJ : ∀ i, ∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) (ν i) t) ∈ J)
    (hP : ∀ i, P ≤ dynamicParabolic k A (ν i))
    (hU : ∀ i, U ≤ dynamicUnipotent k A (ν i)) :
    ∃ c : Cocharacter k (Spec[k] A),
      (∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) c t) ∈ J) ∧
      P ≤ dynamicParabolic k A c ∧ U ≤ dynamicUnipotent k A c ∧
      ∀ n, wtFil c n = Submodule.span k
        {x | ∃ m : κ → ℤ, n ≤ ∑ i, m i ∧ ∀ i, x ∈ wtFil (ν i) (m i)} := by
  obtain ⟨c, hj, hp, hu, hc, hw⟩ :=
    h.exists_partial J P U hJ hP hU Finset.univ Finset.univ_nonempty
  exact ⟨c, hj, hp, hu, h.convolution hc fun x m hm => hw x m fun i _ => hm i⟩

end WeightFiltration

end AlgebraicGeometry.GroupScheme
