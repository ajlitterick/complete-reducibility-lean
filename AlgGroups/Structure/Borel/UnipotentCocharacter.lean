/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Dynamic.LimitPoints
import AlgGroups.Structure.Borel.Regular
import AlgGroups.Structure.FixedPoints.InvariantEigenReps
import AlgGroups.Structure.Radical.Basic

/-! # A cocharacter contracting the unipotent elements of a Borel subgroup -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A]

/-- **The unipotent elements of a Borel subgroup lie in its unipotent radical.** Every Borel subgroup of the connected reductive group `G = Spec A` is
`P_c` for a cocharacter `c` such that all unipotent elements of `P_c(k)` lie in `U_c(k)`. -/
theorem exists_cochar_borel_unipotent (hred : IsReductive k (Spec[k] A)) {I_B : Ideal A} (hI_B : IsBorelIdeal k A I_B) :
    ∃ c : Cocharacter k (Spec[k] A), dynamicParabolicIdeal k A c = I_B ∧
      ∀ x ∈ parSubgroup k k c, IsUnipotentPoint x → x ∈ uniSubgroup k k c := by
  obtain ⟨I, hT⟩ := exists_isMaxTorusIdeal (k := k) A
  have _ := hT.isHopfIdeal
  have _ := hT.isDomain
  obtain ⟨y, hy⟩ := exists_isRegularCochar I hT.isTorus
  obtain ⟨ν, hν, rfl⟩ := exists_cocharLatticeOf_eq I hT.isTorus y
  have hB := isBorelIdeal_dynamicParabolicIdeal_of_isRegularCochar I hred hT ν hν hy
  obtain ⟨g, hg⟩ := borelIdeals_conjugate hB hI_B
  -- for `ν` itself
  have h0 : ∀ x ∈ parSubgroup k k ν, IsUnipotentPoint x → x ∈ uniSubgroup k k ν := by
    intro x hx hxu
    obtain ⟨_, _, hsolv, -⟩ := hB
    obtain ⟨l, v, hl, hv, rfl⟩ := exists_levi_mul_unipotent ν ((killsIdeal_parabolic_iff k _).2 hx)
    have hvu : IsUnipotentPoint v := isUnipotentPoint_of_mem_uniSubgroup ν ((killsIdeal_unipotent_iff k v).1 hv)
    have h1 := isUnipotentPoint_mul_of_killsIdeal_solvable _ hsolv ((killsIdeal_parabolic_iff k _).2 hx) hxu
      ((killsIdeal_parabolic_iff k _).2 (inv_mem ((killsIdeal_parabolic_iff k _).1 (killsIdeal_parabolic_of_unipotent ν hv)))) (isUnipotentPoint_inv hvu)
    rw [mul_inv_cancel_right] at h1
    have h2 : KillsIdeal k A I l := by rwa [dynamicLeviIdeal_eq_of_isRegularCochar I hred hT ν hν hy] at hl
    rw [eq_one_of_isSemisimplePoint_of_isUnipotentPoint (isSemisimplePoint_of_killsIdeal_isTorus I hT.isTorus h2) h1, one_mul]
    exact (killsIdeal_unipotent_iff k v).1 hv
  refine ⟨cocharConj g ν, (dynamicParabolicIdeal_cocharConj g ν).trans hg, fun x hx hxu => ?_⟩
  rw [LinearlyReductiveExtension.mem_uni_conj]
  rw [LinearlyReductiveExtension.mem_par_conj] at hx
  refine h0 _ hx ?_
  have := isUnipotentPoint_conj g⁻¹ hxu
  rwa [inv_inv] at this

end AlgebraicGeometry.GroupScheme
