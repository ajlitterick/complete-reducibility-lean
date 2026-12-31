/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Levi.LeviConjugacy
import AlgGroups.Structure.Tori.SolvableConjugacy
import AlgGroups.Structure.Dynamic.LimitPoints
import AlgGroups.Structure.Transporter.Cell

/-! # Torus normalisers inside parabolic subgroups -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

/-! ### Elements of `N_G(T) ∩ P_λ` for `λ ∈ Y(T)` -/

section Weyl

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

/-- If `d ∈ Y(T)`, then `N_G(T)(k) ∩ P_d(k) ≤ L_d(k)`. -/
theorem mem_leviSubgroup_of_mem_normaliserPoints_of_mem_parSubgroup
    (hred : IsReductive k (Spec[k] A))
    {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hT : IsMaxTorusIdeal k A I)
    {d : Cocharacter k (Spec[k] A)} (hd : CocharFactorsThrough I d)
    {w : WithConv (A →ₐ[k] k)} (hwN : w ∈ normaliserPoints k I) (hwP : w ∈ parSubgroup k k d) :
    w ∈ leviSubgroup k k d := by
  have _ : IsDomain (A ⧸ dynamicParabolicIdeal k A d) := isDomain_dynamicParabolic d
  have _ : IsDomain (A ⧸ dynamicParabolicIdeal k A (cocharConj w d)) := isDomain_dynamicParabolic _
  have hiff : ∀ x, KillsIdeal k A (dynamicParabolicIdeal k A (cocharConj w d)) x ↔
      KillsIdeal k A (dynamicParabolicIdeal k A d) x := fun x => by
    rw [killsIdeal_dynamicParabolicIdeal_cocharConj_iff, killsIdeal_parabolic_iff,
      killsIdeal_parabolic_iff, Subgroup.mul_mem_cancel_right _ hwP,
      Subgroup.mul_mem_cancel_left _ (inv_mem hwP)]
  have hP : dynamicParabolicIdeal k A (cocharConj w d) = dynamicParabolicIdeal k A d :=
    le_antisymm (le_of_forall_killsIdeal (k := k) _ _ fun x hx => (hiff x).mpr hx)
      (le_of_forall_killsIdeal (k := k) _ _ fun x hx => (hiff x).mp hx)
  have hd' : CocharFactorsThrough I (cocharConj w d) := by
    rw [cocharFactorsThrough_iff_forall_cocharEval] at hd ⊢
    intro s
    rw [cocharEval_cocharConj]
    exact ((mem_normaliserPoints_iff I w).mp hwN _ (hd s)).1
  have hL := dynamicLeviIdeal_eq_of_dynamicParabolicIdeal_eq hred hT _ _ hd' hd hP
  obtain ⟨l, v, hl, hv, rfl⟩ := exists_levi_mul_unipotent d ((killsIdeal_parabolic_iff k w).mpr hwP)
  rw [killsIdeal_levi_iff] at hl
  rw [killsIdeal_unipotent_iff] at hv
  have hvc : ∀ s : kˣ, v * cocharEval (k := k) d s * v⁻¹ = cocharEval (k := k) d s := fun s => by
    have h1 : l * v * cocharEval (k := k) d s * (l * v)⁻¹ ∈ leviSubgroup k k d := by
      rw [← killsIdeal_levi_iff, ← hL, killsIdeal_dynamicLeviIdeal_cocharConj_iff,
        killsIdeal_levi_iff]
      convert mem_leviSubgroup_cocharEval d s using 1
      group
    have h2 : v * cocharEval (k := k) d s * v⁻¹ * (cocharEval (k := k) d s)⁻¹ ∈
        leviSubgroup k k d := by
      convert mul_mem (mul_mem (mul_mem (inv_mem hl) h1) hl)
        (inv_mem (mem_leviSubgroup_cocharEval d s)) using 1
      group
    have h3 : v * cocharEval (k := k) d s * v⁻¹ * (cocharEval (k := k) d s)⁻¹ ∈
        uniSubgroup k k d := by
      convert mul_mem hv (conj_mem_uniSubgroup_of_mem_leviSubgroup
        (mem_leviSubgroup_cocharEval d s) (inv_mem hv)) using 1
      group
    exact mul_inv_eq_one.mp (eq_one_of_mem_leviSubgroup_of_mem_uniSubgroup d h2 h3)
  refine mul_mem hl ((killsIdeal_levi_iff k v).mp
    ((killsIdeal_dynamicLeviIdeal_iff_commute d v).mpr fun s => ?_))
  exact (mul_inv_eq_iff_eq_mul.mp (hvc s)).symm

end Weyl

end AlgebraicGeometry.GroupScheme
