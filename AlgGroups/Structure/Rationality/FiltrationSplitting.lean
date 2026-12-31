/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Dynamic.LimitPoints
import AlgGroups.Structure.Dynamic.CommutingFiltrations
import AlgGroups.Structure.Dynamic.CocharacterDescent
import AlgGroups.Structure.Dynamic.ParabolicsInParabolic
import AlgGroups.Structure.Isogeny.Cocharacters
import AlgGroups.Structure.Transporter.Cell

/-! # Splittings of one weight filtration

A fixed filtration determines its splitting cocharacter up to a
unique conjugator in the associated unipotent subgroup. The ambient
group need only be reduced and of finite type.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

namespace WeightFiltration

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  {c d : Cocharacter k (Spec[k] A)} [IsAlgClosed k]

/-- Commuting cocharacters with equal weight filtrations agree.
We compare the two weights on each joint weight vector. -/
theorem eq_of_commute_of_wtFil
    (hcd : ∀ s t : kˣ, cocharEval (k := k) c s * cocharEval (k := k) d t =
      cocharEval (k := k) d t * cocharEval (k := k) c s)
    (h : ∀ i, wtFil c i = wtFil d i) : c = d := by
  have hw (i : ℤ) (x : A) (hx : IsWt c i x) : IsWt d i x := by
    have hz (j : ℤ) (hj : j ≠ i) : wtProj d j x = 0 := by
      rcases lt_or_gt_of_ne hj with hji | hij
      · exact mem_wtFil.mp ((h i) ▸ hx.mem_wtFil le_rfl : x ∈ wtFil d i) j hji
      · have ht := (isWt_wtProj (c := d) j x).mem_wtFil le_rfl
        rw [← h j] at ht
        exact (hx.wtProj_commute hcd j).symm.trans (mem_wtFil.mp ht i hij)
    have hs := sum_wtProj d x (s := insert i (wtSupp d x)) (Finset.subset_insert _ _)
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_insert_self _ _) (fun j _ => hz j)] at hs
    exact hs
  have he (i : ℤ) : wtProj c i = wtProj d i := by
    refine linearMap_ext_wt (c := c) fun j x hx => ?_
    by_cases hij : i = j
    · subst i
      exact hx.trans (hw j x hx).symm
    · rw [hx.wtProj_of_ne hij, (hw j x hx).wtProj_of_ne hij]
  have ha : cocharAlg k c = cocharAlg k d := by
    apply AlgHom.ext
    intro x
    ext i
    rw [← counit_wtProj, ← counit_wtProj, he]
  apply Cocharacter.ext
  rw [← mapMulEquiv_cocharAlg, ha, mapMulEquiv_cocharAlg]

/-- Unipotent conjugation acts freely on the splitting cocharacters. -/
theorem eq_of_uni_conj_eq {u v : WithConv (A →ₐ[k] k)}
    (hu : u ∈ uniSubgroup k k c) (hv : v ∈ uniSubgroup k k c)
    (he : cocharConj u c = cocharConj v c) : u = v := by
  have hl : v⁻¹ * u ∈ leviSubgroup k k c := by
    rw [mem_leviSubgroup_iff_commute]
    intro t
    have ht := congrArg (fun e => cocharEval (k := k) e t) he
    rw [cocharEval_cocharConj, cocharEval_cocharConj] at ht
    have hh := congrArg (fun z => v⁻¹ * z * u) ht
    simp only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] at hh
    simpa only [mul_assoc] using hh.symm
  exact (inv_mul_eq_one.mp
    (eq_one_of_mem_leviSubgroup_inf_uniSubgroup hl (mul_mem (inv_mem hv) hu))).symm

variable [Algebra.FiniteType k A] [_root_.IsReduced A]

theorem wtFil_eq_iff_existsUnique :
    (∀ i, wtFil c i = wtFil d i) ↔
      ∃! u : WithConv (A →ₐ[k] k), u ∈ uniSubgroup k k c ∧ cocharConj u c = d := by
  constructor
  · intro h
    have hp := parSubgroup_eq_of_wtFil h
    obtain ⟨u, hu, hc⟩ := BMR.exists_killsIdeal_unipotent_commute c d fun g hg => by
      rwa [killsIdeal_parabolic_iff, hp, ← killsIdeal_parabolic_iff]
    have hu' := (killsIdeal_unipotent_iff k _).mp hu
    have hd : u⁻¹ ∈ parSubgroup k k d := by
      rw [← hp]
      exact inv_mem ((killsIdeal_parabolic_iff k _).mp fun a ha =>
        hu a (dynamicParabolicIdeal_le_dynamicUnipotentIdeal k A c ha))
    have he := eq_of_commute_of_wtFil hc fun i => (h i).trans (wtFil_cocharConj hd i).symm
    have hc' : cocharConj u c = d := by
      rw [he]
      apply cochar_ext_eval
      intro t
      rw [cocharEval_cocharConj, cocharEval_cocharConj, inv_inv]
      group
    exact ⟨u, ⟨hu', hc'⟩, fun v hv => eq_of_uni_conj_eq hv.1 hu' (hv.2.trans hc'.symm)⟩
  · rintro ⟨u, ⟨hu, rfl⟩, -⟩ i
    have hp : u ∈ parSubgroup k k c := (killsIdeal_parabolic_iff k _).mp
      fun a ha => (killsIdeal_unipotent_iff k _).mpr hu a
        (dynamicParabolicIdeal_le_dynamicUnipotentIdeal k A c ha)
    exact (wtFil_cocharConj hp i).symm

end WeightFiltration

end AlgebraicGeometry.GroupScheme
