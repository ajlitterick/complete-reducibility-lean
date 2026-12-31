/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Dynamic.MinimalRelative
import AlgGroups.Structure.Dynamic.ParabolicSums
import AlgGroups.Structure.Tori.TorusGeneration

/-! # Centralisers of tori as Levi subgroups -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {H : Subgroup (Points (Spec[k] A) (baseSpec k))}

/-- A minimal Levi containing H lies in every allowed Levi over H
defined by a cocharacter commuting with its representative. -/
theorem IsMinimalRelativeLevi.le_of_commute {c d : Cocharacter k K.carrier}
    (hm : IsMinimalRelativeLevi k A K H (dynamicLevi k A (K.cocharacter k c)))
    (hd : H ≤ dynamicLevi k A (K.cocharacter k d))
    (hcd : CocharFactorsThrough (dynamicLeviIdeal k A (K.cocharacter k c)) (K.cocharacter k d)) :
    dynamicLevi k A (K.cocharacter k c) ≤ dynamicLevi k A (K.cocharacter k d) := by
  obtain ⟨m, hf⟩ := exists_relative_cocharacter_nsmul_add c d hcd
  obtain ⟨e, -, -, he⟩ := hf m le_rfl
  exact (hm.2 ⟨⟨e, he.symm⟩, le_inf hm.1.2 hd⟩ inf_le_left).trans inf_le_right

/-- Any torus has a cocharacter giving its full ambient centraliser
on points. Take a minimal Levi among cocharacters of the torus.
It lies in all the others since the cocharacters commute. -/
theorem IsTorusIdeal.exists_cocharacter_centralizer {I : Ideal A} (ht : IsTorusIdeal k A I) :
    let := ht.isHopfIdeal
    ∃ c : Cocharacter k (Spec[k] A), CocharFactorsThrough I c ∧
      Subgroup.centralizer ((ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup
        (baseSpec k) : Set _) = dynamicLevi k A c := by
  have := ht.isHopfIdeal
  let S := ClosedSubgroupScheme.ofHopfIdeal k A I
  have := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨c, hm⟩ := exists_minimal_relative_levi (K := S) (H := ⊥)
  have hc := cocharFactorsThrough_of_le S I le_rfl c
  refine ⟨S.cocharacter k c, hc, le_antisymm ?_ ?_⟩
  · rw [dynamicLevi_eq_centralizer]
    exact Subgroup.centralizer_le (Set.range_subset_iff.mpr (mapMulEquiv_cocharEval_mem S c))
  · rw [Subgroup.le_centralizer_iff, torus_points_le_iff_cocharEval I ht.isTorus]
    intro d hd
    obtain ⟨e, rfl⟩ := S.exists_cocharacter_of_eval_mem d fun t =>
      (mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal I _).mpr
        ((cocharFactorsThrough_iff_forall_cocharEval _ _).mp hd t)
    exact (le_dynamicLevi_iff_cocharEval_mem_centralizer _).mp (hm.le_of_commute bot_le
      (fun a ha => hd a (dynamicLeviIdeal_le_of_cocharFactorsThrough ht hc ha)))

/-- If a torus has its points in K, then its ambient centraliser
is an allowed Levi. -/
theorem IsTorusIdeal.centralizer_isRelativeRLevi {I : Ideal A} [I.IsHopfIdeal k]
    (ht : IsTorusIdeal k A I)
    (h : (ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup (baseSpec k) ≤
      K.pointsSubgroup (baseSpec k)) :
    IsRelativeRLevi k A K (Subgroup.centralizer
      ((ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup (baseSpec k) : Set _)) := by
  obtain ⟨c, hc, he⟩ := ht.exists_cocharacter_centralizer
  obtain ⟨d, hd⟩ := K.exists_cocharacter_of_eval_mem c fun t =>
    h ((mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal I _).mpr
      ((cocharFactorsThrough_iff_forall_cocharEval _ _).mp hc t))
  exact ⟨d, by rw [hd, he]⟩

end AlgebraicGeometry.GroupScheme
