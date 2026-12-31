/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Dynamic.Units.Centraliser
import AlgGroups.Structure.Dynamic.ParabolicIntersection

/-! # Parabolic intersections and positive combinations of cocharacters -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u v

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {P Q S : Subgroup (Points (Spec[k] A) (baseSpec k))}

/-- The intersection with a subgroup containing the unipotent factor
can be computed inside the Levi. -/
theorem dynamicParabolic_inf_of_unipotent_le
    {R : Type u} [CommRing R] {B : Type u} [CommRing B] [HopfAlgebra R B]
    (c : Cocharacter R (Spec[R] B)) {H : Subgroup (Points (Spec[R] B) (baseSpec R))}
    (hu : dynamicUnipotent R B c ≤ H) :
    dynamicParabolic R B c ⊓ H = (H ⊓ dynamicLevi R B c) ⊔ dynamicUnipotent R B c := by
  refine le_antisymm ?_ (sup_le
    (le_inf (inf_le_right.trans (dynamicLevi_le_dynamicParabolic R B c)) inf_le_left)
    (le_inf (dynamicUnipotent_le_dynamicParabolic R B c) hu))
  rintro g ⟨hp, hh⟩
  obtain ⟨⟨l, v⟩, he, -⟩ := dynamicParabolic_decomp R B c hp
  change g = l.val * v.val at he
  have hl : l.val ∈ H := by
    rw [eq_mul_inv_iff_mul_eq.mpr he.symm]
    exact H.mul_mem hh (H.inv_mem (hu v.property))
  rw [he]
  exact mul_mem (Subgroup.mem_sup_left ⟨hl, l.property⟩) (Subgroup.mem_sup_right v.property)

/-- A relative version of BMR Lemma 6.2(i). For all sufficiently large
m, a cocharacter of K realises the sum m·c + d in G, with its parabolic
and Levi computed in G. This also works when K is nonreductive. -/
theorem exists_relative_cocharacter_nsmul_add [Algebra.FiniteType k A]
    (c d : Cocharacter k K.carrier)
    (hd : CocharFactorsThrough (dynamicLeviIdeal k A (K.cocharacter k c)) (K.cocharacter k d)) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ e : Cocharacter k K.carrier,
      (∀ t : kˣ, cocharEval (k := k) (K.cocharacter k e) t =
        cocharEval (k := k) (K.cocharacter k c) t ^ m * cocharEval (k := k) (K.cocharacter k d) t) ∧
      dynamicParabolic k A (K.cocharacter k e) =
        (dynamicParabolic k A (K.cocharacter k d) ⊓ dynamicLevi k A (K.cocharacter k c)) ⊔
          dynamicUnipotent k A (K.cocharacter k c) ∧
      dynamicLevi k A (K.cocharacter k e) =
        dynamicLevi k A (K.cocharacter k c) ⊓ dynamicLevi k A (K.cocharacter k d) := by
  simp only [cocharFactorsThrough_iff_forall_cocharEval, killsIdeal_dynamicLeviIdeal_iff_commute] at hd
  obtain ⟨T, hT, c', d', -, -, m₀, hm⟩ := BMR.exists_dynamicParabolic_nsmul_add_eq_of_commute
    (K.cocharacter k c) (K.cocharacter k d) (fun s t => hd t s)
  refine ⟨m₀, fun m h => ?_⟩
  obtain ⟨he, hp, hl, -⟩ := hm m h
  obtain ⟨e, hE⟩ := K.exists_cocharacter_of_eval_mem (T.cocharacter k (m • c' + d')) (fun t => by
    rw [he, map_mul, map_pow]
    exact mul_mem (pow_mem (mapMulEquiv_cocharEval_mem K c t) m) (mapMulEquiv_cocharEval_mem K d t))
  refine ⟨e, ?_⟩
  rw [hE]
  exact ⟨he, hp, hl⟩

omit [IsAlgClosed k] in
/-- Factorisation of a cocharacter is monotone for inclusions of Levi point groups. -/
theorem cocharFactorsThrough_dynamicLevi_of_le [Infinite k]
    {c d : Cocharacter k (Spec[k] A)} (h : dynamicLevi k A c ≤ dynamicLevi k A d)
    {e : Cocharacter k (Spec[k] A)} (he : CocharFactorsThrough (dynamicLeviIdeal k A c) e) :
    CocharFactorsThrough (dynamicLeviIdeal k A d) e := by
  rw [cocharFactorsThrough_iff_eval_of_infinite] at he ⊢
  exact fun t => (killsIdeal_levi_iff_mem _ _).mpr (h ((killsIdeal_levi_iff_mem _ _).mp (he t)))

end AlgebraicGeometry.GroupScheme
