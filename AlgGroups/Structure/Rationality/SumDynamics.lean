/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Dynamic.CommutingFiltrations
import AlgGroups.Structure.Dynamic.ParabolicIntersection

/-! # Positive sums in possibly disconnected groups

For a sum of commuting cocharacters the parabolic contains the
intersection, and likewise for the unipotent factors. A finite sum
can be chosen in any subgroup containing the individual images.
-/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]

open CommutingCocharacters

/-- No maximal torus or connectedness hypothesis. -/
theorem exists_sum_of_commute (c d : Cocharacter k (Spec[k] A))
    (h : ∀ s t : kˣ, cocharEval (k := k) c s * cocharEval (k := k) d t =
      cocharEval (k := k) d t * cocharEval (k := k) c s) :
    ∃ e : Cocharacter k (Spec[k] A),
      (∀ t : kˣ, cocharEval (k := k) e t = cocharEval (k := k) c t * cocharEval (k := k) d t) ∧
      dynamicParabolic k A c ⊓ dynamicParabolic k A d ≤ dynamicParabolic k A e ∧
      dynamicUnipotent k A c ⊓ dynamicUnipotent k A d ≤ dynamicUnipotent k A e := by
  obtain ⟨T, hT, a, b, rfl, rfl⟩ := BMR.exists_commutative_subgroup_of_cocharEval_commute c d h
  have hc := cocharsCommute_cocharacter T a b
  have he := isComb_cocharacter T a b 1
  let e := T.cocharacter k (1 • a + b)
  have hf (t : kˣ) : cocharEval (k := k) e t =
      cocharEval (k := k) (T.cocharacter k a) t * cocharEval (k := k) (T.cocharacter k b) t := by
    simpa only [BMR.cEval_eq_cocharEval, pow_one] using he k t
  refine ⟨e, hf, ?_, ?_⟩
  · intro x hx
    obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective x
    rw [Subgroup.mem_inf, ← killsIdeal_parabolic_iff_mem, ← killsIdeal_parabolic_iff_mem] at hx
    exact (killsIdeal_parabolic_iff_mem e g).mp (BMR.killsIdeal_parabolic_sigma hc he hx.1 hx.2).1
  · intro x hx
    exact ((BMR.mem_dynamicUnipotent_inf_iff hc hf x).mpr
      ⟨1, one_mem _, 1, one_mem _, x, hx, by rw [one_mul, one_mul]⟩).1

namespace WeightFiltration

variable {κ : Type*} {ν : κ → Cocharacter k (Spec[k] A)}

/-- An explicit joint weight rule together with incidence constraints.
The index set need not be finite. -/
theorem CommuteFamily.exists_partial (h : CommuteFamily ν)
    (J P U : Subgroup (Points (Spec[k] A) (baseSpec k)))
    (hJ : ∀ i, ∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) (ν i) t) ∈ J)
    (hP : ∀ i, P ≤ dynamicParabolic k A (ν i))
    (hU : ∀ i, U ≤ dynamicUnipotent k A (ν i))
    (s : Finset κ) (hs : s.Nonempty) :
    ∃ c : Cocharacter k (Spec[k] A),
      (∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) c t) ∈ J) ∧
      P ≤ dynamicParabolic k A c ∧ U ≤ dynamicUnipotent k A c ∧
      (∀ i, ∀ t r : kˣ, cocharEval (k := k) c t * cocharEval (k := k) (ν i) r =
          cocharEval (k := k) (ν i) r * cocharEval (k := k) c t) ∧
      ∀ (x : A) (m : κ → ℤ), (∀ i ∈ s, IsWt (ν i) (m i) x) → IsWt c (∑ i ∈ s, m i) x := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => exact ⟨ν i, hJ i, hP i, hU i, h i, fun _ _ hx => by simpa using hx i (by simp)⟩
  | cons i s hi hs ih =>
    obtain ⟨c, hcJ, hcP, hcU, hc, hw⟩ := ih
    obtain ⟨e, he, hp, hu⟩ := exists_sum_of_commute c (ν i) (hc i)
    refine ⟨e, ?_, (le_inf hcP (hP i)).trans hp, (le_inf hcU (hU i)).trans hu, ?_, ?_⟩
    · intro t
      rw [he, map_mul]
      exact mul_mem (hcJ t) (hJ i t)
    · intro j t r
      rw [he, mul_assoc, h i j t r, ← mul_assoc, hc j t r, mul_assoc]
    · intro x m hx
      refine isWt_of_forall fun t => ?_
      rw [he, rightTransAlgHom_mul, AlgHom.comp_apply, (hx i (by simp)).rightTrans t, map_smul,
        (hw x m fun j hj => hx j (by simp [hj])).rightTrans t, smul_smul, Finset.sum_cons,
        zpow_add₀ t.ne_zero]

end WeightFiltration

end AlgebraicGeometry.GroupScheme
