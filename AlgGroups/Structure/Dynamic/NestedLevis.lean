/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Dynamic.ReductiveIntersection
import AlgGroups.Structure.Dynamic.ParabolicsInParabolic

/-! # Commuting cocharacters for nested parabolics -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {P Q S : Subgroup (Points (Spec[k] A) (baseSpec k))}

/-- For commuting cocharacters, inclusion of the parabolics implies
inclusion of the corresponding Levi subgroups. -/
theorem dynamicLevi_le_of_dynamicParabolic_le (hG : IsReductive k (Spec[k] A))
    {c d : Cocharacter k (Spec[k] A)}
    (hd : CocharFactorsThrough (dynamicLeviIdeal k A c) d)
    (h : dynamicParabolic k A c ≤ dynamicParabolic k A d) :
    dynamicLevi k A c ≤ dynamicLevi k A d := by
  rw [← dynamicLeviScheme_pointsSubgroup]
  apply le_dynamicLevi_of_reductive_of_cocharFactorsThrough _
    (isReductive_dynamicLevi_of_isReductive hG c) d hd
  change (dynamicLeviScheme k A c).pointsSubgroup _ ≤ _
  rw [dynamicLeviScheme_pointsSubgroup]
  exact (dynamicLevi_le_dynamicParabolic k A c).trans h

/-- Choose a conjugate of the *larger* defining cocharacter, fixing
the smaller defining cocharacter. The subgroup need only be reduced. -/
theorem exists_cocharConj_in_levi_of_le [Algebra.FiniteType k A] [_root_.IsReduced A]
    (c d : Cocharacter k (Spec[k] A)) (h : parSubgroup k k c ≤ parSubgroup k k d) :
    ∃ u ∈ parSubgroup k k d, ∀ s t : kˣ,
      cocharEval (k := k) c s * cocharEval (k := k) (cocharConj u d) t =
        cocharEval (k := k) (cocharConj u d) t * cocharEval (k := k) c s := by
  obtain ⟨u, hu, hcomm⟩ := BMR.exists_killsIdeal_unipotent_commute d c (fun g hg => by
    rw [killsIdeal_parabolic_iff] at hg ⊢
    exact h hg)
  refine ⟨u, (killsIdeal_parabolic_iff k _).mp fun a ha =>
    hu a (dynamicParabolicIdeal_le_dynamicUnipotentIdeal k A d ha), fun s t => ?_⟩
  have he := hcomm t s
  rw [cocharEval_cocharConj, inv_inv] at he
  rw [cocharEval_cocharConj]
  have eq := congrArg (fun z => u * z * u⁻¹) he.symm
  simpa only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left, mul_inv_cancel, mul_one] using eq

theorem CocharFactorsThrough.levi_symm {c d : Cocharacter k (Spec[k] A)}
    (hd : CocharFactorsThrough (dynamicLeviIdeal k A c) d) :
    CocharFactorsThrough (dynamicLeviIdeal k A d) c := by
  simp only [cocharFactorsThrough_iff_forall_cocharEval, killsIdeal_dynamicLeviIdeal_iff_commute] at *
  exact fun s t => (hd t s).symm

variable {c d : Cocharacter k (Spec[k] A)}

/-- Two commuting cocharacters representing the same parabolic give
the same Levi. -/
theorem dynamicLevi_eq_of_commute_of_parabolic_eq (hG : IsReductive k (Spec[k] A))
    (hc : CocharFactorsThrough (dynamicLeviIdeal k A c) d)
    (hp : dynamicParabolic k A c = dynamicParabolic k A d) :
    dynamicLevi k A c = dynamicLevi k A d :=
  le_antisymm (dynamicLevi_le_of_dynamicParabolic_le hG hc hp.le)
    (dynamicLevi_le_of_dynamicParabolic_le hG hc.levi_symm hp.ge)

/-- Conjugation inside a Levi preserves factorization into it. -/
theorem CocharFactorsThrough.conj_in_levi
    (hd : CocharFactorsThrough (dynamicLeviIdeal k A c) d)
    {g : Points (Spec[k] A) (baseSpec k)} (hg : g ∈ dynamicLevi k A c) :
    CocharFactorsThrough (dynamicLeviIdeal k A c)
      (Cocharacter.conj k ((baseSpecIsoUnit k).inv ≫ g) d) := by
  obtain ⟨y, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective g
  rw [cocharFactorsThrough_iff_forall_cocharEval] at hd ⊢
  intro t
  change KillsIdeal k A _ (cocharEval (k := k) (cocharConj y d) t)
  rw [cocharEval_cocharConj, killsIdeal_levi_iff_mem, map_mul, map_mul, map_inv]
  exact mul_mem (mul_mem hg ((killsIdeal_levi_iff_mem c _).mp (hd t))) (inv_mem hg)

end AlgebraicGeometry.GroupScheme
