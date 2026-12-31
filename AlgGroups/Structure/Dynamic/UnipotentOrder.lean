/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Dynamic.LimitSubgroups

/-! # Reversing inclusions of R-parabolics

The unipotent factors are antitone even for disconnected reductive
groups. Use the limit retraction on the smaller parabolic and a Levi of
the larger one containing the Levi of the smaller one.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  {c d : Cocharacter k (Spec[k] A)}

/-- The unipotent radical of the larger R-parabolic lies in the
unipotent radical of the smaller. -/
theorem dynamicUnipotent_antitone (hG : IsReductive k (Spec[k] A))
    (h : dynamicParabolic k A c ≤ dynamicParabolic k A d) :
    dynamicUnipotent k A d ≤ dynamicUnipotent k A c := by
  have := finiteType_of_isReductive hG
  have := isReduced_of_isReductive hG
  obtain ⟨u, hu, hcomm⟩ := exists_cocharConj_in_levi_of_le c d fun x hx =>
    (mem_dynamicParabolic_mapMulEquiv_iff k A _ _).mp
      (h ((mem_dynamicParabolic_mapMulEquiv_iff k A _ _).mpr hx))
  have hm := (mem_dynamicParabolic_mapMulEquiv_iff k A _ _).mpr hu
  have hd : CocharFactorsThrough (dynamicLeviIdeal k A c) (cocharConj u d) :=
    (cocharFactorsThrough_iff_forall_cocharEval _ _).mpr fun t =>
      (killsIdeal_dynamicLeviIdeal_iff_commute _ _).mpr fun s => hcomm s t
  have hl := dynamicLevi_le_of_dynamicParabolic_le hG hd
    (h.trans (dynamicParabolic_conj_of_mem k A d hm).ge)
  intro x hx
  have hp := BMR.dynamicUnipotent_le_of_dynamicParabolic_le hG _ _ h hx
  let y : dynamicParabolic k A c := ⟨x, hp⟩
  have hy : limitMap k A c y ∈ dynamicUnipotent k A d := by
    rw [← dynamicUnipotentScheme_pointsSubgroup]
    refine limitMap_mem_pointsSubgroup_of_conj c y fun t => ?_
    rw [dynamicUnipotentScheme_pointsSubgroup]
    exact dynamicUnipotent_normal_in_parabolic k A d
      (h ((killsIdeal_parabolic_iff_mem _ _).mp
        ((cocharFactorsThrough_iff_forall_cocharEval _ _).mp
          (cocharFactorsThrough_dynamicParabolicIdeal c) t))) hx
  have h1 : (Spec.mapMulEquiv u)⁻¹ * limitMap k A c y * Spec.mapMulEquiv u ∈
      dynamicLevi k A d ⊓ dynamicUnipotent k A d := by
    rw [Subgroup.mem_inf]
    refine ⟨?_, by simpa only [inv_inv] using
      dynamicUnipotent_normal_in_parabolic k A d (inv_mem hm) hy⟩
    rw [← mem_dynamicLevi_conj_iff]
    exact hl (limitMap_mem_dynamicLevi k A c y)
  rw [dynamicLevi_inf_dynamicUnipotent, Subgroup.mem_bot] at h1
  refine (mem_dynamicUnipotent_iff k A c _).mpr ⟨hp, ?_⟩
  have he := congrArg (fun z => Spec.mapMulEquiv u * z * (Spec.mapMulEquiv u)⁻¹) h1
  simpa only [mul_assoc, mul_inv_cancel, mul_inv_cancel_left, mul_one] using he

omit [IsAlgClosed k] in
/-- On a subgroup transported into the Levi by u⁻¹ the coordinate
formula for conjugation agrees with the zero-weight projection. -/
theorem conjugation_agrees_with_dynCoeff_apply {u x : WithConv (A →ₐ[k] k)}
    (hu : Spec.mapMulEquiv u ∈ dynamicUnipotent k A d)
    (h : (Spec.mapMulEquiv u)⁻¹ * Spec.mapMulEquiv x * Spec.mapMulEquiv u ∈ dynamicLevi k A d)
    (a : A) : (u⁻¹ * x * u).ofConv a = x.ofConv (dynCoeff k d 0 a) := by
  have hp : Spec.mapMulEquiv x ∈ dynamicParabolic k A d := by
    have hm := dynamicUnipotent_le_dynamicParabolic k A _ hu
    have he := (dynamicParabolic k A d).mul_mem hm
      ((dynamicParabolic k A d).mul_mem (dynamicLevi_le_dynamicParabolic k A d h)
        ((dynamicParabolic k A d).inv_mem hm))
    simp only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] at he
    exact he
  obtain ⟨z, hz, he⟩ := CommutingCocharacters.limitMap_mapMulEquiv k A d
    x ((mem_dynamicParabolic_mapMulEquiv_iff k A _ _).mp hp)
  have ht : u⁻¹ * x * u = z := by
    apply (Spec.mapMulEquiv (R := k) (S := A) (T := k)).injective
    rw [map_mul, map_mul, map_inv]
    exact (limitMap_eq_conj_of_mem_conj_levi d ⟨_, hp⟩ hu h).symm.trans he
  rw [ht, hz]

end AlgebraicGeometry.GroupScheme
