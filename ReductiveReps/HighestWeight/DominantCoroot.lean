/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.HighestWeight.Casimir
import ReductiveReps.HighestWeight.Premet

/-!
# Positive coroots and dominant weights

Let `G = Spec A` be connected reductive with maximal torus `T = Spec (A ⧸ I)`, and `b` a base of its roots.

* `exists_coroot_eq_sum`: the coroot of a positive root is a sum of simple coroots.
* `coroot_nonneg_of_dominant`, `isPos_of_coroot_pos`: a dominant weight takes values `≥ 0` on the coroots of positive roots.
* `coroot_twoRho_pos`: `2ρ` takes values `> 0` on them.
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct ReflectionParabolic RootPairing

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I} {b : (reductiveRootDatum I hred hT).Base}

/-- The coroot of a positive root is a sum of simple coroots. -/
theorem exists_coroot_eq_sum {i : rootSet I hT.isTorus} (hi : b.IsPos i) : ∃ c : b.support → ℤ, (∀ j, 0 ≤ c j) ∧
    ∀ x, (weylRootDatum I hred hT).coroot i.1 x = ∑ j, c j * (weylRootDatum I hred hT).coroot j.1.1 x := by
  have := finite_rootSet_subtype I hT
  have := isReduced_reductiveRootDatum I hred hT
  refine ⟨corootCoeff b i, corootCoeff_nonneg_of_isPos b hi, fun x => ?_⟩
  have h1 := DFunLike.congr_fun (coroot_eq_sum_corootCoeff b i) x
  refine h1.trans ?_
  rw [AddMonoidHom.finsetSum_apply]
  rfl

theorem coroot_nonneg_of_dominant {lam : CharLattice k I} (h : Dominant b lam) {i : rootSet I hT.isTorus} (hi : b.IsPos i) :
    0 ≤ (weylRootDatum I hred hT).coroot i.1 lam := by
  obtain ⟨c, hc, hc'⟩ := exists_coroot_eq_sum (hred := hred) hi
  rw [hc']
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hc j) (h j.1 j.2)

theorem isPos_of_coroot_pos {lam : CharLattice k I} (h : Dominant b lam) {i : rootSet I hT.isTorus} (hi : 0 < (weylRootDatum I hred hT).coroot i.1 lam) :
    b.IsPos i := by
  refine (isPos_or_neg i).resolve_right fun h1 => ?_
  have h2 := coroot_nonneg_of_dominant h h1
  rw [coroot_neg_apply i.2] at h2
  omega

theorem coroot_twoRho_pos {i : rootSet I hT.isTorus} (hi : b.IsPos i) : 0 < (weylRootDatum I hred hT).coroot i.1 (twoRho b) := by
  obtain ⟨c, hc, hc'⟩ := exists_coroot_eq_sum (hred := hred) hi
  refine lt_of_le_of_ne (coroot_nonneg_of_dominant (fun j hj => by rw [coroot_twoRho hj]; norm_num) hi) fun h => ?_
  rw [hc'] at h
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hc j) (by rw [coroot_twoRho j.2]; norm_num)).1 h.symm
  have h2 := (weylRootDatum I hred hT).coroot_self i.2
  rw [hc', Finset.sum_eq_zero fun j hj => ?_] at h2
  · omega
  · have h3 := h1 j hj
    rw [coroot_twoRho j.2] at h3
    rw [show c j = 0 by omega, zero_mul]

end GroupScheme
end AlgebraicGeometry
