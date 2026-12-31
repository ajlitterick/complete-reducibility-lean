/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Dynamic.OpenCellFactorization
import AlgGroups.Structure.Dynamic.HopfRestriction
import AlgGroups.Structure.Dynamic.NestedLevis

/-! # Open cell factorisation within an arbitrary closed subgroup -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {P Q H : Subgroup (Points (Spec[k] A) (baseSpec k))}

/-- A reduced Hopf quotient with exactly the given k-points.
No claim about equality of the subgroup schemes is made. -/
theorem ClosedSubgroupScheme.exists_reduced_ideal_points (K : ClosedSubgroupScheme (Spec[k] A)) :
    ∃ (I : Ideal A) (_ : I.IsHopfIdeal k), _root_.IsReduced (A ⧸ I) ∧
      (ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup (baseSpec k) =
        K.pointsSubgroup (baseSpec k) := by
  let I := vanishingIdeal k A ((K.pointsSubgroup (baseSpec k)).comap
    (affinePointsEquiv (R := k) (A := A) (T := k)).toMonoidHom)
  refine ⟨I, inferInstance, inferInstance, ?_⟩
  obtain ⟨J, hJ, h₁, h₂⟩ := K.exists_ofHopfIdeal_equiv
  ext x
  obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective x
  constructor
  · intro hx
    apply ClosedSubgroupScheme.pointsSubgroup_mono h₂
    apply (mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal J g).mpr
    exact fun a ha => (mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal I g).mp hx a
      (fun y hy => (mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal J y).mp
        (ClosedSubgroupScheme.pointsSubgroup_mono h₁ _ hy) a ha)
  · exact fun hx => (mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal I g).mpr
      (fun _ ha => ha g hx)

variable [IsAlgClosed k]

/-- Factor inside K, even if K itself is nonreduced. The order is
chosen for use on a conjugator u with u⁻¹ H u inside a Levi. -/
theorem exists_relative_cell_factorization [Algebra.FiniteType k A]
    (c d : Cocharacter k K.carrier)
    (hd : CocharFactorsThrough (dynamicLeviIdeal k A (K.cocharacter k c)) (K.cocharacter k d))
    {u : Points (Spec[k] A) (baseSpec k)}
    (hk : u ∈ K.pointsSubgroup (baseSpec k)) (hu : u ∈ dynamicUnipotent k A (K.cocharacter k c)) :
    ∃ a ∈ K.pointsSubgroup (baseSpec k), a ∈ dynamicParabolic k A (K.cocharacter k d) ∧
      ∃ b ∈ K.pointsSubgroup (baseSpec k), b ∈ dynamicParabolic k A (K.cocharacter k d).neg ∧
        u = a * b := by
  obtain ⟨J, hJ, hred, he⟩ := K.exists_reduced_ideal_points
  have : Algebra.FiniteType k (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
  have hf (e : Cocharacter k K.carrier) : CocharFactorsThrough J (K.cocharacter k e) := by
    apply (cocharFactorsThrough_iff_forall_cocharEval _ _).mpr
    intro t
    exact (mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal J _).mp
      (he.ge (mapMulEquiv_cocharEval_mem K e t))
  let f := hopfQuotientPoints (k := k) J
  have hr : f.range = K.pointsSubgroup (baseSpec k) := (hopfQuotientPoints_range J).trans he
  obtain ⟨x, rfl⟩ := hr.ge hk
  have hx : x ∈ dynamicUnipotent k (A ⧸ J) (cocharRestrict J _ (hf c)) := by
    rw [← comap_dynamicUnipotent]
    exact hu
  have hdc := (cocharFactorsThrough_dynamicLevi_cocharRestrict_iff J (hf d) (hf c)).mpr hd.levi_symm
  obtain ⟨b, hb, a, ha, hx'⟩ := dynamicUnipotent_exists_cell_factorization _ _ hdc (inv_mem hx)
  have hmem (z) : f z ∈ K.pointsSubgroup (baseSpec k) := hr.le ⟨z, rfl⟩
  refine ⟨(f a)⁻¹, inv_mem (hmem _), inv_mem ?_, (f b)⁻¹, inv_mem (hmem _), inv_mem ?_, ?_⟩
  · rw [← comap_dynamicParabolic] at ha
    exact ha
  · have hb' := dynamicUnipotent_le_dynamicParabolic _ _ _ hb
    rw [← cocharRestrict_neg J _ (hf d), ← comap_dynamicParabolic] at hb'
    exact hb'
  · rw [← mul_inv_rev, ← map_mul, ← hx', map_inv, inv_inv]

end AlgebraicGeometry.GroupScheme
