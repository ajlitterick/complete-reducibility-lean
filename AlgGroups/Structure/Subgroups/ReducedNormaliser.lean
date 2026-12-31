import AlgGroups.Structure.Levi.LeviTorus

/-! # Reduced normalisers and centralisers on points

Normalisers and centralisers of a reduced closed subgroup on geometric points.
-/
open AlgebraicGeometry WithConv Subgroup
universe u
namespace AlgebraicGeometry.GroupScheme
variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
variable (K : Ideal A) [K.IsHopfIdeal k]
local notation:max "Z" => centraliserPoints k K
local notation:max "N" => normaliserPoints k K

variable [_root_.IsReduced (A ⧸ K)]

theorem normaliser_points_eq : N = normalizer (V K : Set (Pt A)) := by
  ext g
  rw [mem_normaliserPoints_iff,mem_normalizer_iff]
  simp only [mem_killSubgroup_iff]
  refine ⟨fun h x => ⟨fun hx => (h x hx).1,fun hx => ?_⟩,
    fun h x hx => ⟨(h x).mp hx,(h _).mpr ?_⟩⟩
  · simpa [mul_assoc] using (h _ hx).2
  · simpa [mul_assoc] using hx

theorem centraliser_points_eq : Z = centralizer (V K : Set (Pt A)) := by
  ext g
  rw [mem_centraliserPoints_iff,mem_centralizer_iff]
  exact ⟨fun h x hx => (mul_inv_eq_iff_eq_mul.mp (h x ((mem_killSubgroup_iff _ _).mp hx))).symm,
    fun h x hx => mul_inv_eq_iff_eq_mul.mpr (h x ((mem_killSubgroup_iff _ _).mpr hx)).symm⟩

end AlgebraicGeometry.GroupScheme

namespace AlgebraicGeometry.GroupScheme
variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I

theorem reduced_normaliser (I : Ideal A) [I.IsHopfIdeal k] [_root_.IsReduced (A ⧸ I)] :
    let J := vanishingIdeal k A (normaliserPoints k I)
    J ≤ I ∧ V J = normaliserPoints k I := by
  intro J
  have eq : V J = normaliserPoints k I := by
    ext x
    rw [mem_killSubgroup_iff]
    constructor
    · intro h
      exact (mem_killSubgroup_iff _ _).mpr fun a ha => h a
        ((mem_vanishingIdeal_iff k A _ _).mpr fun y hy =>
          (mem_killSubgroup_iff (normaliserIdeal k A I) _).mp hy a ha)
    · exact fun h a ha => (mem_vanishingIdeal_iff k A _ a).mp ha x h
  refine ⟨le_of_forall_killsIdeal (k := k) J I ?_,eq⟩
  intro x hx
  rw [← mem_killSubgroup_iff, eq, mem_normaliserPoints_iff]
  intro y hy
  simp only [← mem_killSubgroup_iff] at hx hy ⊢
  exact ⟨(V I).mul_mem ((V I).mul_mem hx hy) ((V I).inv_mem hx),
    (V I).mul_mem ((V I).mul_mem ((V I).inv_mem hx) hy) hx⟩

end AlgebraicGeometry.GroupScheme
