import AlgGroups.Points

/-! # A point of a subgroup in three presentations -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme
open scoped MonoidalCategory MonObj

namespace Examples

universe u

variable {R A B T : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A]
  [CommRing B] [HopfAlgebra R B] [CommRing T] [Algebra R T]

/-- A scheme point belongs to the closed subgroup exactly when its algebra map
factors through the quotient. This works even when T has nilpotents. -/
theorem pointLifts (I : Ideal A) [I.IsHopfIdeal R] (x : WithConv (A →ₐ[R] T)) :
    affinePointsEquiv x ∈ (ClosedSubgroupScheme.ofHopfIdeal R A I).pointsSubgroup (Spec[R] T) ↔
      ∃ y, quotientPull R T I y = x := by
  rw [affinePointsEquiv_mem_pointsSubgroup_iff, ← quotientPull_range I]
  rfl

/-- A map of groups acts in the opposite direction on functions.
One can do the calculation with algebra maps and return to schemes. -/
theorem pushPoint (φ : Spec[R] A ⟶ Spec[R] B) [IsMonHom φ] (x : WithConv (A →ₐ[R] T)) :
    affinePointsEquiv (pullOnPoints T (comorph φ) x) =
      homPoints φ (Spec[R] T) (affinePointsEquiv x) := by
  simp only [affinePointsEquiv_pullOnPoints, ofBialgHom_comorph]

/-- The second round trip also simplifies inside a calculation. -/
theorem recoverFunctions (f : B →ₐc[R] A) (b : B) : comorph (ofBialgHom f) b = f b := by
  simp

/-- Inversion on algebra-valued points uses the antipode. -/
theorem inversePoint (x : WithConv (A →ₐ[R] T)) :
    (x⁻¹).ofConv = x.ofConv.comp (HopfAlgebra.antipodeAlgHom R A) :=
  convGroupGen_inv_ofConv x

/-- The same formula uses Mathlib's higher-priority instance when T = R. -/
theorem inverseBasePoint (x : WithConv (A →ₐ[R] R)) :
    (x⁻¹).ofConv = x.ofConv.comp (HopfAlgebra.antipodeAlgHom R A) := rfl

/-- Pass to the weaker class locally. -/
theorem linearOfReductive {k : Type u} [Field k] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    (hG : IsReductive k G) : IsLinearAlgebraicGroup G := by
  have := hG.isLinearAlgebraicGroup
  infer_instance

end Examples
