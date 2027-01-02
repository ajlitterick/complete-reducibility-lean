import AlgGroups.Isogenies

/-! # From finite kernel on geometric points to a finite scheme kernel -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme
open scoped MonoidalCategory MonObj

namespace Examples

universe u

variable {k A B : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  [CommRing B] [HopfAlgebra k B]

/-- Pointwise surjectivity is part of the isogeny hypothesis. -/
theorem liftPoint (f : B →ₐc[k] A) (h : IsIsogeny f) (y : GPoints k B) :
    ∃ x, pullOnPoints k f x = y := by
  rw [← kPointsPullHom_eq_pullOnPoints]
  exact h.surjective y

/-- Lift a scheme point via the equivalent calculation on algebra maps.
The chosen field need not be algebraically closed. -/
theorem liftSchemePoint (f : B →ₐc[k] A) (h : IsIsogeny f)
    (y : Points (Spec[k] B) (Spec[k] k)) :
    ∃ x, homPoints (ofBialgHom f) (Spec[k] k) x = y := by
  obtain ⟨z, rfl⟩ := (affinePointsEquiv (R := k) (A := B) (T := k)).surjective y
  obtain ⟨x, hx⟩ := liftPoint f h z
  exact ⟨affinePointsEquiv x, by rw [← affinePointsEquiv_pullOnPoints, hx]⟩

/-- Here the field is algebraically closed and the source group has finite type. -/
theorem finiteSchemeKernel [IsAlgClosed k] [Algebra.FiniteType k A]
    (f : B →ₐc[k] A) (h : IsIsogeny f) : Module.Finite k (A ⧸ kerIdeal f) :=
  finite_kernel f h.finite_ker

end Examples
