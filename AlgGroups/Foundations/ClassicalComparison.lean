import AlgGroups.LinearAlgebra.Classical.ClassicalForm
import AlgGroups.Foundations.ClassicalForms

/-! # The two nonsingularity tests for a quadratic form

Both tests exclude singular vectors in the polar radical. The equivalence
also holds in characteristic two.
-/

namespace AlgebraicGeometry.GroupScheme

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Relate the pointwise test used with classical forms to the group scheme convention. -/
theorem regularQuadratic_iff_isNonsingular (Q : QuadraticForm k V) :
    RegularQuadratic Q ↔ Q.IsNonsingular :=
  ⟨fun h x hx hp => h x hx fun y => by rw [hp]; rfl,
   fun h x hx hp => h x hx (LinearMap.ext hp)⟩

/-- Express the pointwise test in terms of Mathlib's quadratic radical. -/
theorem regularQuadratic_iff_radical_eq_bot (Q : QuadraticForm k V) :
    RegularQuadratic Q ↔ Q.radical = ⊥ :=
  (regularQuadratic_iff_isNonsingular Q).trans (QuadraticMap.isNonsingular_iff_radical_eq_bot Q)

end AlgebraicGeometry.GroupScheme
