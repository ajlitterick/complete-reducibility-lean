import AlgGroups.ClassicalGroups

/-! # A quadratic form and its special orthogonal group -/

open AlgebraicGeometry AlgebraicGeometry.GroupScheme

namespace Examples

universe u

/-- Start with Mathlib's radical test, including in characteristic two. -/
theorem reductiveSO {k : Type u} [Field k] [IsAlgClosed k]
    {n : Type} [Fintype n] [DecidableEq n] (q : QuadraticForm k (n → k))
    (hq : q.radical = ⊥) : IsReductive k (Spec[k] (GLHopf k n ⧸ soIdeal k n q)) := by
  have hreg := (regularQuadratic_iff_radical_eq_bot q).mpr hq
  exact isReductive_so ((regularQuadratic_iff_isNonsingular q).mp hreg)

end Examples
