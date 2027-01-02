import AlgGroups.LieAlgebras

/-! # Fixed vectors and conjugation over the dual numbers -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme
open scoped MonoidalCategory MonObj

namespace Examples

universe u

/-- Carry a fixed point calculation on derivations to the tangent group. -/
theorem tangentFixed {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
    (g : WithConv (A →ₐ[k] k)) (D : PointDerivation k A) (h : Ad g D = D) :
    TangentGroup.adjoint k _ (Spec.mapMulEquiv (R := k) (S := A) (T := k) g)
        (affineTangentGroupEquiv k A (Multiplicative.ofAdd D)) =
      affineTangentGroupEquiv k A (Multiplicative.ofAdd D) := by
  rw [← affineTangentGroupEquiv_Ad, h]

end Examples
