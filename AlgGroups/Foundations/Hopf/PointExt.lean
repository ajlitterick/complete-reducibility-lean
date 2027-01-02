import AlgGroups.Foundations.IdentityComponent

/-! # Detecting equality of regular functions on rational points -/

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- A regular function on a reduced affine group scheme which vanishes at all `k`-points is zero. -/
theorem eq_zero_of_forall_ofConv [Algebra.FiniteType k A] [_root_.IsReduced A] {a : A}
    (h : ∀ g : WithConv (A →ₐ[k] k), g.ofConv a = 0) : a = 0 :=
  (isNilpotent_of_forall_algHom_eq_zero (k := k) fun φ => h (WithConv.toConv φ)).eq_zero

/-- Regular functions on a reduced affine group scheme are determined by their values at the `k`-points. -/
theorem eq_of_forall_point [Algebra.FiniteType k A] [_root_.IsReduced A] {F F' : A}
    (h : ∀ g : WithConv (A →ₐ[k] k), g.ofConv F = g.ofConv F') : F = F' :=
  sub_eq_zero.1 (eq_zero_of_forall_ofConv (k := k) fun g => by rw [map_sub, h g, sub_self])

end AlgebraicGeometry.GroupScheme
