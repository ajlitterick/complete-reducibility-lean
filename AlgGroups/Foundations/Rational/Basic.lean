import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-! # Rational representations on points

Rationality here means that each matrix coefficient is the evaluation of a
regular function at every ground-field point. To recover a comodule, see
`AlgGroups.Foundations.Rational.Comodule` for the field and group hypotheses.
-/

universe u v

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A]
variable {V : Type v} [AddCommGroup V] [Module k V]

/-- The matrix coefficients of `ρ` are regular functions on `G`. -/
def IsRational (ρ : Representation k (WithConv (A →ₐ[k] k)) V) : Prop :=
  ∀ (f : Module.Dual k V) (v : V), ∃ a : A, ∀ g, f (ρ g v) = g.ofConv a

end AlgebraicGeometry.GroupScheme
