import ReductiveReps.Rational

/-! # Regular matrix coefficients and comodules -/

open AlgebraicGeometry.GroupScheme

namespace Examples

universe u v

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  {V : Type v} [AddCommGroup V] [Module k V]
  {ρ : Representation k (GPoints k A) V}

/-- Restriction along a morphism preserves rationality over any field. -/
theorem restrictRational {B : Type u} [CommRing B] [HopfAlgebra k B]
    (f : A →ₐc[k] B) (hρ : IsRational ρ) : IsRational (ρ.comp (kPointsPullHom f)) :=
  hρ.comp_pull f

/-- Recover a coaction. The reconstruction uses a basis and density of points. -/
theorem realiseByComodule [IsAlgClosed k] [Algebra.FiniteType k A] [IsReduced A]
    [FiniteDimensional k V] (hρ : IsRational ρ) :
    ∃ C : Comodule k A V, C.rep = ρ :=
  hρ.exists_comodule

end Examples
