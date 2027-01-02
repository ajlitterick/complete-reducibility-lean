import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RepresentationTheory.Basic

/-! # Descending a representation through a surjective group homomorphism

Mathlib's `Representation.ofQuotient` gives the representation on the quotient by
the kernel. Transport along the first isomorphism theorem gives an action of the
specified target. See `rational_quotient` for the separate rationality statement.
-/

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] {V : Type u} [AddCommGroup V] [Module k V]

/-- A representation of a group that is trivial on the kernel of a surjection
factors through the target. -/
theorem point_quotient_representation {D Q : Type u} [Group D] [Group Q]
    (q : D →* Q) (hs : Function.Surjective q)
    (ρ : Representation k D V) (hk : ∀ g ∈ q.ker, ρ g = 1) :
    ∃ σ : Representation k Q V, ∀ g, σ (q g) = ρ g := by
  have : Representation.IsTrivial (ρ.comp q.ker.subtype) := ⟨fun g => hk g g.property⟩
  let e := QuotientGroup.quotientKerEquivOfSurjective q hs
  refine ⟨(ρ.ofQuotient q.ker).comp e.symm.toMonoidHom, fun g => ?_⟩
  exact congrArg (ρ.ofQuotient q.ker) (e.symm_apply_apply (QuotientGroup.mk g))

end AlgebraicGeometry.GroupScheme
