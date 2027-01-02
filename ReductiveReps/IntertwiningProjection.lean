import ReductiveReps.Projection
import Mathlib.RepresentationTheory.Intertwining

/-! # Equivariant projections onto subrepresentations

A bundled version of `Representation.IsSemisimpleRepresentation.exists_projection`.
-/

namespace Representation

variable {k G V : Type*} [Monoid G] [Field k] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V}

/-- A subrepresentation of a semisimple representation admits an equivariant projection. -/
theorem IsSemisimpleRepresentation.exists_intertwiningProjection
    (h : ρ.IsSemisimpleRepresentation) (E : Subrepresentation ρ) :
    ∃ π : IntertwiningMap ρ ρ, LinearMap.IsProj E.toSubmodule π.toLinearMap := by
  obtain ⟨π, hm, hi, he⟩ := h.exists_projection E.toSubmodule
    (fun g _ hv => E.apply_mem_toSubmodule g hv)
  exact ⟨⟨π, fun g => LinearMap.ext (he g)⟩, hm, hi⟩

end Representation
