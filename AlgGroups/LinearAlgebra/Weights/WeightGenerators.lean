import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.BigOperators.Pi

/-! # Detecting families and common kernels for integral weights -/

namespace AlgebraicGeometry.GroupScheme.«GL»

variable {α : Type*}

/-- Generators only have to span rationally. We use the dual
characterization to avoid rational matrices or normal forms. -/
structure WeightGenerators (W : AddSubgroup (α → ℤ)) (C : List (α → ℤ)) : Prop where
  mem : ∀ w ∈ C, w ∈ W
  detect : ∀ f : (α → ℤ) →+ ℤ, (∀ w ∈ C, f w = 0) → ∀ w ∈ W, f w = 0

/-- Used both for differences of coordinates and for arbitrary input
relations. -/
def weightKernel (R : List ((α → ℤ) →+ ℤ)) : AddSubgroup (α → ℤ) where
  carrier := {w | ∀ f ∈ R, f w = 0}
  zero_mem' _ _ := map_zero _
  add_mem' hx hy f hf := by rw [map_add,hx f hf,hy f hf,add_zero]
  neg_mem' hx f hf := by rw [map_neg,hx f hf,neg_zero]

end AlgebraicGeometry.GroupScheme.«GL»
