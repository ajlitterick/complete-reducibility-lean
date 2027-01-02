import ReductiveReps.Semisimplicity

/-! # Ordinary representations of monoids -/

open Representation

namespace Examples

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V}

/-- The projection is equivariant and fixes every vector of the subrepresentation. -/
theorem project (h : ρ.IsSemisimpleRepresentation) (W : Subrepresentation ρ) :
    ∃ π : IntertwiningMap ρ ρ, (∀ v, π v ∈ W.toSubmodule) ∧
      ∀ v ∈ W.toSubmodule, π v = v := by
  obtain ⟨π, hm, hi⟩ := h.exists_intertwiningProjection W
  exact ⟨π, hm, hi⟩

/-- In finite dimension the lattice of subrepresentations has both chain conditions. -/
theorem finiteLength [FiniteDimensional k V] :
    WellFoundedLT (Subrepresentation ρ) ∧ WellFoundedGT (Subrepresentation ρ) :=
  ⟨inferInstance, inferInstance⟩

/-- Averaging supplies an equivariant projection for the larger group. -/
theorem average {Γ : Type*} [Group Γ] {σ : Representation k Γ V}
    (N : Subgroup Γ) (hi : (N.index : k) ≠ 0) (h : (σ.restrict N).IsSemisimpleRepresentation)
    (W : Subrepresentation σ) :
    ∃ π : IntertwiningMap σ σ, LinearMap.IsProj W.toSubmodule π.toLinearMap :=
  (isSemisimpleRepresentation_of_index_ne_zero N hi h).exists_intertwiningProjection W

open AlgebraicGeometry.GroupScheme

-- Average over the cosets of D on Y/X, then lift a complement back to [X,Y].
theorem subquotientComplement {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    {ρ : Representation k G V} (X N Y : Subrepresentation ρ)
    (hXN : X ≤ N) (hNY : N ≤ Y) (D : Subgroup G) (hi : (D.index : k) ≠ 0)
    (h : ((subquotRep X Y).restrict D).IsSemisimpleRepresentation) :
    ∃ L : Subrepresentation ρ, N ⊓ L = X ∧ N ⊔ L = Y := by
  have hXY : (subquotRep X Y).IsSemisimpleRepresentation :=
    isSemisimpleRepresentation_of_index_ne_zero D hi h
  exact compl_of_isSemisimple hXY N hXN hNY

end Examples
