import AlgGroups.LinearAlgebra.Flags.PairedBases
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # A basis adapted to a chain of subspaces -/

open Module Submodule

universe u v

namespace Submodule

variable {k : Type u} [DivisionRing k] {V : Type v} [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] {F : Set (Submodule k V)}

lemma chain_finite (h : IsChain (· ≤ ·) F) : F.Finite := by
  refine Set.Finite.of_injOn (f := fun U : Submodule k V => finrank k U)
    (t := Set.Iic (finrank k V)) (fun W _ => W.finrank_le) ?_ (Set.finite_Iic _)
  intro U hu W hw he
  rcases h.total hu hw with hle|hle
  · exact eq_of_le_of_finrank_le hle he.ge
  · exact (eq_of_le_of_finrank_le hle he.le).symm

/-- Each member of the chain is spanned by the basis vectors it contains. -/
theorem exists_adapted_basis {ι : Type*} (a : Basis ι k V) (h : IsChain (· ≤ ·) F) :
    ∃ b : Basis ι k V, ∀ W ∈ F, W ≤ span k (Set.range b ∩ (W : Set V)) := by
  obtain ⟨b,hb⟩ := exists_pair_adapted_basis a (chain_finite h) h (chain_finite h) h
  exact ⟨b,fun W hw => hb W (.inl hw)⟩

end Submodule
