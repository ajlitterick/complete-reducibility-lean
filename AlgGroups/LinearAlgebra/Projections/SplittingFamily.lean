import AlgGroups.LinearAlgebra.Flags.PairedBases
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! # Simultaneously splitting subspaces along a prescribed summand -/

namespace Submodule

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    {F D E B : Set (Submodule R V)} {f g : V →ₗ[R] V}
    {U W Y Z : Submodule R V}

/-- Every member of the family is the sum of its intersections with
the two summands. Use in conjunction with IsCompl U W. -/
def SplitsAcross (F : Set (Submodule R V)) (U W : Submodule R V) : Prop :=
  ∀ Y ∈ F, (Y ⊓ U) ⊔ (Y ⊓ W) = Y

lemma SplitsAcross.symm (h : SplitsAcross F U W) : SplitsAcross F W U := by
  intro Y hy
  rw [sup_comm,h Y hy]

section VectorSpaces

variable {k E I : Type*} [DivisionRing k] [AddCommGroup E] [Module k E]
    {A : Set (Submodule k E)} {X : Submodule k E}

/-- Take the span of the remaining basis vectors. This works for
infinite families if a simultaneous basis is available. -/
theorem complement_of_common_basis (b : Module.Basis I k E)
    (hx : SpansInside (Set.range b) X)
    (ha : ∀ Y ∈ A, SpansInside (Set.range b) Y) :
    ∃ W, IsCompl X W ∧ SplitsAcross A X W := by
  let s := b ⁻¹' (X : Set E)
  have he : X = span k (b '' s) := by
    refine le_antisymm ?_ (span_le.mpr (Set.image_preimage_subset _ _))
    unfold s
    rw [Set.image_preimage_eq_range_inter]
    exact hx
  refine ⟨span k (b '' sᶜ),?_,?_⟩
  · rw [he]
    exact b.linearIndependent.isCompl_span_image b.span_eq isCompl_compl
  intro Y hy
  refine le_antisymm (sup_le inf_le_left inf_le_left) ((ha Y hy).trans (span_le.mpr ?_))
  rintro _ ⟨⟨i,rfl⟩,hi⟩
  by_cases h : b i ∈ X
  · exact mem_sup_left ⟨hi,h⟩
  exact mem_sup_right ⟨hi,subset_span ⟨i,h,rfl⟩⟩

theorem exists_complement_splitting (X : Submodule k E) (hf : A.Finite)
    (hc : IsChain (· ≤ ·) A) : ∃ W, IsCompl X W ∧ SplitsAcross A X W := by
  obtain ⟨b,hb⟩ := exists_pair_adapted_basis (Module.Free.chooseBasis k E) hf hc
    (Set.finite_singleton X) (by simp)
  exact complement_of_common_basis b (hb X (.inr rfl)) (fun Y hy => hb _ (.inl hy))

end VectorSpaces

end Submodule
