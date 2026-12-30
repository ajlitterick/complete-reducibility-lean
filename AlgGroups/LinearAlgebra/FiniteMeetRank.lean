import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Data.Finset.Card

/-! # Finite intersection witnesses in lattices with a numerical rank -/

namespace AlgebraicGeometry.GroupScheme

/-- Greedy extraction. Rank only has to drop on the strict steps
obtained by adjoining one of the prescribed conditions. -/
theorem exists_finite_inf_sInf_of_rank {α : Type*} [CompleteLattice α]
    (a : α) (D : Set α) (r : α → ℕ)
    (hr : ∀ s : Finset α, (s : Set α) ⊆ D → ∀ x ∈ D,
      ¬ a ⊓ sInf (s : Set α) ≤ x → r (a ⊓ (sInf (s : Set α) ⊓ x)) < r (a ⊓ sInf (s : Set α))) :
    ∃ s : Finset α, (s : Set α) ⊆ D ∧ a ⊓ sInf (s : Set α) = a ⊓ sInf D ∧
      s.card + r (a ⊓ sInf D) ≤ r a := by
  classical
  let Good (s : Finset α) := (s : Set α) ⊆ D ∧ s.card + r (a ⊓ sInf (s : Set α)) ≤ r a
  let E : Set ℕ := {n | ∃ s : Finset α, Good s ∧ n = r (a ⊓ sInf (s : Set α))}
  have he : E.Nonempty := ⟨_,∅,by simp [Good],rfl⟩
  obtain ⟨_,⟨s,⟨hs,hc⟩,rfl⟩,hm⟩ := wellFounded_lt.has_min E he
  have hle : a ⊓ sInf (s : Set α) ≤ a ⊓ sInf D := by
    refine le_inf inf_le_left (le_sInf ?_)
    intro x hx
    by_contra hn
    have hl := hr s hs x hx hn
    have hsi : r (a ⊓ sInf (↑(insert x s) : Set α)) < r (a ⊓ sInf (s : Set α)) := by
      rw [Finset.coe_insert,sInf_insert,inf_comm x]
      exact hl
    apply hm _ _ hsi
    refine ⟨insert x s,⟨?_,?_⟩,rfl⟩
    · rw [Finset.coe_insert]
      exact Set.insert_subset hx hs
    · have := Finset.card_insert_le x s
      omega
  have h := le_antisymm hle (inf_le_inf_left a (sInf_le_sInf hs))
  exact ⟨s,hs,h,h ▸ hc⟩

theorem exists_finite_sInf_of_rank {α : Type*} [CompleteLattice α]
    (D : Set α) (r : α → ℕ)
    (hr : ∀ s : Finset α, (s : Set α) ⊆ D → ∀ x ∈ D,
      ¬ sInf (s : Set α) ≤ x → r (sInf (s : Set α) ⊓ x) < r (sInf (s : Set α))) :
    ∃ s : Finset α, (s : Set α) ⊆ D ∧ sInf (s : Set α) = sInf D ∧
      s.card + r (sInf D) ≤ r ⊤ := by
  simpa only [top_inf_eq] using exists_finite_inf_sInf_of_rank ⊤ D r (by
    simpa only [top_inf_eq] using hr)

end AlgebraicGeometry.GroupScheme
