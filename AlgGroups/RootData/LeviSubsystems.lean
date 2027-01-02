/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.RootData.LeviSubdiagrams

/-!
# Levi subsystems of E₈ with all components of rank at least three

`levi_components_rank_ge_three_E8` checks the possible types of all nonempty
subsets of the simple roots subject to this rank condition.
`exists_levi_types_E8` supplies a subset for each type on the list.

Use `AlgGroups.RootData.LeviSubdiagrams` for the underlying definitions, the
Cartan submatrix identities and the `F₄` calculations without this enumeration.
-/

open Matrix Finset

namespace AlgebraicGeometry
namespace GroupScheme
namespace SimpleDynkinType

-- Split the 256 subsets into eight disjoint classes by membership of
-- the first three nodes. Each class is checked in a separate declaration.
private def checkE8 (a b c : Bool) : Prop :=
  ∀ S : Finset (Fin 8), decide (0 ∈ S) = a → decide (1 ∈ S) = b →
    decide (2 ∈ S) = c → S.Nonempty → (∀ C ∈ components cartanMatrixE8 S, 3 ≤ C.card) →
      leviTypes cartanMatrixE8 S ∈ leviTypesRankGeThree

private theorem checkE8_000 : checkE8 false false false := by
  unfold checkE8
  rw [cartanMatrixE8_eq]
  decide +kernel

private theorem checkE8_001 : checkE8 false false true := by
  unfold checkE8
  rw [cartanMatrixE8_eq]
  decide +kernel

private theorem checkE8_010 : checkE8 false true false := by
  unfold checkE8
  rw [cartanMatrixE8_eq]
  decide +kernel

private theorem checkE8_011 : checkE8 false true true := by
  unfold checkE8
  rw [cartanMatrixE8_eq]
  decide +kernel

private theorem checkE8_100 : checkE8 true false false := by
  unfold checkE8
  rw [cartanMatrixE8_eq]
  decide +kernel

private theorem checkE8_101 : checkE8 true false true := by
  unfold checkE8
  rw [cartanMatrixE8_eq]
  decide +kernel

private theorem checkE8_110 : checkE8 true true false := by
  unfold checkE8
  rw [cartanMatrixE8_eq]
  decide +kernel

private theorem checkE8_111 : checkE8 true true true := by
  unfold checkE8
  rw [cartanMatrixE8_eq]
  decide +kernel

/-- **Levi subgroups of `E₈` with all factors of rank at least `3`**: a nonempty node subset of `E₈` (Bourbaki order) all of whose connected components have at
least `3` nodes has type `A₃`, `A₃A₃`, `A₃A₄`, `A₄`, `A₅`, `A₆`, `A₇`, `D₄`, `D₅`, `D₆`, `D₇`,
`E₆`, `E₇` or `E₈`. (The list is exact: it omits nothing that occurs and contains nothing
that does not; the latter is the content of `exists_levi_types_E8` below.) -/
theorem levi_components_rank_ge_three_E8 :
    ∀ S : Finset (Fin 8), S.Nonempty → (∀ C ∈ components cartanMatrixE8 S, 3 ≤ C.card) →
      leviTypes cartanMatrixE8 S ∈ leviTypesRankGeThree := by
  intro S
  generalize ha : decide (0 ∈ S) = a
  generalize hb : decide (1 ∈ S) = b
  generalize hc : decide (2 ∈ S) = c
  revert S
  cases a <;> cases b <;> cases c
  · exact checkE8_000
  · exact checkE8_001
  · exact checkE8_010
  · exact checkE8_011
  · exact checkE8_100
  · exact checkE8_101
  · exact checkE8_110
  · exact checkE8_111

/-- Every type in the list actually occurs (witnessing node subsets in Bourbaki order). -/
theorem exists_levi_types_E8 :
    ∀ T ∈ leviTypesRankGeThree, ∃ S : Finset (Fin 8), S.Nonempty ∧
      (∀ C ∈ components cartanMatrixE8 S, 3 ≤ C.card) ∧ leviTypes cartanMatrixE8 S = T := by
  -- Witnesses in the order of the list avoid repeated searches over
  -- all 256 possible node subsets.
  let samples : List (Finset (Fin 8)) :=
    [{0, 2, 3}, {0, 2, 3, 5, 6, 7}, {0, 1, 2, 3, 5, 6, 7},
     {0, 2, 3, 4}, {0, 2, 3, 4, 5}, {0, 2, 3, 4, 5, 6}, {0, 2, 3, 4, 5, 6, 7},
     {1, 2, 3, 4}, {1, 2, 3, 4, 5}, {1, 2, 3, 4, 5, 6}, {1, 2, 3, 4, 5, 6, 7},
     {0, 1, 2, 3, 4, 5}, {0, 1, 2, 3, 4, 5, 6}, univ]
  have he : samples.map (leviTypes cartanMatrixE8) = leviTypesRankGeThree ∧
      ∀ S ∈ samples, S.Nonempty ∧ ∀ C ∈ components cartanMatrixE8 S, 3 ≤ C.card := by
    rw [cartanMatrixE8_eq]
    unfold samples
    decide +kernel
  rw [← he.1]
  intro T ht
  obtain ⟨S, hs, rfl⟩ := List.mem_map.mp ht
  exact ⟨S, (he.2 S hs).1, (he.2 S hs).2, rfl⟩

end SimpleDynkinType
end GroupScheme
end AlgebraicGeometry
