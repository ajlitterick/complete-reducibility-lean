/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.RootData.ExceptionalCartanData

/-!
# Levi (node-subset) subsystems of the exceptional Dynkin diagrams

Decidable combinatorics on the Cartan matrices `M` of the exceptional types, for subsets `S` of the
simple roots (nodes): the components of `S`, a classification of simply laced components by graph
invariants, and some explicit checks (among them the list of Levi subgroups of `E₈` all of whose simple factors have
rank at least `3`).

A node subset `S` is the base of the root subsystem of a standard Levi subgroup `L`, whose derived
group `L'` is semisimple with Dynkin diagram the induced subdiagram on `S`; its simple factors
correspond to the connected components of `S`.

All results are proved by `decide +kernel` on the explicit Bourbaki-ordered matrices.

* `nodeComponent`, `components`: connected components of a node subset.
* `simplyLacedType`: type (`A`, `D` or `E`) of a connected simply laced component of a subdiagram of
  an `E`-diagram, from the invariants (number of nodes, number of leaves, existence of two leaves
  at one node). This is a *classifier valid for subdiagrams of `E₆, E₇, E₈`* (trees with at most
  one branch node, whose arms are at most `1, 2, 4`); it is not claimed to classify arbitrary
  graphs.
* `levi_components_rank_ge_three_E8`: the node subsets of `E₈` all of whose components have at
  least `3` nodes have types `A₃, A₃A₃, A₃A₄, A₄, …, A₇, D₄, …, D₇, E₆, E₇, E₈`.
* `cartanMatrixE7_eq_submatrix_E8`, `cartanMatrixE6_eq_submatrix_E7`: `E₆ ⊂ E₇ ⊂ E₈` as the first
  nodes.
* `F₄`: connected `3`-subsets are the `B₃` and `C₃` bases, the small-subset analysis, and
  orthogonality of the highest short (long) root to the `B₃` (`C₃`) base.
-/

open Matrix Finset

namespace AlgebraicGeometry
namespace GroupScheme
namespace SimpleDynkinType

section Components

variable {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)

/-- Adjacency of distinct nodes in the Dynkin diagram of `M`. -/
def nodeAdj (i j : Fin n) : Bool := decide (i ≠ j ∧ M i j ≠ 0)

/-- One step of the connected-component closure inside the node subset `S`. -/
def reachStep (S C : Finset (Fin n)) : Finset (Fin n) :=
  C ∪ S.filter fun j => ∃ x ∈ C, nodeAdj M x j = true

/-- The connected component of `i` in the induced subdiagram on `S` (for `i ∈ S`). -/
def nodeComponent (S : Finset (Fin n)) (i : Fin n) : Finset (Fin n) :=
  (reachStep M S)^[n] {i}

/-- The connected components of the induced subdiagram on `S`. -/
def components (S : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  S.image (nodeComponent M S)

/-- Degree of `x` in the induced subdiagram on `C`. -/
def nodeDegree (C : Finset (Fin n)) (x : Fin n) : ℕ :=
  (C.filter fun y => nodeAdj M x y = true).card

/-- The type of a connected component of a simply laced subdiagram of an `E`-diagram, computed
from graph invariants: `A_m` for a path, `D_m` if there is a node adjacent to two leaves, and
otherwise `E_m` (`m = 6, 7, 8`). `none` for an unexpected shape. -/
def simplyLacedType (C : Finset (Fin n)) : Option SimpleDynkinType :=
  let leaves := C.filter fun x => nodeDegree M C x ≤ 1
  if leaves.card ≤ 2 then some (.A C.card)
  else if ∃ x ∈ C, 2 ≤ (leaves.filter fun y => nodeAdj M x y = true).card then some (.D C.card)
  else if C.card = 6 then some .E6
  else if C.card = 7 then some .E7
  else if C.card = 8 then some .E8
  else none

/-- The multiset of types of the components of `S`. -/
def leviTypes (S : Finset (Fin n)) : Multiset (Option SimpleDynkinType) :=
  (components M S).val.map (simplyLacedType M)

end Components

/-- The Levi types of `E₈`-node subsets, all of whose components have at least three nodes, in the
form of the list of multisets of types. -/
def leviTypesRankGeThree : List (Multiset (Option SimpleDynkinType)) :=
  [{some (.A 3)}, {some (.A 3), some (.A 3)}, {some (.A 3), some (.A 4)}, {some (.A 4)},
    {some (.A 5)}, {some (.A 6)}, {some (.A 7)}, {some (.D 4)}, {some (.D 5)}, {some (.D 6)},
    {some (.D 7)}, {some .E6}, {some .E7}, {some .E8}]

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

/-- `E₇` is the subdiagram of `E₈` on the first seven nodes. -/
theorem cartanMatrixE7_eq_submatrix_E8 :
    cartanMatrixE8.submatrix (Fin.castLE (by norm_num : 7 ≤ 8))
      (Fin.castLE (by norm_num : 7 ≤ 8)) = cartanMatrixE7 := by
  rw [cartanMatrixE8_eq, cartanMatrixE7_eq]; decide +kernel

/-- `E₆` is the subdiagram of `E₇` on the first six nodes. -/
theorem cartanMatrixE6_eq_submatrix_E7 :
    cartanMatrixE7.submatrix (Fin.castLE (by norm_num : 6 ≤ 7))
      (Fin.castLE (by norm_num : 6 ≤ 7)) = cartanMatrixE6 := by
  rw [cartanMatrixE7_eq, cartanMatrixE6_eq]; decide +kernel

/-- The node subsets of `E₈` consisting of the first `7` (resp. `6`) nodes have types `E₇`
(resp. `E₆`). -/
theorem leviTypes_E8_first_nodes :
    leviTypes cartanMatrixE8 (univ.filter fun i : Fin 8 => i.val < 7) = {some .E7} ∧
    leviTypes cartanMatrixE8 (univ.filter fun i : Fin 8 => i.val < 6) = {some .E6} := by
  rw [cartanMatrixE8_eq]; decide +kernel

/-! ### Type `F₄` -/

/-- The pairing `⟨β, α_i^∨⟩` of a root `β = ∑ c_j α_j` with the `i`-th simple coroot. -/
def coeffPairing {n : ℕ} (K : Matrix (Fin n) (Fin n) ℤ) (c : Fin n → ℤ) (i : Fin n) : ℤ :=
  ∑ j, c j * K j i

/-- The simple reflection `s_i` acting on root coefficient vectors. -/
def reflectCoeff {n : ℕ} (K : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) (c : Fin n → ℤ) : Fin n → ℤ :=
  Function.update c i (c i - coeffPairing K c i)

/-- The coefficient vector of the highest short root of `F₄` in the simple roots `α₁, …, α₄`
(`α₁, α₂` long), the dominant short root. -/
def highestShortRootCoeffF4 : Fin 4 → ℤ := ![1, 2, 3, 2]

/-- The highest long root of `F₄`, as an integer vector. -/
def highestLongRootCoeffF4 : Fin 4 → ℤ := fun i => (highestRootCoeffDataF4 i : ℤ)

/-- The squared length `(β, β)` of `β = ∑ c_i α_i` for the normalised form (long roots have
length `2`). -/
def normSqF4 (c : Fin 4 → ℤ) : ℚ :=
  ∑ i, ∑ j, (c i : ℚ) * (c j : ℚ) * gramOfCartan cartanMatrixF4 normalisedSymmetriserF4 i j

/-- The highest short root of `F₄` is a root (it is `s₄ s₃ s₂ s₃ s₁ s₂ s₃`-type word applied to
the simple root `α₄`, i.e. in the Weyl-group orbit of `α₄`), is short, and is dominant with
`⟨β, α_i^∨⟩ = δ_{i4}`; hence it is the highest short root. -/
theorem highestShortRoot_F4_isRoot :
    (([2, 1, 0, 2, 1, 2, 3] : List (Fin 4)).foldl
        (fun c i => reflectCoeff cartanMatrixF4 i c) ![0, 0, 0, 1]) = highestShortRootCoeffF4 ∧
    normSqF4 highestShortRootCoeffF4 = 1 ∧
    (∀ i, coeffPairing cartanMatrixF4 highestShortRootCoeffF4 i = if i = 3 then 1 else 0) := by
  rw [cartanMatrixF4_eq]
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · simp [normSqF4, highestShortRootCoeffF4, gramOfCartan, normalisedSymmetriserF4,
      cartanMatrixF4_eq, Fin.sum_univ_four]
    norm_num
  · intro i; fin_cases i <;> decide +kernel

/-- The highest long root of `F₄` has length `2` (is long) and is orthogonal exactly to the nodes
`α₂, α₃, α₄`. -/
theorem highestLongRoot_F4_pairing :
    normSqF4 highestLongRootCoeffF4 = 2 ∧
    (∀ i, coeffPairing cartanMatrixF4 highestLongRootCoeffF4 i = if i = 0 then 1 else 0) := by
  rw [cartanMatrixF4_eq]
  refine ⟨?_, ?_⟩
  · simp [normSqF4, highestLongRootCoeffF4, highestRootCoeffDataF4, gramOfCartan,
      normalisedSymmetriserF4, cartanMatrixF4_eq, Fin.sum_univ_four]
    norm_num
  · intro i; fin_cases i <;> decide +kernel

/-- **`F₄`, `B₃` case**: the highest short root
is orthogonal to the simple roots `α₁, α₂, α₃` (the base of the `B₃` Levi subsystem), hence to
every root of it. -/
theorem highestShortRoot_F4_orthogonal_B3 :
    ∀ i : Fin 4, i.val < 3 → coeffPairing cartanMatrixF4 highestShortRootCoeffF4 i = 0 := by
  intro i hi
  have := (highestShortRoot_F4_isRoot).2.2 i
  rw [this]; simp; omega

/-- **`F₄`, `C₃` case**: the highest long root is orthogonal to `α₂, α₃, α₄` (the base of the `C₃`
Levi subsystem), hence to every root of it. -/
theorem highestLongRoot_F4_orthogonal_C3 :
    ∀ i : Fin 4, 1 ≤ i.val → coeffPairing cartanMatrixF4 highestLongRootCoeffF4 i = 0 := by
  intro i hi
  have := (highestLongRoot_F4_pairing).2 i
  rw [this]; simp; omega

/-- The `B₃` Levi subsystem of `F₄` is on the nodes `0, 1, 2`: the first three nodes have the
Cartan matrix of `B₃`. -/
theorem cartanMatrix_B3_eq_submatrix_F4 :
    cartanMatrixF4.submatrix (Fin.castLE (by norm_num : 3 ≤ 4))
      (Fin.castLE (by norm_num : 3 ≤ 4)) = CartanMatrix.B 3 := by
  rw [cartanMatrixF4_eq]; decide +kernel

/-- The `C₃` Levi subsystem of `F₄` is on the nodes `1, 2, 3`, in the reversed order (Mathlib's
`C n` has its long root last). -/
theorem cartanMatrix_C3_eq_submatrix_F4 :
    cartanMatrixF4.submatrix (fun i : Fin 3 => Fin.succ (Fin.rev i))
      (fun i : Fin 3 => Fin.succ (Fin.rev i)) = CartanMatrix.C 3 := by
  rw [cartanMatrixF4_eq]; decide +kernel

/-- The connected node subsets of `F₄` with three nodes are exactly `{α₁,α₂,α₃}` (type `B₃`) and
`{α₂,α₃,α₄}` (type `C₃`). -/
theorem connected_three_subsets_F4 :
    ∀ S : Finset (Fin 4), S.card = 3 → (components cartanMatrixF4 S).card = 1 →
      S = {0, 1, 2} ∨ S = {1, 2, 3} := by
  rw [cartanMatrixF4_eq]; decide +kernel

/-- The Cartan entries at `(i, j)` are of type `A₂` (`-1, -1`) or `B₂` (product `2`). -/
def isA2OrB2Entries {n : ℕ} (K : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) : Bool :=
  decide ((K i j = -1 ∧ K j i = -1) ∨ K i j * K j i = 2)

/-- `C = {i, j}` with Cartan entries of type `A₂` or `B₂`. -/
def IsA2OrB2Pair {n : ℕ} (K : Matrix (Fin n) (Fin n) ℤ) (C : Finset (Fin n)) : Prop :=
  ∃ i j : Fin n, C = {i, j} ∧ isA2OrB2Entries K i j = true

instance {n : ℕ} (K : Matrix (Fin n) (Fin n) ℤ) (C : Finset (Fin n)) :
    Decidable (IsA2OrB2Pair K C) := by unfold IsA2OrB2Pair; infer_instance

/-- A node subset `S` of `F₄` of at most three nodes (that is, the base of a proper Levi
subsystem) with no component of size `3` and some component of size `2` has exactly one component
of size `2` and no other component of size `≥ 2`; that component is `{i, j}` with Cartan entries
of type `A₂` (`-1, -1`) or `B₂` (product `2`). -/
theorem small_levi_F4 :
    ∀ S : Finset (Fin 4), S ≠ univ → (∀ C ∈ components cartanMatrixF4 S, C.card ≠ 3) →
      (∃ C ∈ components cartanMatrixF4 S, C.card = 2) →
      S.card ≤ 3 ∧ ∃ C ∈ components cartanMatrixF4 S, C.card = 2 ∧
        (∀ D ∈ components cartanMatrixF4 S, D ≠ C → D.card = 1) ∧
        IsA2OrB2Pair cartanMatrixF4 C := by
  decide +kernel

end SimpleDynkinType
end GroupScheme
end AlgebraicGeometry
