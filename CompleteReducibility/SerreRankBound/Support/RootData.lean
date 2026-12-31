/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.SmallModules.RootData

/-!
# The exceptional root systems as lists of integers

The roots of the types `E₆`, `E₇`, `E₈` and `F₄` as lists of vectors of labels, for computations in the kernel. The Cartan matrices are given by the data
`IntVector.datE6`, `datE7`, `datE8`, `datF4` of `ReductiveReps.SmallModules.RootData`.

* `SerreBound.cf D r j l`: `d` times the coefficient of `α_j` in the element of the root lattice with labels `l`.
* `SerreBound.RootList D r L N`: `L` is the list of roots, and for each `j` and `m > 0` at most `N` roots have a given positive `α_j`-coefficient. The number `N` is `20`, `35`, `64`
  and `14` for the types `E₆`, `E₇`, `E₈` and `F₄` (`rootList_E6`, `rootList_E7`, `rootList_E8`, `rootList_F4`).
-/

namespace AlgebraicGeometry
namespace GroupScheme

namespace SerreRankBound

namespace E8Level

open IntVector IntVector.Dat

section Compute
set_option maxRecDepth 100000

theorem compute_simple : ∀ i : Fin 8, List.ofFn (datE8.cart 8 i) ∈ orbitE8 := by decide +kernel

theorem compute_refl : ∀ l ∈ orbitE8, ∀ i : Fin 8, List.ofFn (vec 8 l - vec 8 l i • datE8.cart 8 i) ∈ orbitE8 := by
  have h8 : ∀ l ∈ orbitE8, List.ofFn (vec 8 l) = l := by decide +kernel
  have h : ∀ l ∈ orbitE8, ∀ i : Fin 8, vec 8 l i = 0 ∨ List.ofFn (vec 8 l - vec 8 l i • datE8.cart 8 i) ∈ orbitE8 := by
    apply orbitE8_forall <;> as_aux_lemma => decide +kernel
  intro l hl i
  rcases h l hl i with h1 | h1
  · rwa [h1, zero_zsmul, sub_zero, h8 l hl]
  · exact h1

end Compute

end E8Level

namespace SerreBound

open IntVector Dat

/-- `d` times the coefficient of `α_j` in the element of the root lattice with labels `l`. -/
def cf (D : Dat) (r : ℕ) (j : Fin r) (l : List ℤ) : ℤ := ∑ t, vec r l t * D.G r t j

/-- `L` is the list of roots, and for each `j` and `m > 0` at most `N` roots have `α_j`-coefficient `m / d`. -/
structure RootList (D : Dat) (r : ℕ) (L : List (List ℤ)) (N : ℕ) : Prop where
  simple : ∀ i : Fin r, List.ofFn (D.cart r i) ∈ L
  refl : ∀ l ∈ L, ∀ i : Fin r, List.ofFn (vec r l - vec r l i • D.cart r i) ∈ L
  sign : ∀ l ∈ L, ((∀ j, 0 ≤ cf D r j l) ∧ 0 < ∑ j, cf D r j l) ∨ ((∀ j, cf D r j l ≤ 0) ∧ ∑ j, cf D r j l < 0)
  bound : ∀ l ∈ L, ∀ j, |cf D r j l| < 10
  count : ∀ j, ∀ m : Fin 10, 0 < m → (L.filter fun l => cf D r j l = (m : ℕ)).length ≤ N

theorem digits_eq_zero : ∀ (r : ℕ) (δ : Fin r → ℤ), (∀ j, |δ j| < 100) → ∑ j : Fin r, 100 ^ (j : ℕ) * δ j = 0 → ∀ j, δ j = 0 := by
  intro r
  induction r with
  | zero => intro _ _ _ j; exact j.elim0
  | succ r ih =>
    intro δ h1 h2
    rw [Fin.sum_univ_succ] at h2
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ'] at h2
    have h3 : ∑ j : Fin r, 100 * 100 ^ (j : ℕ) * δ j.succ = 100 * ∑ j : Fin r, 100 ^ (j : ℕ) * δ j.succ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [h3] at h2
    have h4 := abs_lt.1 (h1 0)
    have h5 : δ 0 = 0 := by omega
    have h6 := ih (fun j => δ j.succ) (fun j => h1 _) (by omega)
    intro j
    refine Fin.cases h5 h6 j

/-! ### The lists of roots -/

section Types

set_option maxRecDepth 100000

/-- The labels of the roots of type `E6`. -/
def rootsE6 : List (List ℤ) :=
  [[2, 0, -1, 0, 0, 0], [0, 2, 0, -1, 0, 0], [-1, 0, 2, -1, 0, 0], [0, -1, -1, 2, -1, 0], [0, 0, 0, -1, 2, -1], [0, 0, 0, 0, -1, 2], [-2, 0, 1, 0, 0, 0],
   [1, 0, 1, -1, 0, 0], [0, -2, 0, 1, 0, 0], [0, 1, -1, 1, -1, 0], [1, 0, -2, 1, 0, 0], [-1, -1, 1, 1, -1, 0], [0, 1, 1, -2, 1, 0], [0, -1, -1, 1, 1, -1],
   [0, 0, 0, 1, -2, 1], [0, 0, 0, -1, 1, 1], [0, 0, 0, 0, 1, -2], [-1, 0, -1, 1, 0, 0], [1, -1, 0, 1, -1, 0], [0, -1, 1, -1, 1, 0], [-1, 1, 1, 0, -1, 0],
   [0, 1, -1, 0, 1, -1], [1, 1, -1, -1, 1, 0], [-1, -1, 1, 0, 1, -1], [0, 1, 1, -1, -1, 1], [0, -1, -1, 1, 0, 1], [0, 0, 0, 1, -1, -1], [-1, 1, 0, -1, 1,
   0], [1, 1, 0, 0, -1, 0], [1, -1, 0, 0, 1, -1], [1, -1, -1, 0, 1, 0], [0, -1, 1, 0, -1, 1], [-1, 1, 1, -1, 1, -1], [0, 1, -1, 0, 0, 1], [1, 1, -1, 0, -1,
   1], [-1, -1, 1, 0, 0, 1], [0, 1, 1, -1, 0, -1], [-1, -1, 0, 0, 1, 0], [-1, 1, 0, 0, -1, 1], [1, 1, 0, -1, 1, -1], [1, -1, 0, 0, 0, 1], [1, -1, -1, 1,
   -1, 1], [0, -1, 1, 0, 0, -1], [-1, 0, 0, 1, 0, -1], [-1, 1, 1, -1, 0, 1], [1, 1, -1, 0, 0, -1], [-1, -1, 0, 1, -1, 1], [-1, 1, 0, 0, 0, -1], [1, 0, -1,
   1, 0, -1], [1, 1, 0, -1, 0, 1], [1, 0, 0, -1, 0, 1], [1, -1, -1, 1, 0, -1], [-1, 0, 0, 1, -1, 1], [-1, 0, 1, -1, 0, 1], [-1, -1, 0, 1, 0, -1], [0, 0, 1,
   0, 0, -1], [1, 0, -1, 1, -1, 1], [1, 0, 0, -1, 1, -1], [-1, 0, 0, 0, 1, 0], [0, 0, -1, 0, 0, 1], [-1, 0, 1, -1, 1, -1], [0, 0, 1, 0, -1, 1], [1, 0, -1,
   0, 1, 0], [1, 0, 0, 0, -1, 0], [0, 0, -1, 0, 1, -1], [-1, 0, 1, 0, -1, 0], [0, 0, 1, -1, 1, 0], [0, 0, -1, 1, -1, 0], [0, -1, 0, 1, 0, 0], [0, 1, 0, -1,
   0, 0], [0, 1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 0]]

theorem rootList_E6 : RootList datE6 6 rootsE6 20 where
  simple := by decide +kernel
  refl := by decide +kernel
  sign := by decide +kernel
  bound := by decide +kernel
  count := by decide +kernel

/-- The labels of the roots of type `E7`. -/
def rootsE7 : List (List ℤ) :=
  [[2, 0, -1, 0, 0, 0, 0], [0, 2, 0, -1, 0, 0, 0], [-1, 0, 2, -1, 0, 0, 0], [0, -1, -1, 2, -1, 0, 0], [0, 0, 0, -1, 2, -1, 0], [0, 0, 0, 0, -1, 2, -1], [0,
   0, 0, 0, 0, -1, 2], [-2, 0, 1, 0, 0, 0, 0], [1, 0, 1, -1, 0, 0, 0], [0, -2, 0, 1, 0, 0, 0], [0, 1, -1, 1, -1, 0, 0], [1, 0, -2, 1, 0, 0, 0], [-1, -1, 1,
   1, -1, 0, 0], [0, 1, 1, -2, 1, 0, 0], [0, -1, -1, 1, 1, -1, 0], [0, 0, 0, 1, -2, 1, 0], [0, 0, 0, -1, 1, 1, -1], [0, 0, 0, 0, 1, -2, 1], [0, 0, 0, 0,
   -1, 1, 1], [0, 0, 0, 0, 0, 1, -2], [-1, 0, -1, 1, 0, 0, 0], [1, -1, 0, 1, -1, 0, 0], [0, -1, 1, -1, 1, 0, 0], [-1, 1, 1, 0, -1, 0, 0], [0, 1, -1, 0, 1,
   -1, 0], [1, 1, -1, -1, 1, 0, 0], [-1, -1, 1, 0, 1, -1, 0], [0, 1, 1, -1, -1, 1, 0], [0, -1, -1, 1, 0, 1, -1], [0, 0, 0, 1, -1, -1, 1], [0, 0, 0, -1, 1,
   0, 1], [0, 0, 0, 0, 1, -1, -1], [-1, 1, 0, -1, 1, 0, 0], [1, 1, 0, 0, -1, 0, 0], [1, -1, 0, 0, 1, -1, 0], [1, -1, -1, 0, 1, 0, 0], [0, -1, 1, 0, -1, 1,
   0], [-1, 1, 1, -1, 1, -1, 0], [0, 1, -1, 0, 0, 1, -1], [1, 1, -1, 0, -1, 1, 0], [-1, -1, 1, 0, 0, 1, -1], [0, 1, 1, -1, 0, -1, 1], [0, -1, -1, 1, 0, 0,
   1], [0, 0, 0, 1, -1, 0, -1], [-1, -1, 0, 0, 1, 0, 0], [-1, 1, 0, 0, -1, 1, 0], [1, 1, 0, -1, 1, -1, 0], [1, -1, 0, 0, 0, 1, -1], [1, -1, -1, 1, -1, 1,
   0], [0, -1, 1, 0, 0, -1, 1], [-1, 0, 0, 1, 0, -1, 0], [-1, 1, 1, -1, 0, 1, -1], [0, 1, -1, 0, 0, 0, 1], [1, 1, -1, 0, 0, -1, 1], [-1, -1, 1, 0, 0, 0,
   1], [0, 1, 1, -1, 0, 0, -1], [-1, -1, 0, 1, -1, 1, 0], [-1, 1, 0, 0, 0, -1, 1], [1, 0, -1, 1, 0, -1, 0], [1, 1, 0, -1, 0, 1, -1], [1, -1, 0, 0, 0, 0,
   1], [1, 0, 0, -1, 0, 1, 0], [1, -1, -1, 1, 0, -1, 1], [0, -1, 1, 0, 0, 0, -1], [-1, 0, 0, 1, -1, 1, -1], [-1, 1, 1, -1, 0, 0, 1], [1, 1, -1, 0, 0, 0,
   -1], [-1, 0, 1, -1, 0, 1, 0], [-1, -1, 0, 1, 0, -1, 1], [-1, 1, 0, 0, 0, 0, -1], [0, 0, 1, 0, 0, -1, 0], [1, 0, -1, 1, -1, 1, -1], [1, 1, 0, -1, 0, 0,
   1], [1, 0, 0, -1, 1, -1, 1], [1, -1, -1, 1, 0, 0, -1], [-1, 0, 0, 0, 1, 0, -1], [-1, 0, 0, 1, -1, 0, 1], [0, 0, -1, 0, 0, 1, 0], [-1, 0, 1, -1, 1, -1,
   1], [-1, -1, 0, 1, 0, 0, -1], [0, 0, 1, 0, -1, 1, -1], [1, 0, -1, 0, 1, 0, -1], [1, 0, -1, 1, -1, 0, 1], [1, 0, 0, 0, -1, 0, 1], [1, 0, 0, -1, 1, 0,
   -1], [-1, 0, 0, 0, 1, -1, 1], [0, 0, -1, 0, 1, -1, 1], [-1, 0, 1, 0, -1, 0, 1], [-1, 0, 1, -1, 1, 0, -1], [0, 0, 1, -1, 1, 0, -1], [0, 0, 1, 0, -1, 0,
   1], [1, 0, -1, 0, 1, -1, 1], [1, 0, 0, 0, -1, 1, -1], [-1, 0, 0, 0, 0, 1, 0], [0, 0, -1, 1, -1, 0, 1], [0, 0, -1, 0, 1, 0, -1], [-1, 0, 1, 0, -1, 1,
   -1], [0, -1, 0, 1, 0, 0, -1], [0, 0, 1, -1, 1, -1, 1], [1, 0, -1, 0, 0, 1, 0], [1, 0, 0, 0, 0, -1, 0], [0, 1, 0, -1, 0, 0, 1], [0, 0, -1, 1, -1, 1, -1],
   [-1, 0, 1, 0, 0, -1, 0], [0, 1, 0, 0, 0, 0, -1], [0, -1, 0, 1, 0, -1, 1], [0, 0, 1, -1, 0, 1, 0], [0, -1, 0, 0, 0, 0, 1], [0, 1, 0, -1, 0, 1, -1], [0,
   0, -1, 1, 0, -1, 0], [0, 1, 0, 0, 0, -1, 1], [0, -1, 0, 1, -1, 1, 0], [0, -1, 0, 0, 0, 1, -1], [0, 1, 0, -1, 1, -1, 0], [0, 1, 0, 0, -1, 1, 0], [0, -1,
   0, 0, 1, 0, 0], [0, -1, 0, 0, 1, -1, 0], [0, 1, 0, 0, -1, 0, 0], [0, 1, 0, -1, 1, 0, 0], [0, -1, 0, 1, -1, 0, 0], [0, 0, -1, 1, 0, 0, 0], [0, 0, 1, -1,
   0, 0, 0], [-1, 0, 1, 0, 0, 0, 0], [1, 0, -1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0, 0]]

theorem rootList_E7 : RootList datE7 7 rootsE7 35 where
  simple := by decide +kernel
  refl := by decide +kernel
  sign := by decide +kernel
  bound := by decide +kernel
  count := by decide +kernel

theorem rootList_E8 : RootList datE8 8 orbitE8 64 where
  simple := E8Level.compute_simple
  refl := E8Level.compute_refl
  sign := by decide +kernel
  bound := by decide +kernel
  count := by decide +kernel

/-- The labels of the roots of type `F4`. -/
def rootsF4 : List (List ℤ) :=
  [[2, -1, 0, 0], [-1, 2, -2, 0], [0, -1, 2, -1], [0, 0, -1, 2], [-2, 1, 0, 0], [1, 1, -2, 0], [1, -2, 2, 0], [-1, 0, 2, -2], [-1, 1, 0, -1], [0, 1, -2,
   1], [0, -1, 1, 1], [0, 0, 1, -2], [-1, -1, 2, 0], [1, -1, 2, -2], [1, 0, -2, 2], [-1, 0, 0, 2], [1, 0, 0, -1], [-1, 1, -1, 1], [1, -1, 0, 1], [0, 1, -1,
   -1], [-1, 1, -2, 2], [0, 1, 0, -2], [1, -1, 0, 2], [1, 0, 0, -2], [1, 0, -1, 1], [-1, 0, 1, 0], [-1, 0, 0, 1], [1, -1, 1, -1], [0, -1, 0, 2], [-1, 1, 0,
   -2], [0, 1, -2, 2], [1, -1, 1, 0], [-1, 0, 1, -1], [1, 0, -1, 0], [0, -1, 2, -2], [0, -1, 2, 0], [0, 1, -1, 0], [-1, 1, -1, 0], [0, 1, -2, 0], [-1, 1,
   0, 0], [0, 0, 1, -1], [0, -1, 1, 0], [1, -1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, -1, 1], [-1, 0, 0, 0], [0, 0, 0, -1]]

theorem rootList_F4 : RootList datF4 4 rootsF4 14 where
  simple := by decide +kernel
  refl := by decide +kernel
  sign := by decide +kernel
  bound := by decide +kernel
  count := by decide +kernel

end Types

end SerreBound
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
