/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.Char.Height
import CompleteReducibility.SerreRankBound.Support.Statement

/-!
# Serre's theorem for subgroups of type `A₁`: type `E₈` in characteristic at least `19`

* `gcr_E8_of_ge`: the image of every homomorphism from `SL₂` to a simply connected group of type `E₈` in characteristic `p ≥ 19` is completely reducible. One
  argument treats all these `p`.
* `serreA1_E8_of_ge`: the same as a `SerreBound.SerreA1`.

The proof is `gcr_of_heights`. If `β ≤ β'` are positive roots with the same nonzero coefficient at some `α_j`, then `ht β' - ht β ≤ 27`; if a second coefficient is also equal, then
`ht β' - ht β ≤ 16`. This is checked by the kernel on the list of the 120 positive roots.
-/

open CategoryTheory AlgebraicGeometry WithConv

universe u

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1

open IntVector SerreBound

set_option maxRecDepth 100000

/-- The positive roots of `E₈` as vectors of coefficients. -/
def posE8 : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0],
   [0, 1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 1, 1, 0], [0, 0, 0, 0, 1, 1, 0, 0], [0, 0, 0, 1, 1, 0, 0, 0],
   [0, 0, 1, 1, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0, 0, 0], [1, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 1, 1], [0, 0, 0, 0, 1, 1, 1, 0], [0, 0, 0, 1, 1, 1, 0, 0],
   [0, 0, 1, 1, 1, 0, 0, 0], [0, 1, 0, 1, 1, 0, 0, 0], [0, 1, 1, 1, 0, 0, 0, 0], [1, 0, 1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1, 1, 1], [0, 0, 0, 1, 1, 1, 1, 0],
   [0, 0, 1, 1, 1, 1, 0, 0], [0, 1, 0, 1, 1, 1, 0, 0], [0, 1, 1, 1, 1, 0, 0, 0], [1, 0, 1, 1, 1, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0], [0, 0, 0, 1, 1, 1, 1, 1],
   [0, 0, 1, 1, 1, 1, 1, 0], [0, 1, 0, 1, 1, 1, 1, 0], [0, 1, 1, 1, 1, 1, 0, 0], [0, 1, 1, 2, 1, 0, 0, 0], [1, 0, 1, 1, 1, 1, 0, 0], [1, 1, 1, 1, 1, 0, 0, 0],
   [0, 0, 1, 1, 1, 1, 1, 1], [0, 1, 0, 1, 1, 1, 1, 1], [0, 1, 1, 1, 1, 1, 1, 0], [0, 1, 1, 2, 1, 1, 0, 0], [1, 0, 1, 1, 1, 1, 1, 0], [1, 1, 1, 1, 1, 1, 0, 0],
   [1, 1, 1, 2, 1, 0, 0, 0], [0, 1, 1, 1, 1, 1, 1, 1], [0, 1, 1, 2, 1, 1, 1, 0], [0, 1, 1, 2, 2, 1, 0, 0], [1, 0, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 0],
   [1, 1, 1, 2, 1, 1, 0, 0], [1, 1, 2, 2, 1, 0, 0, 0], [0, 1, 1, 2, 1, 1, 1, 1], [0, 1, 1, 2, 2, 1, 1, 0], [1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 2, 1, 1, 1, 0],
   [1, 1, 1, 2, 2, 1, 0, 0], [1, 1, 2, 2, 1, 1, 0, 0], [0, 1, 1, 2, 2, 1, 1, 1], [0, 1, 1, 2, 2, 2, 1, 0], [1, 1, 1, 2, 1, 1, 1, 1], [1, 1, 1, 2, 2, 1, 1, 0],
   [1, 1, 2, 2, 1, 1, 1, 0], [1, 1, 2, 2, 2, 1, 0, 0], [0, 1, 1, 2, 2, 2, 1, 1], [1, 1, 1, 2, 2, 1, 1, 1], [1, 1, 1, 2, 2, 2, 1, 0], [1, 1, 2, 2, 1, 1, 1, 1],
   [1, 1, 2, 2, 2, 1, 1, 0], [1, 1, 2, 3, 2, 1, 0, 0], [0, 1, 1, 2, 2, 2, 2, 1], [1, 1, 1, 2, 2, 2, 1, 1], [1, 1, 2, 2, 2, 1, 1, 1], [1, 1, 2, 2, 2, 2, 1, 0],
   [1, 1, 2, 3, 2, 1, 1, 0], [1, 2, 2, 3, 2, 1, 0, 0], [1, 1, 1, 2, 2, 2, 2, 1], [1, 1, 2, 2, 2, 2, 1, 1], [1, 1, 2, 3, 2, 1, 1, 1], [1, 1, 2, 3, 2, 2, 1, 0],
   [1, 2, 2, 3, 2, 1, 1, 0], [1, 1, 2, 2, 2, 2, 2, 1], [1, 1, 2, 3, 2, 2, 1, 1], [1, 1, 2, 3, 3, 2, 1, 0], [1, 2, 2, 3, 2, 1, 1, 1], [1, 2, 2, 3, 2, 2, 1, 0],
   [1, 1, 2, 3, 2, 2, 2, 1], [1, 1, 2, 3, 3, 2, 1, 1], [1, 2, 2, 3, 2, 2, 1, 1], [1, 2, 2, 3, 3, 2, 1, 0], [1, 1, 2, 3, 3, 2, 2, 1], [1, 2, 2, 3, 2, 2, 2, 1],
   [1, 2, 2, 3, 3, 2, 1, 1], [1, 2, 2, 4, 3, 2, 1, 0], [1, 1, 2, 3, 3, 3, 2, 1], [1, 2, 2, 3, 3, 2, 2, 1], [1, 2, 2, 4, 3, 2, 1, 1], [1, 2, 3, 4, 3, 2, 1, 0],
   [1, 2, 2, 3, 3, 3, 2, 1], [1, 2, 2, 4, 3, 2, 2, 1], [1, 2, 3, 4, 3, 2, 1, 1], [2, 2, 3, 4, 3, 2, 1, 0], [1, 2, 2, 4, 3, 3, 2, 1], [1, 2, 3, 4, 3, 2, 2, 1],
   [2, 2, 3, 4, 3, 2, 1, 1], [1, 2, 2, 4, 4, 3, 2, 1], [1, 2, 3, 4, 3, 3, 2, 1], [2, 2, 3, 4, 3, 2, 2, 1], [1, 2, 3, 4, 4, 3, 2, 1], [2, 2, 3, 4, 3, 3, 2, 1],
   [1, 2, 3, 5, 4, 3, 2, 1], [2, 2, 3, 4, 4, 3, 2, 1], [1, 3, 3, 5, 4, 3, 2, 1], [2, 2, 3, 5, 4, 3, 2, 1], [2, 2, 4, 5, 4, 3, 2, 1], [2, 3, 3, 5, 4, 3, 2, 1],
   [2, 3, 4, 5, 4, 3, 2, 1], [2, 3, 4, 6, 4, 3, 2, 1], [2, 3, 4, 6, 5, 3, 2, 1], [2, 3, 4, 6, 5, 4, 2, 1], [2, 3, 4, 6, 5, 4, 3, 1], [2, 3, 4, 6, 5, 4, 3, 2]]

/-- The differences of heights. -/
theorem heights_E8 : Heights datE8 8 orbitE8 posE8 27 16 where
  mem := by decide +kernel
  chk l hl l' hl' hle j hj h0 := by
    have h : (posE8.all fun l => posE8.all fun l' => Nat.ble l'.sum (l.sum + 16) || decide ((∀ j : Fin 8, l.getD j 0 ≤ l'.getD j 0) → ∀ j : Fin 8, l.getD j 0 = l'.getD j 0 →
        0 < l.getD j 0 → l'.sum ≤ l.sum + 27 ∧ ((∃ j' : Fin 8, j' ≠ j ∧ l.getD j' 0 = l'.getD j' 0) → l'.sum ≤ l.sum + 16))) = true := by decide +kernel
    have h1 := List.all_eq_true.1 (List.all_eq_true.1 h l hl) l' hl'
    rw [Bool.or_eq_true, Nat.ble_eq, decide_eq_true_eq] at h1
    rcases h1 with h1 | h1
    · exact ⟨by omega, fun _ => h1⟩
    · exact h1 hle j hj h0

/-- **Type `E₈`, characteristic at least `19`**: the image of every homomorphism from `SL₂` to a simply connected group of type `E₈` is completely reducible. -/
theorem gcr_E8_of_ge {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p] (hp : 19 ≤ p) {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    [IsDomain A] (hred : IsReductive k (Spec[k] A)) (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hT : IsMaxTorusIdeal k A I) (hsc : IsSimplyConnected I hred hT)
    (hty : IsOfDynkinType I hred hT .E8) (φ : A →ₐc[k] SLHopf k (Fin 2)) : GCR (kPointsPullHom (k := k) φ).range :=
  gcr_of_heights cartE8 validE8 rootList_E8 heights_E8 hsc.isSemisimpleGroup hty ((Fact.out : p.Prime).odd_of_ne_two (by omega)) (by omega) (by omega) φ

/-- The same as a statement about all simply connected groups of this type. -/
theorem serreA1_E8_of_ge (k : Type u) [Field k] [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p] (hp : 19 ≤ p) : SerreBound.SerreA1 k .E8 :=
  fun _ _ _ _ _ hred I _ _ hT hsc hty φ => gcr_E8_of_ge hp hred I hT hsc hty φ

end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
