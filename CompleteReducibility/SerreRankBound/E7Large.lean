/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.Char.Height
import CompleteReducibility.SerreRankBound.Support.Statement

/-!
# Serre's theorem for subgroups of type `A₁`: type `E₇` in characteristic at least `13`

* `gcr_E7_of_ge`: the image of every homomorphism from `SL₂` to a simply connected group of type `E₇` in characteristic `p ≥ 13` is completely reducible. One
  argument treats all these `p`.
* `serreA1_E7_of_ge`: the same as a `SerreBound.SerreA1`.

The proof is `gcr_of_heights`. If `β ≤ β'` are positive roots with the same nonzero coefficient at some `α_j`, then `ht β' - ht β ≤ 16`; if a second coefficient is also equal, then
`ht β' - ht β ≤ 10`. This is checked by the kernel on the list of the 63 positive roots.
-/

open CategoryTheory AlgebraicGeometry WithConv

universe u

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1

open IntVector SerreBound

set_option maxRecDepth 100000

/-- The positive roots of `E₇` as vectors of coefficients. -/
def posE7 : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0],
   [1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 1, 1, 0], [0, 0, 0, 1, 1, 0, 0], [0, 0, 1, 1, 0, 0, 0], [0, 1, 0, 1, 0, 0, 0],
   [1, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1, 1], [0, 0, 0, 1, 1, 1, 0], [0, 0, 1, 1, 1, 0, 0], [0, 1, 0, 1, 1, 0, 0], [0, 1, 1, 1, 0, 0, 0],
   [1, 0, 1, 1, 0, 0, 0], [0, 0, 0, 1, 1, 1, 1], [0, 0, 1, 1, 1, 1, 0], [0, 1, 0, 1, 1, 1, 0], [0, 1, 1, 1, 1, 0, 0], [1, 0, 1, 1, 1, 0, 0],
   [1, 1, 1, 1, 0, 0, 0], [0, 0, 1, 1, 1, 1, 1], [0, 1, 0, 1, 1, 1, 1], [0, 1, 1, 1, 1, 1, 0], [0, 1, 1, 2, 1, 0, 0], [1, 0, 1, 1, 1, 1, 0],
   [1, 1, 1, 1, 1, 0, 0], [0, 1, 1, 1, 1, 1, 1], [0, 1, 1, 2, 1, 1, 0], [1, 0, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 0], [1, 1, 1, 2, 1, 0, 0],
   [0, 1, 1, 2, 1, 1, 1], [0, 1, 1, 2, 2, 1, 0], [1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 2, 1, 1, 0], [1, 1, 2, 2, 1, 0, 0], [0, 1, 1, 2, 2, 1, 1],
   [1, 1, 1, 2, 1, 1, 1], [1, 1, 1, 2, 2, 1, 0], [1, 1, 2, 2, 1, 1, 0], [0, 1, 1, 2, 2, 2, 1], [1, 1, 1, 2, 2, 1, 1], [1, 1, 2, 2, 1, 1, 1],
   [1, 1, 2, 2, 2, 1, 0], [1, 1, 1, 2, 2, 2, 1], [1, 1, 2, 2, 2, 1, 1], [1, 1, 2, 3, 2, 1, 0], [1, 1, 2, 2, 2, 2, 1], [1, 1, 2, 3, 2, 1, 1],
   [1, 2, 2, 3, 2, 1, 0], [1, 1, 2, 3, 2, 2, 1], [1, 2, 2, 3, 2, 1, 1], [1, 1, 2, 3, 3, 2, 1], [1, 2, 2, 3, 2, 2, 1], [1, 2, 2, 3, 3, 2, 1],
   [1, 2, 2, 4, 3, 2, 1], [1, 2, 3, 4, 3, 2, 1], [2, 2, 3, 4, 3, 2, 1]]

/-- The differences of heights. -/
theorem heights_E7 : Heights datE7 7 rootsE7 posE7 16 10 where
  mem := by decide +kernel
  chk l hl l' hl' hle j hj h0 := by
    -- As in E₈, check the smaller height bound first. Only pairs failing it
    -- need the comparisons of the individual root coefficients.
    have h : (posE7.all fun l => posE7.all fun l' => Nat.ble l'.sum (l.sum + 10) ||
        decide ((∀ j : Fin 7, l.getD j 0 ≤ l'.getD j 0) →
          ∀ j : Fin 7, l.getD j 0 = l'.getD j 0 → 0 < l.getD j 0 →
            l'.sum ≤ l.sum + 16 ∧
              ((∃ j' : Fin 7, j' ≠ j ∧ l.getD j' 0 = l'.getD j' 0) → l'.sum ≤ l.sum + 10))) = true := by
      decide +kernel
    have h1 := List.all_eq_true.1 (List.all_eq_true.1 h l hl) l' hl'
    rw [Bool.or_eq_true, Nat.ble_eq, decide_eq_true_eq] at h1
    rcases h1 with h1 | h1
    · exact ⟨by omega, fun _ => h1⟩
    · exact h1 hle j hj h0

/-- **Type `E₇`, characteristic at least `13`**: the image of every homomorphism from `SL₂` to a simply connected group of type `E₇` is completely reducible. -/
theorem gcr_E7_of_ge {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p] (hp : 13 ≤ p) {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    [IsDomain A] (hred : IsReductive k (Spec[k] A)) (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hT : IsMaxTorusIdeal k A I) (hsc : IsSimplyConnected I hred hT)
    (hty : IsOfDynkinType I hred hT .E7) (φ : A →ₐc[k] SLHopf k (Fin 2)) : GCR (kPointsPullHom (k := k) φ).range :=
  gcr_of_heights cartE7 validE7 rootList_E7 heights_E7 hsc.isSemisimpleGroup hty ((Fact.out : p.Prime).odd_of_ne_two (by omega)) (by omega) (by omega) φ

/-- The same as a statement about all simply connected groups of this type. -/
theorem serreA1_E7_of_ge (k : Type u) [Field k] [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p] (hp : 13 ≤ p) : SerreBound.SerreA1 k .E7 :=
  fun _ _ _ _ _ hred I _ _ hT hsc hty φ => gcr_E7_of_ge hp hred I hT hsc hty φ

end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
