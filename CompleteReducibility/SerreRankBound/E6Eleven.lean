/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.Labels
import CompleteReducibility.SerreRankBound.Support.Statement

/-!
# Serre's theorem for subgroups of type `A₁`: type `E₆` in characteristic `11`

* `gcr_E6_eleven`: the image of every homomorphism from `SL₂` to a simply connected group of type `E₆` in characteristic `11` is completely reducible.

Only the levels with at least `2 (p - 1) = 20` roots matter: `S_{2, 1}` (Levi subgroup of type `A₅`) and `S_{3, 1}`, `S_{5, 1}` (type `A₁A₄`), with exactly `20` roots. At a cocharacter
with the sum zero on such a level, it is not possible that `10` of the values are `2` and `10` are `0` modulo `4`. This is checked for all values of the simple roots modulo `4`.
-/

open CategoryTheory AlgebraicGeometry WithConv

universe u

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1

open IntVector SerreBound

set_option maxRecDepth 100000

/-- The roots with `α_2`-coefficient `1`: Levi subgroup of type `A₅`. -/
def levE6a : List (List ℕ) :=
  [[0, 1, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0], [0, 1, 1, 1, 0, 0], [0, 1, 0, 1, 1, 0], [1, 1, 1, 1, 0, 0], [0, 1, 1, 1, 1, 0], [0, 1, 0, 1, 1, 1], [1, 1, 1, 1, 1, 0],
   [0, 1, 1, 2, 1, 0], [0, 1, 1, 1, 1, 1], [1, 1, 1, 2, 1, 0], [1, 1, 1, 1, 1, 1], [0, 1, 1, 2, 1, 1], [1, 1, 2, 2, 1, 0], [1, 1, 1, 2, 1, 1], [0, 1, 1, 2, 2, 1],
   [1, 1, 2, 2, 1, 1], [1, 1, 1, 2, 2, 1], [1, 1, 2, 2, 2, 1], [1, 1, 2, 3, 2, 1]]

/-- The roots with `α_3`-coefficient `1`: Levi subgroup of type `A₁A₄`. -/
def levE6b : List (List ℕ) :=
  [[0, 0, 1, 0, 0, 0], [1, 0, 1, 0, 0, 0], [0, 0, 1, 1, 0, 0], [1, 0, 1, 1, 0, 0], [0, 1, 1, 1, 0, 0], [0, 0, 1, 1, 1, 0], [1, 1, 1, 1, 0, 0], [1, 0, 1, 1, 1, 0],
   [0, 1, 1, 1, 1, 0], [0, 0, 1, 1, 1, 1], [1, 1, 1, 1, 1, 0], [1, 0, 1, 1, 1, 1], [0, 1, 1, 2, 1, 0], [0, 1, 1, 1, 1, 1], [1, 1, 1, 2, 1, 0], [1, 1, 1, 1, 1, 1],
   [0, 1, 1, 2, 1, 1], [1, 1, 1, 2, 1, 1], [0, 1, 1, 2, 2, 1], [1, 1, 1, 2, 2, 1]]

/-- The roots with `α_5`-coefficient `1`: Levi subgroup of type `A₁A₄`. -/
def levE6c : List (List ℕ) :=
  [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 1, 0], [0, 0, 0, 0, 1, 1], [0, 1, 0, 1, 1, 0], [0, 0, 1, 1, 1, 0], [0, 0, 0, 1, 1, 1], [1, 0, 1, 1, 1, 0], [0, 1, 1, 1, 1, 0],
   [0, 1, 0, 1, 1, 1], [0, 0, 1, 1, 1, 1], [1, 1, 1, 1, 1, 0], [1, 0, 1, 1, 1, 1], [0, 1, 1, 2, 1, 0], [0, 1, 1, 1, 1, 1], [1, 1, 1, 2, 1, 0], [1, 1, 1, 1, 1, 1],
   [0, 1, 1, 2, 1, 1], [1, 1, 2, 2, 1, 0], [1, 1, 1, 2, 1, 1], [1, 1, 2, 2, 1, 1]]

/-- The level of dimension `20` for `A₅`. -/
theorem not_hit_E6a : ¬ Hit 11 6 (level datE6 6 rootsE6 1 3) :=
  not_hit_of_mod (by norm_num) levE6a (by decide +kernel) 4 (by norm_num) 10 (by norm_num) [1, 2, 2, 3, 2, 1] (by decide +kernel) [(1, [10, 0, 10, 0]), (3, [10, 0, 10, 0])]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The level of dimension `20` for `A₁A₄`. -/
theorem not_hit_E6b : ¬ Hit 11 6 (level datE6 6 rootsE6 2 3) :=
  not_hit_of_mod (by norm_num) levE6b (by decide +kernel) 4 (by norm_num) 2 (by norm_num) [5, 6, 10, 12, 8, 4] (by decide +kernel) [(1, [10, 0, 10, 0]), (3, [10, 0, 10, 0])]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The level of dimension `20` for `A₁A₄`. -/
theorem not_hit_E6c : ¬ Hit 11 6 (level datE6 6 rootsE6 4 3) :=
  not_hit_of_mod (by norm_num) levE6c (by decide +kernel) 4 (by norm_num) 2 (by norm_num) [4, 6, 8, 12, 10, 5] (by decide +kernel) [(1, [10, 0, 10, 0]), (3, [10, 0, 10, 0])]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem rootGen_E6 : RootGen datE6 6 rootsE6 := ⟨by decide +kernel, by decide +kernel⟩

/-- The condition holds for all levels. -/
theorem not_hit_E6 (j : Fin 6) (m : Fin 10) (hm : 0 < m) : ¬ Hit 11 6 (level datE6 6 rootsE6 j m) := by
  have key : ∀ (j : Fin 6) (m : Fin 10), 0 < m → (level datE6 6 rootsE6 j m).length < 2 * (11 - 1) ∨ j = 1 ∧ m = 3 ∨ j = 2 ∧ m = 3 ∨ j = 4 ∧ m = 3 := by decide +kernel
  rcases key j m hm with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact not_hit_of_length (by norm_num) h
  · exact not_hit_E6a
  · exact not_hit_E6b
  · exact not_hit_E6c

/-- **Type `E₆`, characteristic `11`**: the image of every homomorphism from `SL₂` to a simply connected group of type `E₆` is completely reducible. -/
theorem gcr_E6_eleven {k : Type u} [Field k] [IsAlgClosed k] [CharP k 11] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
    (hred : IsReductive k (Spec[k] A)) (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hT : IsMaxTorusIdeal k A I) (hsc : IsSimplyConnected I hred hT)
    (hty : IsOfDynkinType I hred hT .E6) (φ : A →ₐc[k] SLHopf k (Fin 2)) : GCR (kPointsPullHom (k := k) φ).range := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  exact gcr_of_not_hit (p := 11) cartE6 validE6 rootList_E6 rootGen_E6 hsc.isSemisimpleGroup hty (by decide) not_hit_E6 φ

end SerreA1

namespace SerreBound

/-- The same as a statement about all simply connected groups of this type. -/
theorem serreA1_E6_eleven {k : Type u} [Field k] [IsAlgClosed k] [CharP k 11] : SerreA1 k .E6 :=
  fun _ _ _ _ _ hred I _ _ hT hsc hty φ => SerreRankBound.SerreA1.gcr_E6_eleven hred I hT hsc hty φ

end SerreBound
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
