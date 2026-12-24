/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.Labels
import CompleteReducibility.SerreRankBound.Support.Statement

/-!
# Serre's theorem for subgroups of type `A₁`: type `F₄` in characteristic `7`

* `gcr_F4_seven`: the image of every homomorphism from `SL₂` to a simply connected group of type `F₄` in characteristic `7` is completely reducible.

Only the levels with at least `2 (p - 1) = 12` roots matter: `S_{1, 1}` with `14` roots (Levi subgroup of type `C₃`) and `S_{2, 1}` with `12` roots (type `A₁A₂`). At a cocharacter with
the sum zero on such a level, it is not possible that `6` of the values are `2` and `6` are `0` modulo `4`. This is checked for all values of the simple roots modulo `4`.
-/

open CategoryTheory AlgebraicGeometry WithConv

universe u

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1

open IntVector SerreBound

set_option maxRecDepth 100000

/-- The roots with `α_1`-coefficient `1`: Levi subgroup of type `C₃`. -/
def levF4a : List (List ℕ) :=
  [[1, 0, 0, 0], [1, 1, 0, 0], [1, 1, 2, 0], [1, 1, 1, 0], [1, 2, 2, 0], [1, 1, 2, 2], [1, 1, 1, 1], [1, 2, 2, 2], [1, 1, 2, 1], [1, 2, 4, 2], [1, 2, 2, 1],
   [1, 3, 4, 2], [1, 2, 3, 1], [1, 2, 3, 2]]

/-- The roots with `α_2`-coefficient `1`: Levi subgroup of type `A₁A₂`. -/
def levF4b : List (List ℕ) :=
  [[0, 1, 0, 0], [1, 1, 0, 0], [0, 1, 2, 0], [0, 1, 1, 0], [1, 1, 2, 0], [0, 1, 2, 2], [1, 1, 1, 0], [0, 1, 1, 1], [1, 1, 2, 2], [1, 1, 1, 1], [0, 1, 2, 1], [1, 1, 2, 1]]

/-- The level of dimension `14` for `C₃`. -/
theorem not_hit_F4a : ¬ Hit 7 4 (level datF4 4 rootsF4 0 1) :=
  not_hit_of_mod (by norm_num) levF4a (by decide +kernel) 4 (by norm_num) 7 (by norm_num) [2, 3, 4, 2] (by decide +kernel) [(1, [6, 0, 6, 0]), (3, [6, 0, 6, 0])]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The level of dimension `12` for `A₁A₂`. -/
theorem not_hit_F4b : ¬ Hit 7 4 (level datF4 4 rootsF4 1 1) :=
  not_hit_of_mod (by norm_num) levF4b (by decide +kernel) 4 (by norm_num) 2 (by norm_num) [3, 6, 8, 4] (by decide +kernel) [(1, [6, 0, 6, 0]), (3, [6, 0, 6, 0])]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cartF4 (i j : Fin SimpleDynkinType.F4.rank) : SimpleDynkinType.F4.cartanMatrix i j = datF4.cart SimpleDynkinType.F4.rank i j :=
  (show ∀ i j : Fin 4, CartanMatrix.F₄ i j = datF4.cart 4 i j by intro i j; fin_cases i <;> fin_cases j <;> rfl) i j

theorem rootGen_F4 : RootGen datF4 4 rootsF4 := ⟨by decide +kernel, by decide +kernel⟩

/-- The condition holds for all levels. -/
theorem not_hit_F4 (j : Fin 4) (m : Fin 10) (hm : 0 < m) : ¬ Hit 7 4 (level datF4 4 rootsF4 j m) := by
  have key : ∀ (j : Fin 4) (m : Fin 10), 0 < m → (level datF4 4 rootsF4 j m).length < 2 * (7 - 1) ∨ j = 0 ∧ m = 1 ∨ j = 1 ∧ m = 1 := by decide +kernel
  rcases key j m hm with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact not_hit_of_length (by norm_num) h
  · exact not_hit_F4a
  · exact not_hit_F4b

/-- **Type `F₄`, characteristic `7`**: the image of every homomorphism from `SL₂` to a simply connected group of type `F₄` is completely reducible. -/
theorem gcr_F4_seven {k : Type u} [Field k] [IsAlgClosed k] [CharP k 7] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
    (hred : IsReductive k (Spec[k] A)) (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hT : IsMaxTorusIdeal k A I) (hsc : IsSimplyConnected I hred hT)
    (hty : IsOfDynkinType I hred hT .F4) (φ : A →ₐc[k] SLHopf k (Fin 2)) : GCR (kPointsPullHom (k := k) φ).range := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact gcr_of_not_hit (p := 7) cartF4 validF4 rootList_F4 rootGen_F4 hsc.isSemisimpleGroup hty (by decide) not_hit_F4 φ

end SerreA1

namespace SerreBound

/-- The same as a statement about all simply connected groups of this type. -/
theorem serreA1_F4_seven {k : Type u} [Field k] [IsAlgClosed k] [CharP k 7] : SerreA1 k .F4 :=
  fun _ _ _ _ _ hred I _ _ hT hsc hty φ => SerreRankBound.SerreA1.gcr_F4_seven hred I hT hsc hty φ

end SerreBound
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
