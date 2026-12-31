/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.SmallModules.Labels

/-!
# Linked weights in types `E_6`, `E_7` and `E_8`

* `exists_hwTwoMul_E6`, `exists_hwTwoMul_E7`, `exists_hwTwoMul_E8`: `HwTwoMul b p` holds for some base `b` if `G` is simply connected of this type and `p ≠ 2`.

Let `s = 5, 7, 8`. The root system has a chain of roots of type `A_s` which starts with the highest root, so a closed set of weights which contains `v` has at least
`C(x + s, s)` elements, where `x = ⟨v, θ^∨⟩`. This is larger than the Casimir value of `v` if `x > 3, 2, 2`, and for smaller `x` there are only a few pairs of weights.
The Casimir operator is defined by the trace form of the module with highest weight `ϖ_1` (type `E_6`, dimension `27`), `ϖ_7` (type `E_7`, dimension `56`) or the highest root
(type `E_8`). For `p = 3`, and for `p = 5` in type `E_8`, this form is degenerate, but `2 p ≤ s + 2 ≤ C(x + s, s) + 1`.
-/

namespace IntVector

open Dat

set_option maxRecDepth 100000

/-! ### Type `E_6` -/

/-- The highest root as the image of a simple root under a sequence of reflections. -/
def wordE6 : List (Fin 6 × List ℤ × List ℤ) :=
  [(3, [0, 1, -1, 1, -1, 0], [0, 1, 0, 1, 0, 0]), (2, [-1, 1, 1, 0, -1, 0], [0, 1, 1, 1, 0, 0]), (0, [1, 1, 0, 0, -1, 0], [1, 1, 1, 1, 0, 0]), (4, [1, 1, 0,
    -1, 1, -1], [1, 1, 1, 1, 1, 0]), (3, [1, 0, -1, 1, 0, -1], [1, 1, 1, 2, 1, 0]), (2, [0, 0, 1, 0, 0, -1], [1, 1, 2, 2, 1, 0]), (5, [0, 0, 1, 0, -1, 1],
    [1, 1, 2, 2, 1, 1]), (4, [0, 0, 1, -1, 1, 0], [1, 1, 2, 2, 2, 1]), (3, [0, -1, 0, 1, 0, 0], [1, 1, 2, 3, 2, 1]), (1, [0, 1, 0, 0, 0, 0], [1, 2, 2, 3, 2,
    1])]

/-! ### Type `E_7` -/

/-- The highest root as the image of a simple root under a sequence of reflections. -/
def wordE7 : List (Fin 7 × List ℤ × List ℤ) :=
  [(2, [1, 0, 1, -1, 0, 0, 0], [1, 0, 1, 0, 0, 0, 0]), (3, [1, -1, 0, 1, -1, 0, 0], [1, 0, 1, 1, 0, 0, 0]), (1, [1, 1, 0, 0, -1, 0, 0], [1, 1, 1, 1, 0, 0,
    0]), (4, [1, 1, 0, -1, 1, -1, 0], [1, 1, 1, 1, 1, 0, 0]), (3, [1, 0, -1, 1, 0, -1, 0], [1, 1, 1, 2, 1, 0, 0]), (2, [0, 0, 1, 0, 0, -1, 0], [1, 1, 2, 2,
    1, 0, 0]), (5, [0, 0, 1, 0, -1, 1, -1], [1, 1, 2, 2, 1, 1, 0]), (4, [0, 0, 1, -1, 1, 0, -1], [1, 1, 2, 2, 2, 1, 0]), (3, [0, -1, 0, 1, 0, 0, -1], [1, 1,
    2, 3, 2, 1, 0]), (1, [0, 1, 0, 0, 0, 0, -1], [1, 2, 2, 3, 2, 1, 0]), (6, [0, 1, 0, 0, 0, -1, 1], [1, 2, 2, 3, 2, 1, 1]), (5, [0, 1, 0, 0, -1, 1, 0], [1,
    2, 2, 3, 2, 2, 1]), (4, [0, 1, 0, -1, 1, 0, 0], [1, 2, 2, 3, 3, 2, 1]), (3, [0, 0, -1, 1, 0, 0, 0], [1, 2, 2, 4, 3, 2, 1]), (2, [-1, 0, 1, 0, 0, 0, 0],
    [1, 2, 3, 4, 3, 2, 1]), (0, [1, 0, 0, 0, 0, 0, 0], [2, 2, 3, 4, 3, 2, 1])]

/-! ### Type `E_8` -/

/-- The highest root as the image of a simple root under a sequence of reflections. -/
def wordE8 : List (Fin 8 × List ℤ × List ℤ) :=
  [(6, [0, 0, 0, 0, 0, -1, 1, 1], [0, 0, 0, 0, 0, 0, 1, 1]), (5, [0, 0, 0, 0, -1, 1, 0, 1], [0, 0, 0, 0, 0, 1, 1, 1]), (4, [0, 0, 0, -1, 1, 0, 0, 1], [0, 0,
    0, 0, 1, 1, 1, 1]), (3, [0, -1, -1, 1, 0, 0, 0, 1], [0, 0, 0, 1, 1, 1, 1, 1]), (1, [0, 1, -1, 0, 0, 0, 0, 1], [0, 1, 0, 1, 1, 1, 1, 1]), (2, [-1, 1, 1,
    -1, 0, 0, 0, 1], [0, 1, 1, 1, 1, 1, 1, 1]), (0, [1, 1, 0, -1, 0, 0, 0, 1], [1, 1, 1, 1, 1, 1, 1, 1]), (3, [1, 0, -1, 1, -1, 0, 0, 1], [1, 1, 1, 2, 1, 1,
    1, 1]), (2, [0, 0, 1, 0, -1, 0, 0, 1], [1, 1, 2, 2, 1, 1, 1, 1]), (4, [0, 0, 1, -1, 1, -1, 0, 1], [1, 1, 2, 2, 2, 1, 1, 1]), (3, [0, -1, 0, 1, 0, -1, 0,
    1], [1, 1, 2, 3, 2, 1, 1, 1]), (1, [0, 1, 0, 0, 0, -1, 0, 1], [1, 2, 2, 3, 2, 1, 1, 1]), (5, [0, 1, 0, 0, -1, 1, -1, 1], [1, 2, 2, 3, 2, 2, 1, 1]), (4,
    [0, 1, 0, -1, 1, 0, -1, 1], [1, 2, 2, 3, 3, 2, 1, 1]), (3, [0, 0, -1, 1, 0, 0, -1, 1], [1, 2, 2, 4, 3, 2, 1, 1]), (2, [-1, 0, 1, 0, 0, 0, -1, 1], [1, 2,
    3, 4, 3, 2, 1, 1]), (0, [1, 0, 0, 0, 0, 0, -1, 1], [2, 2, 3, 4, 3, 2, 1, 1]), (6, [1, 0, 0, 0, 0, -1, 1, 0], [2, 2, 3, 4, 3, 2, 2, 1]), (5, [1, 0, 0, 0,
    -1, 1, 0, 0], [2, 2, 3, 4, 3, 3, 2, 1]), (4, [1, 0, 0, -1, 1, 0, 0, 0], [2, 2, 3, 4, 4, 3, 2, 1]), (3, [1, -1, -1, 1, 0, 0, 0, 0], [2, 2, 3, 5, 4, 3, 2,
    1]), (1, [1, 1, -1, 0, 0, 0, 0, 0], [2, 3, 3, 5, 4, 3, 2, 1]), (2, [0, 1, 1, -1, 0, 0, 0, 0], [2, 3, 4, 5, 4, 3, 2, 1]), (3, [0, 0, 0, 1, -1, 0, 0, 0],
    [2, 3, 4, 6, 4, 3, 2, 1]), (4, [0, 0, 0, 0, 1, -1, 0, 0], [2, 3, 4, 6, 5, 3, 2, 1]), (5, [0, 0, 0, 0, 0, 1, -1, 0], [2, 3, 4, 6, 5, 4, 2, 1]), (6, [0, 0,
    0, 0, 0, 0, 1, -1], [2, 3, 4, 6, 5, 4, 3, 1]), (7, [0, 0, 0, 0, 0, 0, 0, 1], [2, 3, 4, 6, 5, 4, 3, 2])]

/-! ### Lower bounds for the number of weights -/

theorem growthE6 : datE6.Growth 6 fun x => (x + 5).choose 5 := fun S hS v hvS _ _ x hx => by
  have hs := fun i => (hS.simple i).neg
  have ht := (hS.simple 1).word hS validE6.diag wordE6 (by decide +kernel) (1, [0, 1, 0, 0, 0, 0], [1, 2, 2, 3, 2, 1]) (by decide +kernel)
  refine choose_le_card_of_chain (s := 5) ![vec 6 [0, 1, 0, 0, 0, 0], -datE6.cart 6 1, -datE6.cart 6 3, -datE6.cart 6 4, -datE6.cart 6 5]
    ![vec 6 [1, 2, 2, 3, 2, 1], -Pi.single 1 1, -Pi.single 3 1, -Pi.single 4 1, -Pi.single 5 1] (fun t => ?_) (by decide +kernel) hvS 0 (x := x) hx
  fin_cases t
  exacts [ht, hs 1, hs 3, hs 4, hs 5]

theorem growthE7 : datE7.Growth 7 fun x => (x + 7).choose 7 := fun S hS v hvS _ _ x hx => by
  have hs := fun i => (hS.simple i).neg
  have ht := (hS.simple 0).word hS validE7.diag wordE7 (by decide +kernel) (0, [1, 0, 0, 0, 0, 0, 0], [2, 2, 3, 4, 3, 2, 1]) (by decide +kernel)
  refine choose_le_card_of_chain (s := 7)
    ![vec 7 [1, 0, 0, 0, 0, 0, 0], -datE7.cart 7 0, -datE7.cart 7 2, -datE7.cart 7 3, -datE7.cart 7 4, -datE7.cart 7 5, -datE7.cart 7 6]
    ![vec 7 [2, 2, 3, 4, 3, 2, 1], -Pi.single 0 1, -Pi.single 2 1, -Pi.single 3 1, -Pi.single 4 1, -Pi.single 5 1, -Pi.single 6 1]
    (fun t => ?_) (by decide +kernel) hvS 0 (x := x) hx
  fin_cases t
  exacts [ht, hs 0, hs 2, hs 3, hs 4, hs 5, hs 6]

theorem growthE8 : datE8.Growth 8 fun x => (x + 8).choose 8 := fun S hS v hvS _ _ x hx => by
  have hs := fun i => (hS.simple i).neg
  have ht := (hS.simple 7).word hS validE8.diag wordE8 (by decide +kernel) (7, [0, 0, 0, 0, 0, 0, 0, 1], [2, 3, 4, 6, 5, 4, 3, 2]) (by decide +kernel)
  refine choose_le_card_of_chain (s := 8)
    ![vec 8 [0, 0, 0, 0, 0, 0, 0, 1], -datE8.cart 8 7, -datE8.cart 8 6, -datE8.cart 8 5, -datE8.cart 8 4, -datE8.cart 8 3, -datE8.cart 8 2, -datE8.cart 8 0]
    ![vec 8 [2, 3, 4, 6, 5, 4, 3, 2], -Pi.single 7 1, -Pi.single 6 1, -Pi.single 5 1, -Pi.single 4 1, -Pi.single 3 1, -Pi.single 2 1, -Pi.single 0 1]
    (fun t => ?_) (by decide +kernel) hvS 0 (x := x) hx
  fin_cases t
  exacts [ht, hs 7, hs 6, hs 5, hs 4, hs 3, hs 2, hs 0]

theorem bigE6 (x : ℕ) (h : 3 < x) : 4 * x ^ 2 + 48 * x ≤ 3 * ((x + 5).choose 5 + 1) := by
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ x from h)
  have h1 := Nat.ascFactorial_eq_factorial_mul_choose (4 + y) 5
  simp only [Nat.ascFactorial, Nat.factorial] at h1
  nlinarith [Nat.zero_le (y ^ 5), Nat.zero_le (y ^ 4), Nat.zero_le (y ^ 3), Nat.zero_le (y ^ 2)]

theorem bigE7 (x : ℕ) (h : 2 < x) : 3 * x ^ 2 + 54 * x ≤ 2 * ((x + 7).choose 7 + 1) := by
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ x from h)
  have h1 := Nat.ascFactorial_eq_factorial_mul_choose (3 + y) 7
  simp only [Nat.ascFactorial, Nat.factorial] at h1
  nlinarith [Nat.zero_le (y ^ 7), Nat.zero_le (y ^ 6), Nat.zero_le (y ^ 5), Nat.zero_le (y ^ 4), Nat.zero_le (y ^ 3), Nat.zero_le (y ^ 2)]

theorem bigE8 (x : ℕ) (h : 2 < x) : 1 * x ^ 2 + 46 * x ≤ 1 * ((x + 8).choose 8 + 1) := by
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ x from h)
  have h1 := Nat.ascFactorial_eq_factorial_mul_choose (3 + y) 8
  simp only [Nat.ascFactorial, Nat.factorial] at h1
  nlinarith [Nat.zero_le (y ^ 8), Nat.zero_le (y ^ 7), Nat.zero_le (y ^ 6), Nat.zero_le (y ^ 5), Nat.zero_le (y ^ 4), Nat.zero_le (y ^ 3), Nat.zero_le (y ^ 2)]

end IntVector

universe u

open CategoryTheory AlgebraicGeometry RootPairing

namespace AlgebraicGeometry
namespace GroupScheme

open IntVector

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}

/-! ### The modules which define the Casimir operator -/

set_option maxRecDepth 100000

/-- Type `E_6`: the weights of the module with highest weight `ϖ_1`. -/
def orbitE6 : List (List ℤ) :=
  [[1, 0, 0, 0, 0, 0], [-1, 0, 1, 0, 0, 0], [0, 0, -1, 1, 0, 0], [0, 1, 0, -1, 1, 0], [0, -1, 0, 0, 1, 0], [0, 1, 0, 0, -1, 1], [0, -1, 0, 1, -1, 1], [0, 1,
    0, 0, 0, -1], [0, 0, 1, -1, 0, 1], [0, -1, 0, 1, 0, -1], [1, 0, -1, 0, 0, 1], [0, 0, 1, -1, 1, -1], [-1, 0, 0, 0, 0, 1], [1, 0, -1, 0, 1, -1], [0, 0, 1,
    0, -1, 0], [-1, 0, 0, 0, 1, -1], [1, 0, -1, 1, -1, 0], [-1, 0, 0, 1, -1, 0], [1, 1, 0, -1, 0, 0], [-1, 1, 1, -1, 0, 0], [1, -1, 0, 0, 0, 0], [-1, -1, 1,
    0, 0, 0], [0, 1, -1, 0, 0, 0], [0, -1, -1, 1, 0, 0], [0, 0, 0, -1, 1, 0], [0, 0, 0, 0, -1, 1], [0, 0, 0, 0, 0, -1]]

theorem isOrbitE6 : IsOrbit datE6 6 [1, 0, 0, 0, 0, 0] 6 orbitE6 := by constructor <;> decide +kernel

/-- Type `E_7`: the weights of the module with highest weight `ϖ_7`. -/
def orbitE7 : List (List ℤ) :=
  [[0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1, -1], [0, 0, 0, 0, 1, -1, 0], [0, 0, 0, 1, -1, 0, 0], [0, 1, 1, -1, 0, 0, 0], [0, -1, 1, 0, 0, 0, 0], [1, 1, -1,
    0, 0, 0, 0], [1, -1, -1, 1, 0, 0, 0], [-1, 1, 0, 0, 0, 0, 0], [-1, -1, 0, 1, 0, 0, 0], [1, 0, 0, -1, 1, 0, 0], [-1, 0, 1, -1, 1, 0, 0], [1, 0, 0, 0, -1,
    1, 0], [0, 0, -1, 0, 1, 0, 0], [-1, 0, 1, 0, -1, 1, 0], [1, 0, 0, 0, 0, -1, 1], [0, 0, -1, 1, -1, 1, 0], [-1, 0, 1, 0, 0, -1, 1], [1, 0, 0, 0, 0, 0, -1],
    [0, 1, 0, -1, 0, 1, 0], [0, 0, -1, 1, 0, -1, 1], [-1, 0, 1, 0, 0, 0, -1], [0, -1, 0, 0, 0, 1, 0], [0, 1, 0, -1, 1, -1, 1], [0, 0, -1, 1, 0, 0, -1], [0,
    -1, 0, 0, 1, -1, 1], [0, 1, 0, 0, -1, 0, 1], [0, 1, 0, -1, 1, 0, -1], [0, -1, 0, 1, -1, 0, 1], [0, -1, 0, 0, 1, 0, -1], [0, 1, 0, 0, -1, 1, -1], [0, 0,
    1, -1, 0, 0, 1], [0, -1, 0, 1, -1, 1, -1], [0, 1, 0, 0, 0, -1, 0], [1, 0, -1, 0, 0, 0, 1], [0, 0, 1, -1, 0, 1, -1], [0, -1, 0, 1, 0, -1, 0], [-1, 0, 0,
    0, 0, 0, 1], [1, 0, -1, 0, 0, 1, -1], [0, 0, 1, -1, 1, -1, 0], [-1, 0, 0, 0, 0, 1, -1], [1, 0, -1, 0, 1, -1, 0], [0, 0, 1, 0, -1, 0, 0], [-1, 0, 0, 0, 1,
    -1, 0], [1, 0, -1, 1, -1, 0, 0], [-1, 0, 0, 1, -1, 0, 0], [1, 1, 0, -1, 0, 0, 0], [-1, 1, 1, -1, 0, 0, 0], [1, -1, 0, 0, 0, 0, 0], [-1, -1, 1, 0, 0, 0,
    0], [0, 1, -1, 0, 0, 0, 0], [0, -1, -1, 1, 0, 0, 0], [0, 0, 0, -1, 1, 0, 0], [0, 0, 0, 0, -1, 1, 0], [0, 0, 0, 0, 0, -1, 1], [0, 0, 0, 0, 0, 0, -1]]

theorem isOrbitE7 : IsOrbit datE7 7 [0, 0, 0, 0, 0, 0, 1] 12 orbitE7 := by constructor <;> decide +kernel

theorem isOrbitE8 : IsOrbit datE8 8 [0, 0, 0, 0, 0, 0, 0, 1] 60 orbitE8 := by
  constructor
  · decide +kernel
  · -- Encode each weight by a natural number before checking distinctness.
    apply List.Nodup.of_map (fun l => l.foldl (fun n z => n * 5 + (z + 2).toNat) (0 : ℕ))
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply orbitE8_forall <;> as_aux_lemma => decide +kernel
  · apply orbitE8_forall <;> as_aux_lemma => decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

variable (p : ℕ) [hp : Fact p.Prime] [CharP k p]

theorem exists_isLabelled_E6 (ht : IsOfDynkinType I hred hT .E6) :
    ∃ (b : (reductiveRootDatum I hred hT).Base) (a : Fin 6 → rootSet I hT.isTorus), IsLabelled b a datE6 :=
  ht.exists_isLabelled (show ∀ i j : Fin 6, CartanMatrix.E 6 i j = datE6.cart 6 i j by
    intro i j; fin_cases i <;> fin_cases j <;> rfl)

theorem exists_isLabelled_E7 (ht : IsOfDynkinType I hred hT .E7) :
    ∃ (b : (reductiveRootDatum I hred hT).Base) (a : Fin 7 → rootSet I hT.isTorus), IsLabelled b a datE7 :=
  ht.exists_isLabelled (show ∀ i j : Fin 7, CartanMatrix.E 7 i j = datE7.cart 7 i j by
    intro i j; fin_cases i <;> fin_cases j <;> rfl)

theorem exists_isLabelled_E8 (ht : IsOfDynkinType I hred hT .E8) :
    ∃ (b : (reductiveRootDatum I hred hT).Base) (a : Fin 8 → rootSet I hT.isTorus), IsLabelled b a datE8 :=
  ht.exists_isLabelled (show ∀ i j : Fin 8, CartanMatrix.E 8 i j = datE8.cart 8 i j by
    intro i j; fin_cases i <;> fin_cases j <;> rfl)

/-! ### The bound -/


/-- **Type `E_6`:** a highest weight module with exactly two composition factors, with different restricted highest weights, has dimension at least `2 p`. -/
theorem exists_hwTwoMul_E6 (hsc : IsSimplyConnected I hred hT) (ht : IsOfDynkinType I hred hT .E6) (hp2 : p ≠ 2) :
    ∃ b : (reductiveRootDatum I hred hT).Base, HwTwoMul b p := by
  obtain ⟨b, a, hb⟩ := exists_isLabelled_E6 ht
  refine ⟨b, hb.hwTwoMul validE6 hsc (ht.subsingleton_groupRootComponent trivial) 0 isOrbitE6 growthE6 (X := 3) (N := 49) (by decide +kernel) (by decide) bigE6 p hp2
    ?_⟩
  rcases eq_three_or_five_le hp.1 hp2 with rfl | h5
  · exact .inr fun x hx => by have := succ_le_choose (s := 5) hx; omega
  · exact .inl ⟨h5, not_dvd_of_five_le (a := 2) (b := 2) hp.1 h5⟩

/-- **Type `E_7`:** a highest weight module with exactly two composition factors, with different restricted highest weights, has dimension at least `2 p`. -/
theorem exists_hwTwoMul_E7 (hsc : IsSimplyConnected I hred hT) (ht : IsOfDynkinType I hred hT .E7) (hp2 : p ≠ 2) :
    ∃ b : (reductiveRootDatum I hred hT).Base, HwTwoMul b p := by
  obtain ⟨b, a, hb⟩ := exists_isLabelled_E7 ht
  refine ⟨b, hb.hwTwoMul validE7 hsc (ht.subsingleton_groupRootComponent trivial) 0 isOrbitE7 growthE7 (X := 2) (N := 49) (by decide +kernel) (by decide) bigE7 p hp2
    ?_⟩
  rcases eq_three_or_five_le hp.1 hp2 with rfl | h5
  · exact .inr fun x hx => by have := succ_le_choose (s := 7) hx; omega
  · exact .inl ⟨h5, not_dvd_of_five_le (a := 4) (b := 1) hp.1 h5⟩

/-- **Type `E_8`:** a highest weight module with exactly two composition factors, with different restricted highest weights, has dimension at least `2 p`. -/
theorem exists_hwTwoMul_E8 (hsc : IsSimplyConnected I hred hT) (ht : IsOfDynkinType I hred hT .E8) (hp2 : p ≠ 2) :
    ∃ b : (reductiveRootDatum I hred hT).Base, HwTwoMul b p := by
  obtain ⟨b, a, hb⟩ := exists_isLabelled_E8 ht
  refine ⟨b, hb.hwTwoMul validE8 hsc (ht.subsingleton_groupRootComponent trivial) 0 isOrbitE8 growthE8 (X := 2) (N := 49) (by decide +kernel) (by decide) bigE8 p hp2
    ?_⟩
  by_cases h : p ≤ 5
  · exact .inr fun x hx => by have := succ_le_choose (s := 8) hx; omega
  · exact .inl ⟨by omega, fun h1 => h (eq_five_of_dvd (a := 3) (b := 1) hp.1 (by omega) h1).le⟩

end GroupScheme
end AlgebraicGeometry
