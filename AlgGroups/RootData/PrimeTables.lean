/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import Mathlib.LinearAlgebra.RootSystem.Defs

/-!
# Tables of bad/good/torsion primes by Dynkin type, and root subsets of a root datum

1. `SimpleDynkinType` and the tables `IsBadPrime`, `IsGoodChar`, `IsVeryGoodChar`,
   `IsTorsionPrime`, written out by cases (the link to highest-root coefficients is in
   `AlgGroups.RootData.DynkinClassification`).
2. `parabolicRoots`, `leviRoots`, `unipotentRoots` of a Mathlib `RootDatum` and a cocharacter,
   with their closure properties.
-/


universe u

namespace AlgebraicGeometry

namespace GroupScheme

/-! ### Tables of Good, Very Good, Bad, and Torsion Primes by Dynkin Type -/

section PrimesAndTypes

/-- The irreducible Dynkin types of simple algebraic groups. -/
inductive SimpleDynkinType : Type
  | A (n : ℕ)
  | B (n : ℕ)
  | C (n : ℕ)
  | D (n : ℕ)
  | G2
  | F4
  | E6
  | E7
  | E8
  deriving DecidableEq, Repr

namespace SimpleDynkinType

/-- The rank of a simple Dynkin type. -/
def rank : SimpleDynkinType → ℕ
  | A n => n
  | B n => n
  | C n => n
  | D n => n
  | G2 => 2
  | F4 => 4
  | E6 => 6
  | E7 => 7
  | E8 => 8

/-- Predicate distinguishing the five exceptional Dynkin types `G₂, F₄, E₆, E₇, E₈`. -/
def isExceptional : SimpleDynkinType → Prop
  | G2 | F4 | E6 | E7 | E8 => True
  | _ => False

/-- The bad primes of a simple Dynkin type, written out as a table. (A prime is bad if it divides a
coefficient of the highest root in a simple root basis; this definition is by cases, and
`isBadPrime_iff_exists_dvd_highestRootCoeff` proves that it agrees.) It is meant for canonical types; for example `B 1` and `D 3` have the
types `A 1` and `A 3`, but the table gives `2` for them.
* none for `A_n`,
* `2` for `B_n, C_n, D_n`,
* `2, 3` for `G_2, F_4, E_6, E_7`,
* `2, 3, 5` for `E_8`. -/
def IsBadPrime : SimpleDynkinType → ℕ → Prop
  | A _, _ => False
  | B _, p => p = 2
  | C _, p => p = 2
  | D _, p => p = 2
  | G2, p => p = 2 ∨ p = 3
  | F4, p => p = 2 ∨ p = 3
  | E6, p => p = 2 ∨ p = 3
  | E7, p => p = 2 ∨ p = 3
  | E8, p => p = 2 ∨ p = 3 ∨ p = 5

/-- A characteristic `p` (`0` or a prime) is good for `t` if `p` is not a bad prime for `t`. -/
def IsGoodChar (t : SimpleDynkinType) (p : ℕ) : Prop :=
  ¬ t.IsBadPrime p

/-- A characteristic `p` is very good for `t` if it is good for `t` and, when `t = A_n` and
`p ≠ 0`, `p` does not divide `n + 1`. -/
def IsVeryGoodChar : SimpleDynkinType → ℕ → Prop
  | A n, p => p = 0 ∨ ¬ (p ∣ n + 1)
  | t, p => t.IsGoodChar p

/-- Steinberg's torsion primes for a simply connected simple algebraic group of type `t`, written
out as a table (the primes dividing the torsion of `H*(G, ℤ)`; the table is not derived from this,
nor is the relation to non-toral elementary abelian `p`-subgroups formalised):
* none for `A_n, C_n`,
* `2` for `B_n` (`n ≥ 3`), `D_n` (`n ≥ 4`), `G_2`,
* `2, 3` for `F_4, E_6, E_7`,
* `2, 3, 5` for `E_8`. -/
def IsTorsionPrime : SimpleDynkinType → ℕ → Prop
  | A _, _ => False
  | C _, _ => False
  | B n, p => 3 ≤ n ∧ p = 2
  | D n, p => 4 ≤ n ∧ p = 2
  | G2, p => p = 2
  | F4, p => p = 2 ∨ p = 3
  | E6, p => p = 2 ∨ p = 3
  | E7, p => p = 2 ∨ p = 3
  | E8, p => p = 2 ∨ p = 3 ∨ p = 5

/-- Every torsion prime of a simple Dynkin type is a bad prime (finite check against the tables). -/
theorem isTorsionPrime_imp_isBadPrime (t : SimpleDynkinType) (p : ℕ) :
    t.IsTorsionPrime p → t.IsBadPrime p := by
  cases t <;> simp [IsTorsionPrime, IsBadPrime]
  tauto

/-- Characteristic `0` is good for every simple Dynkin type (table check). -/
theorem isGoodChar_zero (t : SimpleDynkinType) : t.IsGoodChar 0 := by
  cases t <;> simp [IsGoodChar, IsBadPrime]

/-- Characteristic `0` is very good for every simple Dynkin type. -/
theorem isVeryGoodChar_zero (t : SimpleDynkinType) : t.IsVeryGoodChar 0 := by
  cases t <;> simp [IsVeryGoodChar, IsGoodChar, IsBadPrime]

/-- Every characteristic `p > 5` is good for every simple Dynkin type (table check). -/
theorem isGoodChar_of_gt_five (t : SimpleDynkinType) {p : ℕ} (hp : 5 < p) :
    t.IsGoodChar p := by
  cases t <;> simp [IsGoodChar, IsBadPrime] <;> omega

/-- For exceptional Dynkin types (`G₂, F₄, E₆, E₇, E₈`), very good characteristic coincides with
good characteristic (table check). -/
theorem isVeryGoodChar_iff_isGoodChar_of_exceptional {t : SimpleDynkinType}
    (ht : t.isExceptional) (p : ℕ) :
    t.IsVeryGoodChar p ↔ t.IsGoodChar p := by
  cases t <;> simp_all [isExceptional, IsVeryGoodChar, IsGoodChar]

/-- For `G₂`, `3` is a bad prime that is *not* a torsion prime (table check). -/
theorem G2_three_bad_not_torsion :
    SimpleDynkinType.G2.IsBadPrime 3 ∧ ¬ SimpleDynkinType.G2.IsTorsionPrime 3 := by
  simp [IsBadPrime, IsTorsionPrime]

end SimpleDynkinType

end PrimesAndTypes

/-! ### Parabolic, Levi, and Unipotent Root Subsets of Mathlib's `RootDatum` -/

section RootDatumSubsets

variable {I X₁ X₂ : Type*} [AddCommGroup X₁] [AddCommGroup X₂]

/-- The parabolic set of roots `Ψ_P(c) = {α ∈ Φ | ⟨α, c⟩ ≥ 0}` determined by a cocharacter
`c : X₂` in a root datum `P : RootDatum I X₁ X₂`. -/
def parabolicRoots (P : RootDatum I X₁ X₂) (c : X₂) : Set I :=
  {i : I | 0 ≤ P.toLinearMap (P.root i) c}

/-- The Levi subsystem of roots `Ψ_L(c) = {α ∈ Φ | ⟨α, c⟩ = 0}` determined by `c : X₂`. -/
def leviRoots (P : RootDatum I X₁ X₂) (c : X₂) : Set I :=
  {i : I | P.toLinearMap (P.root i) c = 0}

/-- The unipotent (strictly positive) root subset `Ψ_U(c) = {α ∈ Φ | ⟨α, c⟩ > 0}`. -/
def unipotentRoots (P : RootDatum I X₁ X₂) (c : X₂) : Set I :=
  {i : I | 0 < P.toLinearMap (P.root i) c}

lemma leviRoots_subset_parabolicRoots (P : RootDatum I X₁ X₂) (c : X₂) :
    leviRoots P c ⊆ parabolicRoots P c :=
  fun _ hi => le_of_eq hi.symm

lemma unipotentRoots_subset_parabolicRoots (P : RootDatum I X₁ X₂) (c : X₂) :
    unipotentRoots P c ⊆ parabolicRoots P c :=
  fun i hi => le_of_lt (show 0 < P.toLinearMap (P.root i) c from hi)

lemma disjoint_leviRoots_unipotentRoots (P : RootDatum I X₁ X₂) (c : X₂) :
    Disjoint (leviRoots P c) (unipotentRoots P c) := by
  rw [Set.disjoint_left]
  intro i h0 hpos
  exact (ne_of_gt hpos) h0

lemma parabolicRoots_eq_union (P : RootDatum I X₁ X₂) (c : X₂) :
    parabolicRoots P c = leviRoots P c ∪ unipotentRoots P c := by
  ext i
  simp only [parabolicRoots, leviRoots, unipotentRoots, Set.mem_ofPred_eq, Set.mem_union]
  omega

/-- Opposite parabolic root subsets intersect in the Levi root subset:
`Ψ_P(c) ∩ Ψ_P(-c) = Ψ_L(c)`. -/
lemma parabolicRoots_inter_neg (P : RootDatum I X₁ X₂) (c : X₂) :
    parabolicRoots P c ∩ parabolicRoots P (-c) = leviRoots P c := by
  ext i
  simp only [parabolicRoots, leviRoots, Set.mem_inter_iff, Set.mem_ofPred_eq, map_neg]
  omega

/-- `parabolicRoots P c` is closed under root addition. -/
lemma parabolicRoots_closed_add (P : RootDatum I X₁ X₂) (c : X₂) {i j k : I}
    (hi : i ∈ parabolicRoots P c) (hj : j ∈ parabolicRoots P c)
    (hsum : P.root k = P.root i + P.root j) :
    k ∈ parabolicRoots P c := by
  change 0 ≤ P.toLinearMap (P.root k) c
  rw [hsum, map_add, LinearMap.add_apply]
  exact add_nonneg hi hj

/-- `leviRoots P c` is closed under root addition. -/
lemma leviRoots_closed_add (P : RootDatum I X₁ X₂) (c : X₂) {i j k : I}
    (hi : i ∈ leviRoots P c) (hj : j ∈ leviRoots P c)
    (hsum : P.root k = P.root i + P.root j) :
    k ∈ leviRoots P c := by
  change P.toLinearMap (P.root k) c = 0
  rw [hsum, map_add, LinearMap.add_apply, hi, hj, add_zero]

/-- `unipotentRoots P c` is closed under root addition. -/
lemma unipotentRoots_closed_add (P : RootDatum I X₁ X₂) (c : X₂) {i j k : I}
    (hi : i ∈ unipotentRoots P c) (hj : j ∈ unipotentRoots P c)
    (hsum : P.root k = P.root i + P.root j) :
    k ∈ unipotentRoots P c := by
  change 0 < P.toLinearMap (P.root k) c
  rw [hsum, map_add, LinearMap.add_apply]
  exact add_pos hi hj

/-- `leviRoots P c` is symmetric (`α ∈ Ψ_L(c) ↔ -α ∈ Ψ_L(c)`). -/
lemma leviRoots_neg_root (P : RootDatum I X₁ X₂) (c : X₂) {i j : I}
    (hi : i ∈ leviRoots P c) (hneg : P.root j = -P.root i) :
    j ∈ leviRoots P c := by
  change P.toLinearMap (P.root j) c = 0
  rw [hneg, map_neg, LinearMap.neg_apply, hi, neg_zero]

end RootDatumSubsets

end GroupScheme

end AlgebraicGeometry
