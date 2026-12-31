/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Foundations.Linear
import Mathlib.Algebra.Polynomial.Laurent.Roots

/-!
# Exactly when do unit values determine Laurent polynomials?

Over a commutative ring it suffices to separate single powers, even
with zero divisors. Subtracting a scalar multiple of the original sum
from a translate eliminates one exponent at a time.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {R : Type u} [CommRing R]

/-- Evaluation of a Laurent polynomial at a unit, over any commutative ring. -/
noncomputable def evalUnitAlgHom (t : Rˣ) : GmHopf R →ₐ[R] R where
  __ := LaurentPolynomial.eval₂ (RingHom.id R) t
  commutes' r := LaurentPolynomial.eval₂_C _ _ r

/-- No nonzero scalar can make distinct powers agree on all units. -/
def UnitsSeparatePowers (R : Type u) [CommRing R] : Prop :=
  ∀ i j : ℤ, i ≠ j → ∀ a : R,
    (∀ t : Rˣ, a * (↑(t ^ i) : R) = a * (↑(t ^ j) : R)) → a = 0

/-- For any relation among powers, translating the argument by u and
subtracting u^j times the original relation removes the exponent j.
Apply induction and then separation for the pairs (i,j). -/
theorem UnitsSeparatePowers.eq_zero_of_sum (hs : UnitsSeparatePowers R)
    (s : Finset ℤ) (a : ℤ → R) (h : ∀ t : Rˣ, ∑ i ∈ s, a i * (↑(t ^ i) : R) = 0) :
    ∀ i ∈ s, a i = 0 := by
  induction s using Finset.induction_on generalizing a with
  | empty => simp
  | @insert j s hj ih =>
    have he (i : ℤ) (hi : i ∈ s) : a i = 0 := by
      refine hs i j (ne_of_mem_of_not_mem hi hj) _ fun u => sub_eq_zero.mp ?_
      refine ih (fun l => a l * (↑(u ^ l) : R) - a l * (↑(u ^ j) : R)) (fun t => ?_) i hi
      have hz : ∑ l ∈ insert j s, (a l * (↑(u ^ l) : R) - a l * (↑(u ^ j) : R)) *
          (↑(t ^ l) : R) = 0 := by
        calc
          _ = (∑ l ∈ insert j s, a l * (↑((u * t) ^ l) : R)) -
              (∑ l ∈ insert j s, a l * (↑(t ^ l) : R)) * (↑(u ^ j) : R) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [mul_zpow, Units.val_mul]
            ring
          _ = _ := by rw [h, h, zero_mul, sub_zero]
      simpa only [Finset.sum_insert hj, sub_self, zero_mul, zero_add] using hz
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · have hz := h 1
      rw [Finset.sum_insert hj, Finset.sum_eq_zero fun l hl => by rw [he l hl, zero_mul]] at hz
      simpa using hz
    · exact he i hi

theorem evalUnitAlgHom_single (t : Rˣ) (i : ℤ) (a : R) :
    evalUnitAlgHom t (AddMonoidAlgebra.single i a) = a * (↑(t ^ i) : R) := by
  rw [LaurentPolynomial.single_eq_C_mul_T]
  exact LaurentPolynomial.eval₂_C_mul_T (RingHom.id R) t a i

/-- Faithful evaluation is equivalent to separation on binomials. -/
theorem unitsSeparatePowers_iff_laurent_ext :
    UnitsSeparatePowers R ↔ ∀ f g : GmHopf R,
      (∀ t : Rˣ, evalUnitAlgHom t f = evalUnitAlgHom t g) → f = g := by
  constructor
  · intro hs f g h
    let p : GmHopf R := f - g
    have hp : p = ∑ i ∈ p.coeff.support, AddMonoidAlgebra.single i (p.coeff i) := by
      apply AddMonoidAlgebra.coeff_injective
      simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single]
      exact (Finsupp.sum_single p.coeff).symm
    have hz (t : Rˣ) : ∑ i ∈ p.coeff.support, p.coeff i * (↑(t ^ i) : R) = 0 := by
      simp_rw [← evalUnitAlgHom_single, ← map_sum, ← hp]
      exact (map_sub _ f g).trans (sub_eq_zero.mpr (h t))
    have hh := hs.eq_zero_of_sum _ _ hz
    apply sub_eq_zero.mp
    change p = 0
    rw [hp]
    exact Finset.sum_eq_zero fun i hi => by rw [hh i hi]; simp
  · intro hl i j hij a h
    have he := hl (AddMonoidAlgebra.single i a) (AddMonoidAlgebra.single j a)
      (fun t => by rw [evalUnitAlgHom_single, evalUnitAlgHom_single, h])
    have hx := congrArg (fun p : GmHopf R => p.coeff i) he
    simpa only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hij] using hx

/-- A Laurent polynomial identity can be tested on any infinite subset
of the units of a domain. -/
theorem laurent_ext_of_infinite_subset [IsDomain R] {s : Set Rˣ} (hs : s.Infinite)
    {f g : GmHopf R} (h : ∀ t ∈ s, evalUnitAlgHom t f = evalUnitAlgHom t g) : f = g := by
  apply LaurentPolynomial.eq_of_infinite_smeval_eq (S := R)
  refine hs.mono fun t ht => ?_
  change f.smeval t = g.smeval t
  rw [← LaurentPolynomial.eval₂_eq_smeval, ← LaurentPolynomial.eval₂_eq_smeval]
  exact h t ht

theorem laurent_ext_of_units [IsDomain R] [Infinite Rˣ] {f g : GmHopf R}
    (h : ∀ t : Rˣ, evalUnitAlgHom t f = evalUnitAlgHom t g) : f = g :=
  laurent_ext_of_infinite_subset Set.infinite_univ fun t _ => h t

/-- Distinct integer powers cannot agree on an infinite subset of
the units in a domain. -/
theorem eq_of_zpow_eq_on_infinite [IsDomain R] {i j : ℤ} {s : Set Rˣ}
    (hs : s.Infinite) (h : ∀ t ∈ s, t ^ i = t ^ j) : i = j := by
  have he : (AddMonoidAlgebra.single i 1 : GmHopf R) = AddMonoidAlgebra.single j 1 :=
    laurent_ext_of_infinite_subset hs fun t ht => by
      rw [evalUnitAlgHom_single, evalUnitAlgHom_single, h t ht]
  by_contra hij
  have hx := congrArg (fun p : GmHopf R => p.coeff i) he
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne hij, one_ne_zero] at hx

theorem unitsSeparatePowers_of_infinite_units [IsDomain R] [Infinite Rˣ] :
    UnitsSeparatePowers R :=
  unitsSeparatePowers_iff_laurent_ext.mpr fun _ _ => laurent_ext_of_units

theorem UnitsSeparatePowers.infinite_units [Nontrivial R] (hs : UnitsSeparatePowers R) :
    Infinite Rˣ := by
  by_contra! hf
  have hn : (Nat.card Rˣ : ℤ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  refine one_ne_zero (hs _ _ hn 1 fun t => ?_)
  rw [zpow_natCast, pow_card_eq_one', zpow_zero]

theorem unitsSeparatePowers_iff_infinite_units [IsDomain R] :
    UnitsSeparatePowers R ↔ Infinite Rˣ :=
  ⟨UnitsSeparatePowers.infinite_units, fun _ => unitsSeparatePowers_of_infinite_units⟩

/-- The unit group of an infinite field is infinite. -/
theorem infinite_units_of_infinite_field {k : Type*} [Field k] [Infinite k] : Infinite kˣ := by
  rw [← Set.infinite_range_iff (Units.val_injective (α := k))]
  refine (Set.finite_singleton (0 : k)).infinite_compl.mono ?_
  intro x hx
  exact ⟨Units.mk0 x hx, rfl⟩

end AlgebraicGeometry.GroupScheme
