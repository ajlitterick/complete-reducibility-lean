/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.E8Eleven.Model

/-!
# The two cases for `E₈` in characteristic `11`

This file contains no groups. It states what is known about the values `X` of the simple roots of type `E₈` in two cases, and some properties of the list of roots.

* `Facts`: the trace, and strings, on sets which are closed under a relation.
* `CaseI`: all values are divisible by `q`.
* `CaseII`: some values are not divisible by `q`. The roots with a value which is divisible by `q` are those whose coefficients in a set `A` are zero.
* `fnL`, `fn_check`: a functional on the root lattice with prescribed zeros.
-/

open SL2Poly SL2Restricted SL2Restricted.IsRestricted

universe u

set_option linter.unusedSectionVars false

set_option Elab.async false

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1
namespace Eleven

/-- The vectors whose coefficients in `A` are zero. -/
def UA (A : Finset (Fin 8)) (l : List ℤ) : Prop := ∀ s ∈ A, l.getD s 0 = 0

instance (A : Finset (Fin 8)) : DecidablePred (UA A) := fun _ => inferInstanceAs (Decidable (∀ s ∈ A, _))

/-- A step by a root of the Levi subgroup of value `2`. -/
def RStep (X e : Fin 8 → ℤ) (A : Finset (Fin 8)) (l l' : List ℤ) : Prop := ∃ r ∈ Z8, UA A r ∧ val e r = 0 ∧ val X r = 2 ∧ ∀ s : Fin 8, l'.getD s 0 = l.getD s 0 + r.getD s 0

/-- A step in a level. -/
def LStep (e : Fin 8 → ℤ) (A : Finset (Fin 8)) (l l' : List ℤ) : Prop := UA A l ∧ UA A l' ∧ val e l' = val e l

/-- The consequences of the theory of strings. -/
structure Facts (X : Fin 8 → ℤ) (U : List ℤ → Prop) (R : List ℤ → List ℤ → Prop) : Prop where
  tr : ∀ (C : List ℤ → Prop) [DecidablePred C], Model.Clo U R C → (11 : ℤ) ∣ ((Z8.filter C).map (val X)).sum
  up : ∀ (C : List ℤ → Prop) [DecidablePred C], Model.Clo U R C → ∀ m : ℤ, ¬ (11 : ℤ) ∣ m → (C (zer 8) → m ≠ 2) →
    (Z8.filter fun l => C l ∧ val X l = m - 2).length < (Z8.filter fun l => C l ∧ val X l = m).length → ∀ n : ℕ, n + m % 11 ≤ 11 → ∃ l, (l ∈ Z8 ∨ l = zer 8) ∧ C l ∧ val X l = m + 2 * n
  down : ∀ (C : List ℤ → Prop) [DecidablePred C], Model.Clo U R C → ∀ m : ℤ, ¬ (11 : ℤ) ∣ m → (C (zer 8) → m ≠ 2) →
    (Z8.filter fun l => C l ∧ val X l = -(m - 2)).length < (Z8.filter fun l => C l ∧ val X l = -m).length → ∀ n : ℕ, n + m % 11 ≤ 11 → ∃ l, (l ∈ Z8 ∨ l = zer 8) ∧ C l ∧ val X l = -(m + 2 * n)
  eig : ∀ (C : List ℤ → Prop) [DecidablePred C], Model.Clo U R C → ∀ (t : ℤ) (ks : List ℕ), (C (zer 8) → 0 < t) →
    (∀ k ∈ ks, 0 < k ∧ ¬ (11 : ℤ) ∣ -t - 2 * k ∧ k + (-t - 2 * k) % 11 ≤ 11 ∧ (Z8.filter fun l => C l ∧ val X l = t + 2 * k + 2).length < (Z8.filter fun l => C l ∧ val X l = t + 2 * k).length) →
    (ks.map fun k : ℕ => (k * (-t - k - 1)) % (11 : ℤ)).Nodup → ks.length ≤ (Z8.filter fun l => C l ∧ val X l = t).length

instance fact_eleven : Fact (Nat.Prime 11) := ⟨by norm_num⟩

theorem Model.facts {k : Type u} [Field k] [IsAlgClosed k] [CharP k 11] {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : Matrix.SpecialLinearGroup (Fin 2) k →* Module.End k (ι → k)}
    {w : ι → ℤ} {V : ι → List ℤ} {i : ℕ} {X : Fin 8 → ℤ} {U : List ℤ → Prop} {R : List ℤ → List ℤ → Prop} (M : Model σ w V (11 ^ i) X U R) : Facts X U R where
  tr _ _ hC := M.tr hC
  up _ _ hC _ hm hm2 hlt _ hn := M.up hC hm hm2 hlt hn
  down _ _ hC _ hm hm2 hlt _ hn := M.down hC hm hm2 hlt hn
  eig _ _ hC t ks ht hks hnd := M.eig hC t ks ht hks hnd

/-- **The first case**: all values are divisible by `q`. -/
structure CaseI (X e : Fin 8 → ℤ) : Prop where
  he : ∀ s, 0 ≤ e s
  hX : ∀ s, e s = 0 → 0 ≤ X s
  chain : ∃ l₀ ∈ Z8, ∃ l₁ ∈ Z8, ∃ l₂ ∈ Z8, 0 < val e l₀ ∧ val X l₀ = -20 ∧ Reach (fun l l' => l ∈ Z8 ∧ RStep X e ∅ l l') 9 l₀ l₁ ∧ (∀ s : Fin 8, l₁.getD s 0 ≤ l₂.getD s 0) ∧ val e l₂ = val e l₁ ∧ val X l₂ = val X l₁ + 22
  facts : Facts X (fun _ => True) (RStep X e ∅)
  sum : ∀ κ : Fin 8 → ℤ, (∃ s, e s ≠ 0 ∧ κ s ≠ 0) → ((Z8.filter fun l => ∀ s : Fin 8, e s ≠ 0 → l.getD s 0 = κ s).map (val X)).sum = 0
  lis : ∃ i, ∀ j, 0 < e j → (∀ s, s ≠ j → e s = 0) → Lis 11 i 8 Z8 j fun s => X s * (11 ^ i : ℕ)
  last : 0 < e 0 → (∀ s, s ≠ 0 → e s = 0) → X ≠ ![-26, 2, 2, 2, 2, 2, 2, 12]

/-- **The second case**: some values are not divisible by `q`. -/
structure CaseII (X e : Fin 8 → ℤ) (A : Finset (Fin 8)) : Prop where
  ne : A.Nonempty
  he : ∀ s, s ∉ A → 0 ≤ e s
  hX : ∀ s, s ∉ A → e s = 0 → 0 ≤ X s
  hA : ∀ s ∈ A, X s = 0
  chain : ∃ l₀ ∈ Z8, ∃ l₁ ∈ Z8, UA A l₀ ∧ 0 < val e l₀ ∧ val X l₀ = -20 ∧ Reach (fun l l' => l ∈ Z8 ∧ RStep X e A l l') 9 l₀ l₁
  facts : Facts X (UA A) (LStep e A)
  sym : ∀ n : ℤ, n ≠ 0 → ∀ v, (Z8.filter fun l => (UA A l ∧ val e l = n) ∧ val X l = v).length = (Z8.filter fun l => (UA A l ∧ val e l = n) ∧ val X l = -v).length

/-! ### The list of roots -/

theorem sign_Z8 : ∀ r ∈ Z8, (∀ s : Fin 8, 0 ≤ r.getD s 0) ∨ ∀ s : Fin 8, r.getD s 0 ≤ 0 := by decide +kernel

theorem ne_zero_Z8 : ∀ r ∈ Z8, ∃ s : Fin 8, r.getD s 0 ≠ 0 := by decide +kernel

/-- A root of the Levi subgroup with a positive value is positive. -/
theorem pos_of {x e : Fin 8 → ℤ} {A : Finset (Fin 8)} (he : ∀ s, s ∉ A → 0 ≤ e s) (hx : ∀ s, s ∉ A → e s = 0 → 0 ≤ x s) {r : List ℤ} (hr : r ∈ Z8) (hA : UA A r) (h0 : val e r = 0)
    (h1 : 0 < val x r) : (∀ s : Fin 8, 0 ≤ r.getD s 0) ∧ (∀ s : Fin 8, e s ≠ 0 → r.getD s 0 = 0) ∧ ∀ s : Fin 8, r.getD s 0 ≠ 0 → x s ≤ val x r := by
  have key : ∀ s : Fin 8, s ∉ A → e s ≠ 0 → r.getD s 0 = 0 := by
    intro s hs hes
    rcases sign_Z8 r hr with h | h
    · have h2 : ∀ t ∈ Finset.univ, 0 ≤ r.getD (t : Fin 8) 0 * e t := fun t _ => by
        by_cases ht : t ∈ A
        · rw [hA t ht, zero_mul]
        · exact mul_nonneg (h t) (he t ht)
      exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg h2).1 h0 s (Finset.mem_univ s))).resolve_right hes
    · have h2 : ∀ t ∈ Finset.univ, r.getD (t : Fin 8) 0 * e t ≤ 0 := fun t _ => by
        by_cases ht : t ∈ A
        · rw [hA t ht, zero_mul]
        · exact mul_nonpos_of_nonpos_of_nonneg (h t) (he t ht)
      exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonpos h2).1 h0 s (Finset.mem_univ s))).resolve_right hes
  have key' : ∀ s : Fin 8, r.getD s 0 ≠ 0 → s ∉ A ∧ 0 ≤ x s := fun s hs => by
    have h2 : s ∉ A := fun h => hs (hA s h)
    exact ⟨h2, hx s h2 (by by_contra h3; exact hs (key s h2 h3))⟩
  have hpos : ∀ s : Fin 8, 0 ≤ r.getD s 0 := by
    rcases sign_Z8 r hr with h | h
    · exact h
    · refine absurd h1 (not_lt.2 (Finset.sum_nonpos fun s _ => ?_))
      by_cases hs : r.getD (s : ℕ) 0 = 0
      · rw [hs, zero_mul]
      · exact mul_nonpos_of_nonpos_of_nonneg (h s) (key' s hs).2
  refine ⟨hpos, fun s hs => ?_, fun s hs => ?_⟩
  · by_cases ht : s ∈ A
    · exact hA s ht
    · exact key s ht hs
  · have h2 : ∀ t ∈ Finset.univ, 0 ≤ r.getD (t : Fin 8) 0 * x t := fun t _ => by
      by_cases ht : r.getD (t : ℕ) 0 = 0
      · rw [ht, zero_mul]
      · exact mul_nonneg (hpos t) (key' t ht).2
    refine le_trans ?_ (Finset.single_le_sum h2 (Finset.mem_univ s))
    have h3 : 1 ≤ r.getD (s : ℕ) 0 := by have := hpos s; omega
    exact le_mul_of_one_le_left (key' s hs).2 h3

/-! ### Functionals with given zeros -/

/-- The coefficients of the highest root. -/
def hi : List ℤ := [2, 3, 4, 6, 5, 4, 3, 2]

theorem hi_mem : hi ∈ Z8 := by decide +kernel

theorem hi_max : ∀ r ∈ Z8, ∀ s : Fin 8, r.getD s 0 ≤ hi.getD s 0 ∧ -hi.getD s 0 ≤ r.getD s 0 := by decide +kernel

theorem sum_hi : ((Z8.map fun r => r.getD 7 0 * r.getD 7 0).sum = 120) ∧ ∀ s : Fin 8, (Z8.map fun r => r.getD 7 0 * r.getD s 0).sum = 60 * hi.getD s 0 := by decide +kernel

/-- A generic vector. -/
def tg : List ℤ := [14, 51, 42, 13, 57, 91, 73, 66]

/-- The functional for the support `S`. -/
def fnL (S : List Bool) : List ℤ :=
  let P := List.zip S (List.zip hi tg)
  let a := (P.map fun x => if x.1 then x.2.1 * x.2.1 else 0).sum
  let b := (P.map fun x => if x.1 then x.2.1 * x.2.2 else 0).sum
  P.map fun x => if x.1 then x.2.2 * a - x.2.1 * b else 0

/-- The scalar product of two lists. -/
def dotL : List ℤ → List ℤ → ℤ
  | x :: l, y :: m => x * y + dotL l m
  | _, _ => 0

/-- All lists of `n` truth values. -/
def allB : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allB n).flatMap fun l => [true :: l, false :: l]

/-- The entries of `r` in `S` are proportional to those of the highest root; it is sufficient to compare with the first element of `S`. -/
def propL : List Bool → List ℤ → List ℤ → Bool
  | true :: S, x :: r, m :: h => (List.zip S (List.zip r h)).all fun y => !y.1 || y.2.1 * m == x * y.2.2
  | false :: S, _ :: r, _ :: h => propL S r h
  | _, _, _ => true

theorem dotL_eq : ∀ {n : ℕ} {l m : List ℤ}, l.length = n → m.length = n → dotL l m = ∑ s : Fin n, l.getD s 0 * m.getD s 0
  | 0, l, m, hl, _ => by rw [List.length_eq_zero_iff.1 hl]; simp [dotL]
  | n + 1, l, m, hl, hm => by
    obtain ⟨x, l, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    obtain ⟨y, m, rfl⟩ := List.exists_cons_of_length_eq_add_one hm
    rw [dotL, dotL_eq (n := n) (by simpa using hl) (by simpa using hm), Fin.sum_univ_succ]
    simp

theorem length_Z8 : ∀ r ∈ Z8, r.length = 8 := by decide +kernel

theorem mem_allB : ∀ S : List Bool, S ∈ allB S.length
  | [] => by simp [allB]
  | x :: S => by
    rw [List.length_cons, allB, List.mem_flatMap]
    exact ⟨S, mem_allB S, by cases x <;> simp⟩

theorem propL_zip : ∀ {S : List Bool} {r h : List ℤ} {x m : ℤ}, S.length = r.length → r.length = h.length →
    ((List.zip S (List.zip r h)).all (fun y => !y.1 || y.2.1 * m == x * y.2.2) = true ↔ ∀ j : ℕ, S.getD j false = true → r.getD j 0 * m = x * h.getD j 0)
  | [], [], [], _, _, _, _ => by simp
  | s :: S, y :: r, z :: h, x, m, h1, h2 => by
    rw [List.zip_cons_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, propL_zip (by simpa using h1) (by simpa using h2)]
    constructor
    · rintro ⟨h3, h4⟩ (_ | j) hj
      · simp only [List.getD_cons_zero] at hj ⊢
        rw [hj] at h3; simpa using h3
      · simpa using h4 j (by simpa using hj)
    · intro h3
      refine ⟨?_, fun j hj => by simpa using h3 (j + 1) (by simpa using hj)⟩
      cases s
      · rfl
      · simpa using h3 0 (by simp)

/-- The meaning of `propL`. -/
theorem propL_spec : ∀ {S : List Bool} {r h : List ℤ}, S.length = r.length → r.length = h.length → propL S r h = true → (∃ i, S.getD i false = true) →
    ∃ i : ℕ, S.getD i false = true ∧ ∀ j : ℕ, S.getD j false = true → r.getD j 0 * h.getD i 0 = r.getD i 0 * h.getD j 0
  | [], [], [], _, _, _, ⟨i, hi⟩ => by simp at hi
  | true :: S, y :: r, z :: h, h1, h2, h3, _ => by
    rw [propL, propL_zip (by simpa using h1) (by simpa using h2)] at h3
    refine ⟨0, rfl, fun j hj => ?_⟩
    rcases j with _ | j
    · rfl
    · simpa using h3 j (by simpa using hj)
  | false :: S, y :: r, z :: h, h1, h2, h3, ⟨i, hi⟩ => by
    rcases i with _ | i
    · simp at hi
    · obtain ⟨i, h4, h5⟩ := propL_spec (S := S) (by simpa using h1) (by simpa using h2) h3 ⟨i, by simpa using hi⟩
      refine ⟨i + 1, by simpa using h4, fun j hj => ?_⟩
      rcases j with _ | j
      · simp at hj
      · simpa using h5 j (by simpa using hj)

theorem propL_of : ∀ {S : List Bool} {r h : List ℤ} (m : ℤ), S.length = r.length → r.length = h.length → (∀ j : ℕ, S.getD j false = true → r.getD j 0 = m * h.getD j 0) → propL S r h = true
  | [], [], [], _, _, _, _ => rfl
  | true :: S, y :: r, z :: h, m, h1, h2, h3 => by
    rw [propL, propL_zip (by simpa using h1) (by simpa using h2)]
    intro j hj
    have h4 := h3 0 rfl
    have h5 := h3 (j + 1) (by simpa using hj)
    simp only [List.getD_cons_zero, List.getD_cons_succ] at h4 h5
    rw [h4, h5]; ring
  | false :: S, y :: r, z :: h, m, h1, h2, h3 => by
    rw [propL]
    exact propL_of m (by simpa using h1) (by simpa using h2) fun j hj => by simpa using h3 (j + 1) (by simpa using hj)

theorem length_fnL (S : List Bool) (hS : S.length = 8) : (fnL S).length = 8 := by simp [fnL, hS, hi, tg]

/-- The test for the functional `f`. -/
def fnT (S : List Bool) (f : List ℤ) : Bool := Z8.all fun r => (dotL r f == 0) == propL S r hi

theorem all_split {α : Type*} {l : List α} {f : α → Bool} (n : ℕ) (h : (l.take n).all f = true) (h' : (l.drop n).all f = true) : l.all f = true := by
  rw [← List.take_append_drop n l, List.all_append, h, h']; rfl

theorem fn_check_0 : (((allB 8).drop 0).take 32).all (fun S => fnT S (fnL S)) = true := by decide +kernel

theorem fn_check_1 : (((allB 8).drop 32).take 32).all (fun S => fnT S (fnL S)) = true := by decide +kernel

theorem fn_check_2 : (((allB 8).drop 64).take 32).all (fun S => fnT S (fnL S)) = true := by decide +kernel

theorem fn_check_3 : (((allB 8).drop 96).take 32).all (fun S => fnT S (fnL S)) = true := by decide +kernel

theorem fn_check_4 : (((allB 8).drop 128).take 32).all (fun S => fnT S (fnL S)) = true := by decide +kernel

theorem fn_check_5 : (((allB 8).drop 160).take 32).all (fun S => fnT S (fnL S)) = true := by decide +kernel

theorem fn_check_6 : (((allB 8).drop 192).take 32).all (fun S => fnT S (fnL S)) = true := by decide +kernel

theorem fn_check_7 : (((allB 8).drop 224).take 32).all (fun S => fnT S (fnL S)) = true := by decide +kernel

theorem fn_check_all : (allB 8).all (fun S => fnT S (fnL S)) = true := by
  refine all_split (l := (allB 8).drop 0) 32 fn_check_0 ?_
  rw [List.drop_drop]
  refine all_split (l := (allB 8).drop 32) 32 fn_check_1 ?_
  rw [List.drop_drop]
  refine all_split (l := (allB 8).drop 64) 32 fn_check_2 ?_
  rw [List.drop_drop]
  refine all_split (l := (allB 8).drop 96) 32 fn_check_3 ?_
  rw [List.drop_drop]
  refine all_split (l := (allB 8).drop 128) 32 fn_check_4 ?_
  rw [List.drop_drop]
  refine all_split (l := (allB 8).drop 160) 32 fn_check_5 ?_
  rw [List.drop_drop]
  refine all_split (l := (allB 8).drop 192) 32 fn_check_6 ?_
  rw [List.drop_drop]
  exact all_split (l := (allB 8).drop 224) 32 fn_check_7 (by decide +kernel)

theorem fn_check : ∀ S ∈ allB 8, ∀ r ∈ Z8, (dotL r (fnL S) == 0) = propL S r hi := fun S hS r hr =>
  beq_iff_eq.1 (List.all_eq_true.1 (List.all_eq_true.1 fn_check_all S hS) r hr)

end Eleven
end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
