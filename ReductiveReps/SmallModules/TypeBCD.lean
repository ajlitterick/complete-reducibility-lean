/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.SimpleFactors.Simple
import ReductiveReps.HighestWeight.Casimir
import ReductiveReps.HighestWeight.DominantCoroot
import ReductiveReps.HighestWeight.LinkedLevi
import ReductiveReps.HighestWeight.PAdic
import ReductiveReps.SmallModules.CountBCD
import ReductiveReps.SmallModules.Reduction

/-!
# Linked weights in types `B`, `C` and `D`

Let `G = Spec A` be connected reductive over an algebraically closed field of characteristic `p`, with maximal torus `T = Spec (A ⧸ I)` and a base `b` of its roots.
The types `D_r`, `B_r`, `C_r` are treated together, with a parameter `e = 0, 1, 2`: the last simple root is `e_{r-1} + e_r`, resp. `e_r`, resp. `2 e_r`. Weights
are given by twice their coordinates.

* `SimpleVec`, `IsCoordBCD`: the simple roots in coordinates.
* `IsNaturalBCD`, `IsCoordBCD.exists_isNatural`: the natural module, with weights `± e_j`, and possibly `0`.
* `LinkBCD`, `linkageBCD`: the relation `Linked`, in coordinates and for all Levi subgroups in the chain of the same type, satisfies the axioms `LinkageBCD`.
* `Linked.linkedPair`: so linked weights satisfy the conditions of `ReductiveReps.SmallModules.CountBCD`.
* `exists_hwTwoMul_B`, `exists_hwTwoMul_C`, `exists_hwTwoMul_D`: `HwTwoMul b p` holds for some base `b` if `G` is simply connected of type `B_r`, `C_r` (`r ≥ 3`) or `D_r`
  (`r ≥ 4`) and `p ≠ 2`.
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct ReflectionParabolic

namespace IntVector

/-! ### The simple roots as vectors -/

section SimpleVec

variable {M n : ℕ} {e : ℤ}

/-- Twice the simple roots of type `D_n` (`e = 0`), `B_n` (`e = 1`), `C_n` (`e = 2`), in the coordinates `s 0, …, s (n - 1)`. For `e = 0`, `n = 1` there are none. -/
def SimpleVec (e : ℤ) (s : Fin n → Fin M) (v : Fin M → ℤ) : Prop :=
  (∃ i j : Fin n, j.val = i.val + 1 ∧ v = Pi.single (s i) 2 - Pi.single (s j) 2) ∨
  (e ≠ 0 ∧ ∃ i : Fin n, i.val + 1 = n ∧ v = Pi.single (s i) (2 * e)) ∨
  (e = 0 ∧ ∃ i j : Fin n, i.val + 2 = n ∧ j.val + 1 = n ∧ v = Pi.single (s i) 2 + Pi.single (s j) 2)

/-- Twice `ρ`. -/
def rhoVec (n : ℕ) (e : ℤ) (i : Fin n) : ℤ := 2 * ((n : ℤ) - 1 - (i : ℕ)) + e

theorem rhoVec_nonneg (he : 0 ≤ e) (i : Fin n) : 0 ≤ rhoVec n e i := by have := i.2; simp only [rhoVec]; omega

theorem rhoVec_succ (i : Fin n) : rhoVec (n + 1) e i.succ = rhoVec n e i := by simp only [rhoVec, Fin.val_succ]; push_cast; ring

theorem single_nonneg' (a b : Fin M) {c : ℤ} (hc : 0 ≤ c) : 0 ≤ (Pi.single a c : Fin M → ℤ) b := by rw [Pi.single_apply]; split_ifs <;> simp [hc]

theorem SimpleVec.first_nonneg {s : Fin (n + 1) → Fin M} (hs : Function.Injective s) (he : 0 ≤ e) {v : Fin M → ℤ} (h : SimpleVec e s v) : 0 ≤ v (s 0) := by
  rcases h with ⟨i, j, hij, rfl⟩ | ⟨-, i, -, rfl⟩ | ⟨-, i, j, -, -, rfl⟩
  · have h0 : s 0 ≠ s j := hs.ne fun h => by rw [← h] at hij; simp at hij
    have := single_nonneg' (s i) (s 0) (c := 2) (by norm_num)
    simpa [Pi.single_eq_of_ne h0] using this
  · exact single_nonneg' _ _ (by omega)
  · exact add_nonneg (single_nonneg' _ _ (by norm_num)) (single_nonneg' _ _ (by norm_num))

theorem SimpleVec.apply_eq_zero {s : Fin n → Fin M} {v : Fin M → ℤ} (h : SimpleVec e s v) {l : Fin M} (hl : ∀ i, s i ≠ l) : v l = 0 := by
  rcases h with ⟨i, j, -, rfl⟩ | ⟨-, i, -, rfl⟩ | ⟨-, i, j, -, -, rfl⟩ <;> simp [Pi.single_eq_of_ne (hl _).symm]

theorem SimpleVec.two_dvd {s : Fin n → Fin M} {v : Fin M → ℤ} (h : SimpleVec e s v) (l : Fin M) : 2 ∣ v l := by
  have h1 : ∀ (a : Fin M) (c : ℤ), 2 ∣ c → 2 ∣ (Pi.single a c : Fin M → ℤ) l := fun a c hc => by rw [Pi.single_apply]; split_ifs <;> simp [hc]
  rcases h with ⟨i, j, -, rfl⟩ | ⟨-, i, -, rfl⟩ | ⟨-, i, j, -, -, rfl⟩
  · exact dvd_sub (h1 _ _ dvd_rfl) (h1 _ _ dvd_rfl)
  · exact h1 _ _ (dvd_mul_right _ _)
  · exact dvd_add (h1 _ _ dvd_rfl) (h1 _ _ dvd_rfl)

theorem SimpleVec.four_dvd_sum {s : Fin n → Fin M} {v : Fin M → ℤ} (h : SimpleVec e s v) (he : 2 ∣ e) : 4 ∣ ∑ l, v l := by
  rcases h with ⟨i, j, -, rfl⟩ | ⟨-, i, -, rfl⟩ | ⟨-, i, j, -, -, rfl⟩
  · simp [Finset.sum_sub_distrib]
  · obtain ⟨f, rfl⟩ := he; simp only [Finset.sum_pi_single', Finset.mem_univ, ite_true]; exact ⟨f, by ring⟩
  · simp [Finset.sum_add_distrib]

theorem sum_single_comp {s : Fin n → Fin M} (hs : Function.Injective s) (a : Fin n) (c : ℤ) (f : Fin n → ℤ) :
    ∑ i, (Pi.single (s a) c : Fin M → ℤ) (s i) * f i = c * f a := by
  rw [Finset.sum_eq_single a (fun i _ hi => by rw [Pi.single_eq_of_ne (hs.ne hi), zero_mul]) (by simp), Pi.single_eq_same]

/-- `⟨ρ, α^∨⟩ = 1` for the simple roots. -/
theorem SimpleVec.sum_rho {s : Fin n → Fin M} (hs : Function.Injective s) {v : Fin M → ℤ} (h : SimpleVec e s v) : 2 * ∑ i, v (s i) * rhoVec n e i = v ⬝ᵥ v := by
  rcases h with ⟨i, j, hij, rfl⟩ | ⟨-, i, hi, rfl⟩ | ⟨rfl, i, j, hi, hj, rfl⟩
  · have h0 : s i ≠ s j := hs.ne fun h => by rw [h] at hij; omega
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, sum_single_comp hs]
    simp only [sub_dotProduct, single_dotProduct, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h0.symm, rhoVec, hij]
    push_cast; ring
  · simp only [sum_single_comp hs, single_dotProduct, Pi.single_eq_same, rhoVec]
    have : (n : ℤ) = i.val + 1 := by exact_mod_cast hi.symm
    rw [this]; ring
  · have h0 : s i ≠ s j := hs.ne fun h => by rw [h] at hi; omega
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, sum_single_comp hs]
    simp only [add_dotProduct, single_dotProduct, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h0.symm, rhoVec]
    have h1 : (n : ℤ) = i.val + 2 := by exact_mod_cast hi.symm
    have h2 : (n : ℤ) = j.val + 1 := by exact_mod_cast hj.symm
    linear_combination 8 * h1 + 8 * h2

/-- The simple roots of the Levi subgroup are the simple roots which are orthogonal to the first coordinate vector. -/
theorem simpleVec_succ_iff {s : Fin (n + 1) → Fin M} (hs : Function.Injective s) {v : Fin M → ℤ} :
    SimpleVec e (s ∘ Fin.succ) v ↔ SimpleVec e s v ∧ v (s 0) = 0 := by
  have h0 : ∀ i : Fin n, s 0 ≠ s i.succ := fun i => hs.ne (Fin.succ_ne_zero i).symm
  constructor
  · rintro (⟨i, j, hij, rfl⟩ | ⟨he, i, hi, rfl⟩ | ⟨he, i, j, hi, hj, rfl⟩)
    · exact ⟨Or.inl ⟨i.succ, j.succ, by simp [hij], rfl⟩, by simp [Pi.single_eq_of_ne (h0 _)]⟩
    · exact ⟨Or.inr (Or.inl ⟨he, i.succ, by simp [hi], rfl⟩), by simp [Pi.single_eq_of_ne (h0 _)]⟩
    · exact ⟨Or.inr (Or.inr ⟨he, i.succ, j.succ, by simp; omega, by simp [hj], rfl⟩), by simp [Pi.single_eq_of_ne (h0 _)]⟩
  · rintro ⟨⟨i, j, hij, rfl⟩ | ⟨he, i, hi, rfl⟩ | ⟨he, i, j, hi, hj, rfl⟩, hv⟩
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (show j ≠ 0 by rintro rfl; simp at hij)
      refine Fin.cases (fun hij hv => ?_) (fun i hij hv => ?_) i hij hv
      · simp [Pi.single_eq_of_ne (h0 _)] at hv
      · exact Or.inl ⟨i, j, by simpa using hij, rfl⟩
    · refine Fin.cases (fun hi hv => ?_) (fun i hi hv => ?_) i hi hv
      · simp [he] at hv
      · exact Or.inr (Or.inl ⟨he, i, by simpa using hi, rfl⟩)
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (show j ≠ 0 by rintro rfl; simp at hj; omega)
      refine Fin.cases (fun hi hv => ?_) (fun i hi hv => ?_) i hi hv
      · simp [Pi.single_eq_of_ne (h0 _)] at hv
      · exact Or.inr (Or.inr ⟨he, i, j, by simp at hi; omega, by simpa using hj, rfl⟩)

/-- Dominant vectors. -/
theorem abs_le_of_simple {z : Fin n → ℤ} (h1 : ∀ i j : Fin n, j.val = i.val + 1 → z j ≤ z i) (h2 : e ≠ 0 → ∀ i : Fin n, i.val + 1 = n → 0 ≤ z i)
    (h3 : e = 0 → ∀ i j : Fin n, i.val + 2 = n → j.val + 1 = n → 0 ≤ z i + z j) :
    (∀ i j, i < j → |z j| ≤ z i) ∧ (e ≠ 0 → ∀ i, 0 ≤ z i) := by
  rcases n with _ | N
  · exact ⟨fun i => i.elim0, fun _ i => i.elim0⟩
  have ha : Antitone z := Fin.antitone_iff_succ_le.2 fun i => h1 _ _ (by simp)
  have h4 : e ≠ 0 → ∀ i, 0 ≤ z i := fun he i => (h2 he (Fin.last N) (by simp)).trans (ha (Fin.le_last i))
  refine ⟨fun i j hij => ?_, h4⟩
  by_cases he : e = 0
  · have hij' : i.val < j.val := hij
    have hj := j.2
    have hN : N - 1 < N + 1 := by omega
    have h5 := h3 he ⟨N - 1, hN⟩ (Fin.last N) (by simp; omega) (by simp)
    have h6 : z (Fin.last N) ≤ z ⟨N - 1, hN⟩ := ha (Fin.le_last _)
    have h7 : z ⟨N - 1, hN⟩ ≤ z i := ha (show i.val ≤ N - 1 by omega)
    refine abs_le.2 ⟨?_, ha hij.le⟩
    by_cases h8 : j.val = N
    · rw [show j = Fin.last N from Fin.ext h8]; linarith
    · have : z ⟨N - 1, hN⟩ ≤ z j := ha (show j.val ≤ N - 1 by omega)
      linarith
  · rw [abs_of_nonneg (h4 he j)]; exact ha hij.le

/-- A vector orthogonal to the simple roots is zero. -/
theorem eq_zero_of_simple {N : ℕ} {w : Fin (N + 2) → ℤ} (h1 : ∀ i j : Fin (N + 2), j.val = i.val + 1 → w i = w j)
    (h2 : e ≠ 0 → ∀ i : Fin (N + 2), i.val + 1 = N + 2 → w i = 0) (h3 : e = 0 → ∀ i j : Fin (N + 2), i.val + 2 = N + 2 → j.val + 1 = N + 2 → w i + w j = 0) :
    w = 0 := by
  have h4 := (abs_le_of_simple (e := e) (z := w) (fun i j h => (h1 i j h).ge) (fun he i hi => (h2 he i hi).ge) fun he i j hi hj => (h3 he i j hi hj).ge).1
  have h5 := (abs_le_of_simple (e := e) (z := -w) (fun i j h => by simp [h1 i j h]) (fun he i hi => by simp [h2 he i hi]) fun he i j hi hj => by
    have := h3 he i j hi hj; simp only [Pi.neg_apply]; omega).1
  have h6 : ∀ i j, i < j → w i = 0 ∧ w j = 0 := fun i j hij => by
    have h7 := h4 i j hij
    have h8 := h5 i j hij
    simp only [Pi.neg_apply, abs_neg] at h8
    have h9 := abs_nonneg (w j)
    exact ⟨by omega, abs_eq_zero.1 (by omega)⟩
  funext i
  rcases eq_or_ne i 0 with rfl | hi
  · exact (h6 0 1 (by simp)).1
  · exact (h6 0 i (Fin.pos_iff_ne_zero.2 hi)).2

theorem SimpleVec.first {N : ℕ} {v : Fin (N + 3) → ℤ} (h : SimpleVec e id v) : v 0 = 0 ∨ v 0 = 2 ∧ v ⬝ᵥ v = 8 := by
  rcases h with ⟨i, j, hij, rfl⟩ | ⟨-, i, hi, rfl⟩ | ⟨-, i, j, hi, hj, rfl⟩ <;> simp only [id]
  · have h1 : i ≠ j := fun h => by rw [h] at hij; omega
    have h2 : (0 : Fin (N + 3)) ≠ j := fun h => by rw [← h] at hij; simp at hij
    by_cases h3 : 0 = i
    · subst h3; right; simp [Pi.single_eq_of_ne h2, Pi.single_eq_of_ne h2.symm]
    · left; simp [Pi.single_eq_of_ne h2, Pi.single_eq_of_ne h3]
  · left; exact Pi.single_eq_of_ne (fun h => by rw [← h] at hi; simp at hi) _
  · left
    rw [Pi.add_apply, Pi.single_eq_of_ne (fun h => by rw [← h] at hi; simp at hi), Pi.single_eq_of_ne (fun h => by rw [← h] at hj; simp at hj), add_zero]

theorem SimpleVec.first_two {N : ℕ} {v : Fin (N + 3) → ℤ} (he : 0 ≤ e) (h : SimpleVec e id v) : 0 ≤ v 0 + v 1 := by
  rcases h with ⟨i, j, hij, rfl⟩ | ⟨-, i, hi, rfl⟩ | ⟨-, i, j, hi, hj, rfl⟩ <;> simp only [id, Pi.sub_apply, Pi.add_apply]
  · have h1 := single_nonneg' i 0 (c := 2) (by norm_num)
    have h2 := single_nonneg' i 1 (c := 2) (by norm_num)
    have h3 : (Pi.single j 2 : Fin (N + 3) → ℤ) 0 = 0 := Pi.single_eq_of_ne (fun h => by rw [← h] at hij; simp at hij) _
    by_cases h4 : j = 1
    · subst h4
      obtain rfl : i = 0 := Fin.ext (by have : ((1 : Fin (N + 3)) : ℕ) = 1 := rfl; simp only [Fin.val_zero]; omega)
      rw [Pi.single_eq_same] at h1 ⊢
      rw [Pi.single_eq_same]; omega
    · rw [Pi.single_eq_of_ne (Ne.symm h4)]; omega
  · exact add_nonneg (single_nonneg' _ _ (by omega)) (single_nonneg' _ _ (by omega))
  · have := single_nonneg' i 0 (c := 2) (by norm_num); have := single_nonneg' i 1 (c := 2) (by norm_num)
    have := single_nonneg' j 0 (c := 2) (by norm_num); have := single_nonneg' j 1 (c := 2) (by norm_num)
    omega

theorem dot_refl {v w : Fin M → ℤ} {a : ℤ} (h : (v ⬝ᵥ v) * a = 2 * (v ⬝ᵥ w)) : (w - a • v) ⬝ᵥ (w - a • v) = w ⬝ᵥ w := by
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm w v]
  linear_combination a * h

/-- Even vectors of norm at most `4`. -/
theorem eq_single_of_dot_le {w : Fin M → ℤ} (h2 : ∀ l, 2 ∣ w l) (h4 : w ⬝ᵥ w ≤ 4) : w = 0 ∨ ∃ j, w = Pi.single j 2 ∨ w = -Pi.single j 2 := by
  classical
  by_cases h0 : w = 0
  · exact Or.inl h0
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
  have hj' : w j ≠ 0 := hj
  have h5 : ∀ c : ℤ, 2 ∣ c → c ≠ 0 → 4 ≤ c * c := fun c ⟨d, hd⟩ hc => by
    subst hd
    have h := Int.one_le_abs (show d ≠ 0 by rintro rfl; simp at hc)
    have : 1 ≤ d * d := by rw [← abs_mul_abs_self]; nlinarith
    nlinarith
  have h6 : ∀ l, l ≠ j → w l = 0 := fun l hl => by
    by_contra hl0
    have h7 : w j * w j + w l * w l ≤ w ⬝ᵥ w := by
      rw [dotProduct, ← Finset.sum_pair hl.symm (f := fun i => w i * w i)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => mul_self_nonneg _
    have := h5 _ (h2 j) hj'; have := h5 _ (h2 l) hl0
    omega
  have h7 : w = Pi.single j (w j) := funext fun l => by
    by_cases hl : l = j
    · subst hl; simp
    · rw [h6 l hl, Pi.single_eq_of_ne hl]
  have h8 : w j * w j ≤ 4 := by rw [h7, dotProduct_single, Pi.single_eq_same] at h4; exact h4
  have h9 : w j = 2 ∨ w j = -2 := by
    have : w j ≤ 2 := by nlinarith
    have : -2 ≤ w j := by nlinarith
    have := h2 j; omega
  refine Or.inr ⟨j, h9.imp (fun h => by rw [h7, h]) fun h => by rw [h7, h, Pi.single_neg]⟩

/-- The vectors of `SimpleVec e id`, with the usual numbering. -/
def simpleFn (e : ℤ) (n : ℕ) (j l : Fin n) : ℤ :=
  if j.val + 1 < n then (if l.val = j.val then 2 else if l.val = j.val + 1 then -2 else 0)
  else if e ≠ 0 then (if l.val = j.val then 2 * e else 0) else if l.val = j.val ∨ l.val + 1 = j.val then 2 else 0

theorem simpleFn_of_lt {j j' : Fin n} (h : j'.val = j.val + 1) : simpleFn e n j = Pi.single j 2 - Pi.single j' 2 := funext fun l => by
  have := j'.2
  simp only [simpleFn, Pi.sub_apply, Pi.single_apply, Fin.ext_iff, h]
  split_ifs <;> omega

theorem simpleFn_last (he : e ≠ 0) {j : Fin n} (h : j.val + 1 = n) : simpleFn e n j = Pi.single j (2 * e) := funext fun l => by
  simp only [simpleFn, Pi.single_apply, Fin.ext_iff, h]
  simp [he]

theorem simpleFn_last_D {i j : Fin n} (h : j.val + 1 = n) (hi : i.val + 2 = n) : simpleFn 0 n j = Pi.single i 2 + Pi.single j 2 := funext fun l => by
  simp only [simpleFn, Pi.add_apply, Pi.single_apply, Fin.ext_iff]
  split_ifs <;> omega

theorem simpleFn_D {N : ℕ} (j i i' : Fin (N + 3)) (hi : i'.val = i.val + 1) :
    simpleFn 0 (N + 3) j i - simpleFn 0 (N + 3) j i' = 2 * CartanMatrix.DBourbaki (N + 3) j i := by
  obtain ⟨j, hj⟩ := j; obtain ⟨i, hi1⟩ := i; obtain ⟨i', hi'⟩ := i'
  simp only [simpleFn, CartanMatrix.DBourbaki, Matrix.of_apply, Fin.ext_iff] at hi ⊢
  subst hi
  grind

theorem simpleFn_D_last {N : ℕ} (j i i' : Fin (N + 3)) (hi : i.val + 2 = N + 3) (hi' : i'.val + 1 = N + 3) :
    simpleFn 0 (N + 3) j i + simpleFn 0 (N + 3) j i' = 2 * CartanMatrix.DBourbaki (N + 3) j i' := by
  obtain ⟨j, hj⟩ := j; obtain ⟨i, hi1⟩ := i; obtain ⟨i', hi1'⟩ := i'
  simp only [simpleFn, CartanMatrix.DBourbaki, Matrix.of_apply, Fin.ext_iff] at hi hi' ⊢
  obtain rfl : i = N + 1 := by omega
  obtain rfl : i' = N + 2 := by omega
  grind

theorem simpleVec_iff_exists {N : ℕ} {v : Fin (N + 2) → ℤ} : SimpleVec e id v ↔ ∃ j, v = simpleFn e (N + 2) j := by
  constructor
  · rintro (⟨i, j, hij, rfl⟩ | ⟨he, i, hi, rfl⟩ | ⟨rfl, i, j, hi, hj, rfl⟩)
    · exact ⟨i, (simpleFn_of_lt hij).symm⟩
    · exact ⟨i, (simpleFn_last he hi).symm⟩
    · exact ⟨j, (simpleFn_last_D hj hi).symm⟩
  · rintro ⟨j, rfl⟩
    by_cases hj : j.val + 1 < N + 2
    · exact Or.inl ⟨j, ⟨j.val + 1, hj⟩, rfl, simpleFn_of_lt rfl⟩
    · have hj' : j.val + 1 = N + 2 := by omega
      have h1 : j.val - 1 + 2 = N + 2 := by omega
      by_cases he : e = 0
      · subst he
        exact Or.inr (Or.inr ⟨rfl, ⟨j.val - 1, by omega⟩, j, h1, hj', simpleFn_last_D hj' h1⟩)
      · exact Or.inr (Or.inl ⟨he, j, hj', simpleFn_last he hj'⟩)

end SimpleVec
end IntVector

namespace AlgebraicGeometry
namespace GroupScheme

open IntVector

variable {k : Type u} [Field k] [IsAlgClosed k]

section Natural

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}

/-- Coordinates for a group whose simple roots are those of type `D_n`, `B_n`, `C_n` (`e = 0, 1, 2`): the vector `Y x` consists of twice the coordinates of `x`,
and the simple roots only involve the coordinates `s 0, …, s (n - 1)`. -/
structure IsCoordBCD (b : (reductiveRootDatum I hred hT).Base) (e : ℤ) {n M : ℕ} (s : Fin n → Fin M) (Y : CharLattice k I →+ (Fin M → ℤ)) : Prop where
  nonneg : 0 ≤ e
  inj_s : Function.Injective s
  inj : Function.Injective Y
  parity : ∀ x i j, 2 ∣ Y x i - Y x j
  simple : ∀ i ∈ b.support, SimpleVec e s (Y i.1)
  exists_simple : ∀ v, SimpleVec e s v → ∃ i ∈ b.support, Y i.1 = v
  coroot : ∀ i ∈ b.support, ∀ x, (Y i.1 ⬝ᵥ Y i.1) * (weylRootDatum I hred hT).coroot i.1 x = 2 * (Y i.1 ⬝ᵥ Y x)

variable (I) in
/-- A module with weights `± ε j` of multiplicity one, where `ε j` has `j`-th coordinate `1`, and possibly the weight `0`. -/
structure IsNaturalBCD {M : ℕ} (Y : CharLattice k I →+ (Fin M → ℤ)) {d : ℕ} (σ : Representation k (WithConv (A →ₐ[k] k)) (Fin d → k))
    (ε : Fin M → CharLattice k I) : Prop where
  rank : M = Module.finrank ℤ (CharLattice k I)
  rational : IsRational σ
  coord : ∀ j, Y (ε j) = Pi.single j 2
  finrank_wt : ∀ j, Module.finrank k (wt I σ (ε j)) = 1
  finrank_wt_neg : ∀ j, Module.finrank k (wt I σ (-ε j)) = 1
  exists_eq : ∀ ν, wt I σ ν ≠ ⊥ → ν = 0 ∨ ∃ j, ν = ε j ∨ ν = -ε j

variable {b : (reductiveRootDatum I hred hT).Base} {e : ℤ} {n M d : ℕ} {s : Fin n → Fin M} {Y : CharLattice k I →+ (Fin M → ℤ)}
  {σ : Representation k (WithConv (A →ₐ[k] k)) (Fin d → k)} {ε : Fin M → CharLattice k I}

namespace IsCoordBCD

theorem cone_induction (h : IsCoordBCD b e s Y) {P : (Fin M → ℤ) → Prop} (h0 : P 0) (hadd : ∀ v w, P v → P w → P (v + w)) (h1 : ∀ v, SimpleVec e s v → P v)
    {x : CharLattice k I} (hx : x ∈ posCone b) : P (Y x) := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx => obtain ⟨i, hi, rfl⟩ := hx; exact h1 _ (h.simple i hi)
  | zero => rwa [map_zero]
  | add x y _ _ hx hy => rw [map_add]; exact hadd _ _ hx hy

theorem cone_support (h : IsCoordBCD b e s Y) {x : CharLattice k I} (hx : x ∈ posCone b) {l : Fin M} (hl : ∀ i, s i ≠ l) : Y x l = 0 :=
  h.cone_induction (P := fun v => v l = 0) rfl (fun v w hv hw => by rw [Pi.add_apply, hv, hw, add_zero]) (fun _ hv => hv.apply_eq_zero hl) hx

theorem cone_even (h : IsCoordBCD b e s Y) {x : CharLattice k I} (hx : x ∈ posCone b) (l : Fin M) : 2 ∣ Y x l :=
  h.cone_induction (P := fun v => 2 ∣ v l) (dvd_zero _) (fun _ _ hv hw => dvd_add hv hw) (fun _ hv => hv.two_dvd l) hx

theorem cone_four_dvd (h : IsCoordBCD b e s Y) (he : 2 ∣ e) {x : CharLattice k I} (hx : x ∈ posCone b) : 4 ∣ ∑ l, Y x l :=
  h.cone_induction (P := fun v => 4 ∣ ∑ l, v l) (by simp) (fun _ _ hv hw => by simpa [Finset.sum_add_distrib] using dvd_add hv hw) (fun _ hv => hv.four_dvd_sum he) hx

theorem cone_first {s : Fin (n + 1) → Fin M} (h : IsCoordBCD b e s Y) {x : CharLattice k I} (hx : x ∈ posCone b) : 0 ≤ Y x (s 0) :=
  h.cone_induction (P := fun v => 0 ≤ v (s 0)) le_rfl (fun _ _ hv hw => add_nonneg hv hw) (fun _ hv => hv.first_nonneg h.inj_s h.nonneg) hx

theorem dot_nonneg (h : IsCoordBCD b e s Y) {x : CharLattice k I} (hx : Dominant b x) {v : Fin M → ℤ} (hv : SimpleVec e s v) : 0 ≤ v ⬝ᵥ Y x := by
  obtain ⟨i, hi, rfl⟩ := h.exists_simple v hv
  have h1 := h.coroot i hi x
  have h2 : 0 ≤ Y i.1 ⬝ᵥ Y i.1 := Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have := mul_nonneg h2 (hx i hi)
  omega

theorem dominant (h : IsCoordBCD b e s Y) {x : CharLattice k I} (hx : Dominant b x) :
    (∀ i j, i < j → |Y x (s j)| ≤ Y x (s i)) ∧ (e ≠ 0 → ∀ i, 0 ≤ Y x (s i)) := by
  refine abs_le_of_simple (fun i j hij => ?_) (fun he i hi => ?_) fun he i j hi hj => ?_
  · have := h.dot_nonneg hx (Or.inl ⟨i, j, hij, rfl⟩)
    rw [sub_dotProduct, single_dotProduct, single_dotProduct] at this; omega
  · have := h.dot_nonneg hx (Or.inr (Or.inl ⟨he, i, hi, rfl⟩))
    rw [single_dotProduct] at this
    exact nonneg_of_mul_nonneg_right this (by have := h.nonneg; omega)
  · have := h.dot_nonneg hx (Or.inr (Or.inr ⟨he, i, j, hi, hj, rfl⟩))
    rw [add_dotProduct, single_dotProduct, single_dotProduct] at this; omega

theorem self_ne_zero (h : IsCoordBCD b e s Y) (i : rootSet I hT.isTorus) : Y i.1 ⬝ᵥ Y i.1 ≠ 0 := fun h0 =>
  i.2.1 (h.inj ((dotProduct_self_eq_zero.1 h0).trans (map_zero Y).symm))

end IsCoordBCD

namespace IsNaturalBCD

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] [IsDomain (A ⧸ I)] in
theorem eps_ne (h : IsNaturalBCD I Y σ ε) (i j : Fin M) : ε i ≠ -ε j ∧ ε i ≠ 0 := by
  have h1 := h.coord i
  refine ⟨fun h2 => ?_, fun h2 => ?_⟩
  · rw [h2, map_neg, h.coord] at h1
    have := congrFun h1 i
    simp only [Pi.neg_apply, Pi.single_apply, ite_true] at this
    split_ifs at this; omega
  · rw [h2, map_zero] at h1
    have := congrFun h1 i
    simp at this

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] [IsDomain (A ⧸ I)] in
theorem inj (h : IsNaturalBCD I Y σ ε) : Function.Injective ε := fun i j hij => by
  have h1 := h.coord i
  rw [hij, h.coord] at h1
  by_contra h2
  have := congrFun h1 i
  simp [h2] at this

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] [IsDomain (A ⧸ I)] in
theorem wtGram_eq (h : IsNaturalBCD I Y σ ε) (y z : CocharLattice k I) : wtGram σ I y z = 2 * ∑ l, y (ε l) * z (ε l) := by
  classical
  have h1 : Disjoint (Finset.univ.image ε) (Finset.univ.image fun j => -ε j) := Finset.disjoint_left.2 fun x hx hx' => by
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx hx'
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, hj⟩ := hx'
    exact (h.eps_ne i j).1 hj.symm
  have h2 : (0 : CharLattice k I) ∉ Finset.univ.image ε ∪ Finset.univ.image fun j => -ε j := fun h0 => by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, neg_eq_zero] at h0
    rcases h0 with ⟨i, hi⟩ | ⟨i, hi⟩ <;> exact (h.eps_ne i i).2 hi
  rw [wtGram_eq_sum (insert 0 (Finset.univ.image ε ∪ Finset.univ.image fun j => -ε j)) (fun ν hν => by
    rcases h.exists_eq ν hν with rfl | ⟨j, rfl | rfl⟩ <;> simp), Finset.sum_insert h2, Finset.sum_union h1, Finset.sum_image fun _ _ _ _ h' => h.inj h',
    Finset.sum_image fun _ _ _ _ h' => h.inj (neg_injective h')]
  simp only [h.finrank_wt, h.finrank_wt_neg, map_zero, map_neg]
  push_cast
  rw [mul_zero, zero_add, two_mul]
  congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring

theorem wtGram_coroot (h : IsNaturalBCD I Y σ ε) (hb : IsCoordBCD b e s Y) {i : rootSet I hT.isTorus} (hi : i ∈ b.support) :
    (Y i.1 ⬝ᵥ Y i.1) * wtGram σ I ((weylRootDatum I hred hT).coroot i.1) ((weylRootDatum I hred hT).coroot i.1) = 32 := by
  have h1 : ∀ l, (Y i.1 ⬝ᵥ Y i.1) * (weylRootDatum I hred hT).coroot i.1 (ε l) = 4 * Y i.1 l := fun l => by
    rw [hb.coroot i hi, h.coord, dotProduct_single]; ring
  refine mul_left_cancel₀ (hb.self_ne_zero i) ?_
  rw [h.wtGram_eq]
  calc _ = 2 * ∑ l, ((Y i.1 ⬝ᵥ Y i.1) * (weylRootDatum I hred hT).coroot i.1 (ε l)) * ((Y i.1 ⬝ᵥ Y i.1) * (weylRootDatum I hred hT).coroot i.1 (ε l)) := by
        simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = 32 * (Y i.1 ⬝ᵥ Y i.1) := by
        simp_rw [h1]; simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := mul_comm _ _

theorem nondegenerate (h : IsNaturalBCD I Y σ ε) (hb : IsCoordBCD b e s Y) (h2 : (2 : k) ≠ 0) : h.rational.traceForm.Nondegenerate := by
  classical
  refine nondegenerate_of_gram b h.rational (ι := Fin M) (fun i => (Pi.evalAddMonoidHom (fun _ => ℤ) i).comp Y) (by simpa using h.rank) ?_ fun i hi h0 => ?_
  · have h1 : (Matrix.of fun i j => ((wtGram σ I ((Pi.evalAddMonoidHom (fun _ => ℤ) i).comp Y) ((Pi.evalAddMonoidHom (fun _ => ℤ) j).comp Y) : ℤ) : k)) =
        Matrix.diagonal fun _ : Fin M => (2 : k) ^ 3 := by
      ext i j
      rw [Matrix.of_apply, h.wtGram_eq, Matrix.diagonal_apply]
      simp only [AddMonoidHom.comp_apply, Pi.evalAddMonoidHom_apply, h.coord]
      rw [Finset.sum_eq_single i (fun l _ hl => by rw [Pi.single_eq_of_ne hl.symm, zero_mul]) (by simp), Pi.single_eq_same, Pi.single_apply]
      by_cases hij : i = j
      · subst hij; simp; norm_num
      · simp [hij, Ne.symm hij]
    rw [h1, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ h2
  · have h3 := congrArg (Int.cast : ℤ → k) (h.wtGram_coroot hb hi)
    rw [Int.cast_mul, h0, mul_zero] at h3
    exact pow_ne_zero 5 h2 (by rw [show (2 : k) ^ 5 = ((32 : ℤ) : k) by norm_num]; exact h3.symm)

/-- The vectors of weight `ε (s 0)` are fixed by the positive root subgroups. -/
theorem exists_fixed {s : Fin (n + 1) → Fin M} (h : IsNaturalBCD I Y σ ε) (hb : IsCoordBCD b e s Y) : ∃ x ∈ wt I σ (ε (s 0)), x ≠ 0 ∧
    ∀ i : rootSet I hT.isTorus, b.IsPos i → ∀ c, σ (rootPt I hred hT i.2 c) x = x := by
  have h0 : wt I σ (ε (s 0)) ≠ ⊥ := fun h0 => by have := h.finrank_wt (s 0); rw [h0, finrank_bot] at this; omega
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 h0
  refine ⟨x, hx, hx0, fun i hi c => rootPt_apply_of_wt hred hT h.rational i.2 hx (fun m hm => ?_) c⟩
  by_contra h1
  have h2 := hb.cone_first (mem_posCone_of_isPos hi)
  have h3 : 2 ≤ Y (ε (s 0) + m • i.1) (s 0) := by
    rw [map_add, map_nsmul, h.coord]
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.smul_apply]
    rw [nsmul_eq_mul]
    have := mul_nonneg (Int.natCast_nonneg m) h2
    linarith
  have h4 : ε (s 0) + m • i.1 = ε (s 0) := by
    rcases h.exists_eq _ h1 with h5 | ⟨j, h5 | h5⟩ <;> rw [h5] at h3 ⊢
    · simp at h3
    · rw [h.coord, Pi.single_apply] at h3
      split_ifs at h3 with h6
      · rw [h6]
      · omega
    · rw [map_neg, h.coord, Pi.neg_apply, Pi.single_apply] at h3
      split_ifs at h3 <;> omega
  obtain ⟨y, hy⟩ := exists_posOn b
  have h5 := congrArg y (add_eq_left.1 h4)
  rw [map_zero, map_nsmul, nsmul_eq_mul] at h5
  have : (0 : ℤ) < m * y i.1 := mul_pos (by exact_mod_cast hm) (hy.pos_of_isPos hi)
  omega

/-- **Translation by the natural module.** -/
theorem translate {s : Fin (n + 1) → Fin M} (h : IsNaturalBCD I Y σ ε) (hb : IsCoordBCD b e s Y) {mu lam : CharLattice k I} (hl : Linked b mu lam) :
    Linked b (mu + ε (s 0)) lam ∨ ∃ i, Linked b (mu + ε (s 0)) (lam + ε (s i)) ∨ Linked b (mu + ε (s 0)) (lam - ε (s i)) := by
  obtain ⟨x, hx, hx0, hfix⟩ := h.exists_fixed hb
  obtain ⟨ν, h1, -, h2⟩ := hl.translate_of_fixed h.rational hx hx0 hfix
  have h3 : ∀ l, (∀ i, s i ≠ l) → Y ν l = 0 := fun l hl' => by
    have h4 := hb.cone_support h2.sub_mem hl'
    have h5 := hb.cone_support hl.sub_mem hl'
    simp only [map_sub, map_add, h.coord, Pi.sub_apply, Pi.add_apply, Pi.single_eq_of_ne (hl' 0).symm] at h4 h5
    omega
  rcases h.exists_eq ν h1 with rfl | ⟨j, h4⟩
  · exact Or.inl (by rwa [add_zero] at h2)
  · obtain ⟨i, rfl⟩ : ∃ i, s i = j := by
      by_contra! h5
      have h6 := h3 j h5
      rcases h4 with rfl | rfl <;> simp [h.coord] at h6
    rcases h4 with rfl | rfl
    · exact Or.inr ⟨i, Or.inl h2⟩
    · exact Or.inr ⟨i, Or.inr (by rwa [← sub_eq_add_neg] at h2)⟩

/-- **The Casimir operator in coordinates.** -/
theorem dvd (h : IsNaturalBCD I Y σ ε) (hb : IsCoordBCD b e s Y) (p : ℕ) [Fact p.Prime] [CharP k p] (hp2 : p ≠ 2) {mu lam : CharLattice k I}
    (hl : Linked b mu lam) : (p : ℤ) ∣ ∑ i, (Y lam (s i) + rhoVec n e i) ^ 2 - ∑ i, (Y mu (s i) + rhoVec n e i) ^ 2 := by
  have hp : ¬ p ∣ 2 := fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 hd)
  have h2 : (2 : k) ≠ 0 := fun h0 => hp ((CharP.cast_eq_zero_iff k p 2).1 (by exact_mod_cast h0))
  obtain ⟨c, hc⟩ := exists_sum_of_mem_posCone hl.sub_mem
  have h3 := hl.dvd_sum p hp2 h.rational (h.nondegenerate hb h2) (q := fun i => Y i.1 ⬝ᵥ Y i.1) (N := 32) (fun i hi => h.wtGram_coroot hb hi) (fun h4 => by
    have h5 : p ∣ 2 ^ 5 := by exact_mod_cast h4
    exact hp ((Fact.out : p.Prime).dvd_of_dvd_pow h5)) hc
  have h4 : IsCoprime (p : ℤ) 2 := by exact_mod_cast (Nat.coprime_primes Fact.out Nat.prime_two).2 hp2
  refine h4.dvd_of_dvd_mul_left ?_
  convert h3 using 1
  have h5 : ∀ i ∈ b.support, c i * (Y i.1 ⬝ᵥ Y i.1) * ((weylRootDatum I hred hT).coroot i.1 (lam + mu) + 2) =
      2 * ∑ j, c i * Y i.1 (s j) * (Y (lam + mu) (s j) + 2 * rhoVec n e j) := fun i hi => by
    have h6 := hb.coroot i hi (lam + mu)
    have h7 := (hb.simple i hi).sum_rho hb.inj_s
    have h8 : ∑ j, Y i.1 (s j) * Y (lam + mu) (s j) = Y i.1 ⬝ᵥ Y (lam + mu) :=
      Fintype.sum_of_injective s hb.inj_s _ _ (fun l hl => by rw [(hb.simple i hi).apply_eq_zero fun j hj => hl ⟨j, hj⟩, zero_mul]) fun _ => rfl
    have h9 : ∑ j, c i * Y i.1 (s j) * (Y (lam + mu) (s j) + 2 * rhoVec n e j) =
        c i * (∑ j, Y i.1 (s j) * Y (lam + mu) (s j)) + 2 * c i * ∑ j, Y i.1 (s j) * rhoVec n e j := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h9, h8]
    linear_combination c i * h6 - 2 * c i * h7
  rw [Finset.sum_congr rfl h5, ← Finset.mul_sum, Finset.sum_comm, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul]
  have h6 : ∑ i ∈ b.support, c i * Y i.1 (s j) = Y lam (s j) - Y mu (s j) := by
    rw [← Pi.sub_apply, ← map_sub, hc, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, Pi.smul_apply, smul_eq_mul]
  rw [h6, map_add, Pi.add_apply]; ring

end IsNaturalBCD
end Natural

/-! ### Restriction to a Levi subgroup -/

/-- The relation on integer vectors for `LinkageBCD`: `m = 2 (μ + ρ)` and `l = 2 (lam + ρ)` in coordinates, for linked weights `μ`, `lam` of some connected
reductive group with coordinates as in `IsCoordBCD` and a module as in `IsNaturalBCD`. -/
def LinkBCD (k : Type u) [Field k] [IsAlgClosed k] (e : ℤ) (n : ℕ) (m l : Fin n → ℤ) : Prop :=
  ∃ (A : Type u) (_ : CommRing A) (_ : HopfAlgebra k A) (_ : Algebra.FiniteType k A) (_ : IsDomain A) (I : Ideal A) (_ : I.IsHopfIdeal k) (_ : IsDomain (A ⧸ I))
    (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I) (b : (reductiveRootDatum I hred hT).Base) (M : ℕ) (s : Fin n → Fin M)
    (Y : CharLattice k I →+ (Fin M → ℤ)) (d : ℕ) (σ : Representation k (WithConv (A →ₐ[k] k)) (Fin d → k)) (ε : Fin M → CharLattice k I)
    (mu lam : CharLattice k I), IsCoordBCD b e s Y ∧ IsNaturalBCD I Y σ ε ∧ Linked b mu lam ∧ (∀ i, m i = Y mu (s i) + rhoVec n e i) ∧
      ∀ i, l i = Y lam (s i) + rhoVec n e i

/-- Restriction to the Levi subgroup of the same type which belongs to the last `n` coordinates. -/
theorem LinkBCD.tail {e : ℤ} {n : ℕ} {m l : Fin (n + 1) → ℤ} (h : LinkBCD k e (n + 1) m l) (h0 : m 0 = l 0) : LinkBCD k e n (Fin.tail m) (Fin.tail l) := by
  classical
  obtain ⟨A, _, _, _, _, I, _, _, hred, hT, b, M, s, Y, d, σ, ε, mu, lam, hb, hσ, h, hm, hl⟩ := h
  obtain ⟨c, hc, hcS⟩ := exists_cochar_vanishing_on I hred hT b {j | Y j.1.1 (s 0) = 0}
  have hc0 : ∀ i ∈ b.support, 0 ≤ cocharLatticeOf I c hc i.1 := fun i hi => (hcS ⟨i, hi⟩).1
  have hc1 : ∀ i ∈ b.support, (cocharLatticeOf I c hc i.1 = 0 ↔ Y i.1 (s 0) = 0) := fun i hi => (hcS ⟨i, hi⟩).2
  obtain ⟨hdomC, hredC⟩ := isReductive_dynamicLevi hred c
  have hCI : dynamicLeviIdeal k A c ≤ I := (dynamicLeviIdeal_le_iff_cocharFactorsThrough c hT).2 hc
  have : Algebra.FiniteType k (A ⧸ dynamicLeviIdeal k A c) := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  have hTC : IsMaxTorusIdeal k (A ⧸ dynamicLeviIdeal k A c) (Ideal.map (Ideal.Quotient.mk (dynamicLeviIdeal k A c)) I) := hT.map_mk _ hCI
  have := hTC.isHopfIdeal
  have := hTC.isDomain
  obtain ⟨b', hb'⟩ := exists_leviBase (b := b) hredC hTC hc rfl hCI hc0
  let E := subquotCharEquiv (k := k) (dynamicLeviIdeal k A c) I hCI
  have hroot := mem_rootSet_levi_iff I hT c hc _ rfl hCI hTC.isTorus
  have hEE : ∀ x, subquotCharEquiv (k := k) (dynamicLeviIdeal k A c) I hCI (E.symm x) = x := fun x => E.apply_symm_apply x
  have hwt := wt_comp_subPt (C := dynamicLeviIdeal k A c) hCI σ
  have hbC : IsCoordBCD b' e (s ∘ Fin.succ) (Y.comp E.toAddMonoidHom) :=
    { nonneg := hb.nonneg
      inj_s := hb.inj_s.comp (Fin.succ_injective _)
      inj := hb.inj.comp E.injective
      parity := fun x => hb.parity (E x)
      simple := fun i hi => by
        obtain ⟨j, hj, hj0, hij⟩ := (hb' i).1 hi
        change SimpleVec e _ (Y (E i.1))
        rw [show E i.1 = j.1 from hij]
        exact (simpleVec_succ_iff hb.inj_s).2 ⟨hb.simple j hj, (hc1 j hj).1 hj0⟩
      exists_simple := fun v hv => by
        obtain ⟨h1, h2⟩ := (simpleVec_succ_iff hb.inj_s).1 hv
        obtain ⟨j, hj, rfl⟩ := hb.exists_simple v h1
        have h3 := (hc1 j hj).2 h2
        refine ⟨⟨E.symm j.1, (hroot _).2 (by rw [hEE]; exact ⟨j.2, h3⟩)⟩, (hb' _).2 ⟨j, hj, h3, hEE _⟩, ?_⟩
        exact congrArg Y (hEE _)
      coroot := fun i hi x => by
        obtain ⟨j, hj, -, hij⟩ := (hb' i).1 hi
        rw [coroot_subquot (hred := hred) (hT := hT) hCI i.2 x]
        change (Y (E i.1) ⬝ᵥ Y (E i.1)) * (weylRootDatum I hred hT).coroot (E i.1) (E x) = 2 * (Y (E i.1) ⬝ᵥ Y (E x))
        rw [show E i.1 = j.1 from hij]
        exact hb.coroot j hj (E x) }
  have hσ' : IsNaturalBCD (I.map (Ideal.Quotient.mk (dynamicLeviIdeal k A c))) (Y.comp E.toAddMonoidHom) (σ.comp (subPt (dynamicLeviIdeal k A c))) (E.symm ∘ ε) :=
    { rank := hσ.rank.trans (LinearEquiv.finrank_eq E.symm.toIntLinearEquiv)
      rational := hσ.rational.comp_subPt
      coord := fun j => (congrArg Y (hEE _)).trans (hσ.coord j)
      finrank_wt := fun j => by rw [hwt, show subquotCharEquiv (k := k) (dynamicLeviIdeal k A c) I hCI ((E.symm ∘ ε) j) = ε j from hEE _]; exact hσ.finrank_wt j
      finrank_wt_neg := fun j => by
        rw [hwt, map_neg, show subquotCharEquiv (k := k) (dynamicLeviIdeal k A c) I hCI ((E.symm ∘ ε) j) = ε j from hEE _]; exact hσ.finrank_wt_neg j
      exists_eq := fun ν hν => by
        rw [hwt] at hν
        rcases hσ.exists_eq _ hν with h1 | ⟨j, h1 | h1⟩
        · exact Or.inl (E.injective (h1.trans (map_zero E).symm))
        · exact Or.inr ⟨j, Or.inl (E.injective (h1.trans (hEE _).symm))⟩
        · exact Or.inr ⟨j, Or.inr (E.injective (h1.trans (by rw [map_neg]; exact congrArg _ (hEE _).symm)))⟩ }
  -- the difference of the weights
  have hY : Y mu (s 0) = Y lam (s 0) := by rw [hm, hl] at h0; exact add_right_cancel h0
  have hcm : cocharLatticeOf I c hc mu = cocharLatticeOf I c hc lam := by
    have key : ∀ x ∈ posCone b, 0 ≤ Y x (s 0) ∧ (Y x (s 0) = 0 → cocharLatticeOf I c hc x = 0) := fun x hx => by
      induction hx using AddSubmonoid.closure_induction with
      | mem x hx =>
        obtain ⟨i, hi, rfl⟩ := hx
        exact ⟨(hb.simple i hi).first_nonneg hb.inj_s hb.nonneg, (hc1 i hi).2⟩
      | zero => simp
      | add x y _ _ hx hy =>
        rw [map_add, map_add, Pi.add_apply]
        exact ⟨add_nonneg hx.1 hy.1, fun h1 => by rw [hx.2 (by have := hx.1; have := hy.1; omega), hy.2 (by have := hx.1; have := hy.1; omega), add_zero]⟩
    have h1 := (key _ h.sub_mem).2 (by rw [map_sub, Pi.sub_apply, hY, sub_self])
    rw [map_sub] at h1
    omega
  have hL := h.levi (hredC := hredC) (hTC := hTC) hc rfl hCI hc0 (b' := b') (fun i hi => by
    obtain ⟨j, hj, -, hij⟩ := (hb' i).1 hi
    rw [hij]; exact mem_posCone_of_simple hj) hcm
  refine ⟨_, inferInstance, inferInstance, inferInstance, hdomC, _, inferInstance, inferInstance, hredC, hTC, b', M, s ∘ Fin.succ, _, d, _, _, _, _, hbC, hσ', hL,
    fun i => ?_, fun i => ?_⟩
  · rw [Fin.tail, hm, rhoVec_succ]; exact congrArg (fun x => Y x (s i.succ) + _) (hEE mu).symm
  · rw [Fin.tail, hl, rhoVec_succ]; exact congrArg (fun x => Y x (s i.succ) + _) (hEE lam).symm

/-- The first coordinate dominates the others. -/
theorem IsCoordBCD.abs_lt {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I} {b : (reductiveRootDatum I hred hT).Base} {e : ℤ} {n M : ℕ}
    {s : Fin (n + 1) → Fin M} {Y : CharLattice k I →+ (Fin M → ℤ)} (h : IsCoordBCD b e s Y) {x : CharLattice k I} (hx : Dominant b x) {i : Fin (n + 1)} (hi : i ≠ 0) :
    |Y x (s i) + rhoVec (n + 1) e i| < Y x (s 0) + rhoVec (n + 1) e 0 := by
  have h1 := (h.dominant hx).1 0 i (Fin.pos_iff_ne_zero.2 hi)
  have h2 := rhoVec_nonneg h.nonneg i
  have h3 : rhoVec (n + 1) e i < rhoVec (n + 1) e 0 := by
    have : 0 < i.val := Nat.pos_of_ne_zero fun h => hi (Fin.ext h)
    simp only [rhoVec, Fin.val_zero]; omega
  have h4 := abs_add_le (Y x (s i)) (rhoVec (n + 1) e i)
  rw [abs_of_nonneg h2] at h4
  linarith

/-- **Linked weights in types `B`, `C`, `D` satisfy the axioms of `LinkageBCD`.** -/
theorem linkageBCD (e : ℤ) (p : ℕ) [Fact p.Prime] [CharP k p] (hp2 : p ≠ 2) : IntVector.LinkageBCD p (LinkBCD k e) where
  parity {n m l} h i j := by
    obtain ⟨A, _, _, _, _, I, _, _, hred, hT, b, M, s, Y, d, σ, ε, mu, lam, hb, hσ, h, hm, hl⟩ := h
    have h1 := hb.cone_even h.sub_mem (s j)
    have h2 := hb.parity mu (s i) (s j)
    rw [map_sub, Pi.sub_apply] at h1
    rw [hm, hl]; simp only [rhoVec]; omega
  abs_lt_left h i hi := by
    obtain ⟨A, _, _, _, _, I, _, _, hred, hT, b, M, s, Y, d, σ, ε, mu, lam, hb, hσ, h, hm, hl⟩ := h
    rw [hm, hm]; exact hb.abs_lt h.dominant_left hi
  abs_lt_right h i hi := by
    obtain ⟨A, _, _, _, _, I, _, _, hred, hT, b, M, s, Y, d, σ, ε, mu, lam, hb, hσ, h, hm, hl⟩ := h
    rw [hl, hl]; exact hb.abs_lt h.dominant_right hi
  pos_or_eq {n m l} h := by
    obtain ⟨A, _, _, _, _, I, _, _, hred, hT, b, M, s, Y, d, σ, ε, mu, lam, hb, hσ, h, hm, hl⟩ := h
    by_cases he : e = 0
    · rcases n with _ | n
      · refine Or.inr (funext fun i => ?_)
        have h1 := hb.cone_induction (P := fun v => v = 0) rfl (fun v w hv hw => by rw [hv, hw, add_zero]) (fun v hv => by
          rcases hv with ⟨i, j, hij, -⟩ | ⟨h1, -⟩ | ⟨-, i, j, hi, -⟩ <;> omega) h.sub_mem
        rw [map_sub, sub_eq_zero] at h1
        rw [hm, hl, h1]
      · refine Or.inl ?_
        rw [hm]
        exact (abs_nonneg _).trans_lt (hb.abs_lt h.dominant_left (Fin.succ_ne_zero 0))
    · refine Or.inl ?_
      have h1 := (hb.dominant h.dominant_left).2 he 0
      have h2 := hb.nonneg
      rw [hm]; simp only [rhoVec, Fin.val_zero]; push_cast; omega
  first_le h := by
    obtain ⟨A, _, _, _, _, I, _, _, hred, hT, b, M, s, Y, d, σ, ε, mu, lam, hb, hσ, h, hm, hl⟩ := h
    have h1 := hb.cone_first h.sub_mem
    rw [map_sub, Pi.sub_apply] at h1
    rw [hm, hl]; omega
  casimir h := by
    obtain ⟨A, _, _, _, _, I, _, _, hred, hT, b, M, s, Y, d, σ, ε, mu, lam, hb, hσ, h, hm, hl⟩ := h
    simp only [hm, hl]; exact hσ.dvd hb p hp2 h
  translate {n m l} h := by
    obtain ⟨A, _, _, _, _, I, _, _, hred, hT, b, M, s, Y, d, σ, ε, mu, lam, hb, hσ, h, hm, hl⟩ := h
    have h1 : ∀ i j, (Pi.single (s j) 2 : Fin M → ℤ) (s i) = (Pi.single j 2 : Fin (n + 1) → ℤ) i := fun i j => by simp only [Pi.single_apply, hb.inj_s.eq_iff]
    have hm' : ∀ i, (m + Pi.single 0 2 : Fin (n + 1) → ℤ) i = Y (mu + ε (s 0)) (s i) + rhoVec (n + 1) e i := fun i => by
      rw [map_add, hσ.coord, Pi.add_apply, Pi.add_apply, h1, hm]; ring
    rcases hσ.translate hb h with h2 | ⟨j, h2 | h2⟩
    · exact Or.inl ⟨A, _, _, inferInstance, inferInstance, I, inferInstance, inferInstance, hred, hT, b, M, s, Y, d, σ, ε, _, _, hb, hσ, h2, hm', hl⟩
    · refine Or.inr ⟨j, Or.inl ⟨A, _, _, inferInstance, inferInstance, I, inferInstance, inferInstance, hred, hT, b, M, s, Y, d, σ, ε, _, _, hb, hσ, h2, hm', fun i => ?_⟩⟩
      rw [map_add, hσ.coord, Pi.add_apply, Pi.add_apply, h1, hl]; ring
    · refine Or.inr ⟨j, Or.inr ⟨A, _, _, inferInstance, inferInstance, I, inferInstance, inferInstance, hred, hT, b, M, s, Y, d, σ, ε, _, _, hb, hσ, h2, hm', fun i => ?_⟩⟩
      rw [map_sub, hσ.coord, Pi.add_apply, Pi.sub_apply, h1, hl, Pi.single_neg, Pi.neg_apply]; ring
  tail h h0 := h.tail h0

/-! ### Coordinates and roots -/

section Core

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {b : (reductiveRootDatum I hred hT).Base} {e : ℤ} {N : ℕ}

/-- The coordinates for a base with the Cartan matrix `K` of type `D`, `B` or `C`. The hypotheses `h1`, `h2`, `h3` say that `K` is the Cartan matrix of the
vectors `simpleFn e`. -/
theorem exists_isCoordBCD (he0 : 0 ≤ e) (hss : IsSemisimpleGroup I hred hT) {a : Fin (N + 2) → rootSet I hT.isTorus} (hsupp : ∀ i, i ∈ b.support ↔ ∃ j, a j = i)
    {K : Fin (N + 2) → Fin (N + 2) → ℤ} (hK : ∀ i j, (weylRootDatum I hred hT).coroot (a j).1 (a i).1 = K i j)
    (h1 : ∀ j i i' : Fin (N + 2), i'.val = i.val + 1 → simpleFn e (N + 2) j i - simpleFn e (N + 2) j i' = 2 * K j i)
    (h2 : e ≠ 0 → ∀ j i : Fin (N + 2), i.val + 1 = N + 2 → simpleFn e (N + 2) j i = e * K j i)
    (h3 : e = 0 → ∀ j i i' : Fin (N + 2), i.val + 2 = N + 2 → i'.val + 1 = N + 2 → simpleFn e (N + 2) j i + simpleFn e (N + 2) j i' = 2 * K j i') :
    ∃ Y : CharLattice k I →+ (Fin (N + 2) → ℤ), IsCoordBCD b e id Y := by
  classical
  let c : Fin (N + 2) → CharLattice k I →+ ℤ := fun j => (weylRootDatum I hred hT).coroot (a j).1
  let q : Fin (N + 2) := ⟨N, by omega⟩
  let t : CharLattice k I →+ ℤ := if e = 0 then c (Fin.last _) - c q else e • c (Fin.last _)
  let F : Fin (N + 2) → Finset (Fin (N + 2)) := fun i => Finset.univ.filter fun j => i ≤ j ∧ j.val + 1 < N + 2
  let Y : CharLattice k I →+ (Fin (N + 2) → ℤ) := AddMonoidHom.mk' (fun x i => 2 * ∑ j ∈ F i, c j x + t x) fun x y => funext fun i => by
    simp only [map_add, Finset.sum_add_distrib, Pi.add_apply]; ring
  have hY : ∀ x i, Y x i = 2 * ∑ j ∈ F i, c j x + t x := fun _ _ => rfl
  have r1 : ∀ x (i i' : Fin (N + 2)), i'.val = i.val + 1 → Y x i - Y x i' = 2 * c i x := fun x i i' hi => by
    have h4 : F i = insert i (F i') := by
      ext j
      have := i'.2
      simp only [F, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.ext_iff]; omega
    have h5 : i ∉ F i' := by simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
    rw [hY, hY, h4, Finset.sum_insert h5]; ring
  have r0 : ∀ x (i : Fin (N + 2)), i.val + 1 = N + 2 → Y x i = t x := fun x i hi => by
    have h4 : F i = ∅ := by
      ext j
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Finset.notMem_empty, iff_false]; omega
    rw [hY, h4]; simp
  have r2 : e ≠ 0 → ∀ x (i : Fin (N + 2)), i.val + 1 = N + 2 → Y x i = e * c i x := fun he x i hi => by
    rw [r0 x i hi, show i = Fin.last _ from Fin.ext (by simp; omega)]; simp [t, he]
  have r3 : e = 0 → ∀ x (i i' : Fin (N + 2)), i.val + 2 = N + 2 → i'.val + 1 = N + 2 → Y x i + Y x i' = 2 * c i' x := fun he x i i' hi hi' => by
    have h4 := r1 x i i' (by omega)
    have h5 := r0 x i' hi'
    have h6 : t x = c i' x - c i x := by
      rw [show i' = Fin.last _ from Fin.ext (by simp; omega), show i = q from Fin.ext (by simp only [q]; omega)]; simp [t, he]
    omega
  have hroot : ∀ j, Y (a j).1 = simpleFn e (N + 2) j := fun j => sub_eq_zero.1 (eq_zero_of_simple (e := e) (fun i i' hi => by
      have h4 := r1 (a j).1 i i' hi; have h5 := h1 j i i' hi
      rw [show c i (a j).1 = K j i from hK j i] at h4
      simp only [Pi.sub_apply]; omega) (fun he i hi => by
      have h4 := r2 he (a j).1 i hi; have h5 := h2 he j i hi
      rw [show c i (a j).1 = K j i from hK j i] at h4
      simp only [Pi.sub_apply]; omega) fun he i i' hi hi' => by
      have h4 := r3 he (a j).1 i i' hi hi'; have h5 := h3 he j i i' hi hi'
      rw [show c i' (a j).1 = K j i' from hK j i'] at h4
      simp only [Pi.sub_apply]; omega)
  refine ⟨Y, he0, Function.injective_id, (injective_iff_map_eq_zero _).2 fun x hx => ?_, fun x i j => ?_, fun i hi => ?_, fun v hv => ?_, fun i hi x => ?_⟩
  · refine eq_zero_of_labels_of_isSemisimple (b := b) hss fun i hi => ?_
    obtain ⟨j, rfl⟩ := (hsupp i).1 hi
    change c j x = 0
    by_cases hj : j.val + 1 < N + 2
    · have := r1 x j ⟨j.val + 1, hj⟩ rfl
      rw [hx] at this; simpa using this
    · have hj' : j.val + 1 = N + 2 := by omega
      by_cases he : e = 0
      · have := r3 he x q j rfl hj'
        rw [hx] at this; simpa using this
      · have := r2 he x j hj'
        rw [hx] at this; simpa [he] using this
  · rw [hY, hY]; exact ⟨∑ l ∈ F i, c l x - ∑ l ∈ F j, c l x, by ring⟩
  · obtain ⟨j, rfl⟩ := (hsupp i).1 hi
    exact simpleVec_iff_exists.2 ⟨j, hroot j⟩
  · obtain ⟨j, rfl⟩ := simpleVec_iff_exists.1 hv
    exact ⟨a j, (hsupp _).2 ⟨j, rfl⟩, hroot j⟩
  · obtain ⟨j, rfl⟩ := (hsupp i).1 hi
    rw [hroot]
    change _ * c j x = _
    by_cases hj : j.val + 1 < N + 2
    · have h4 := r1 x j ⟨j.val + 1, hj⟩ rfl
      have h5 : j ≠ ⟨j.val + 1, hj⟩ := fun h => by have := congrArg Fin.val h; simp at this
      rw [simpleFn_of_lt (j' := ⟨j.val + 1, hj⟩) rfl]
      simp only [sub_dotProduct, single_dotProduct, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne h5, Pi.single_eq_of_ne h5.symm]
      linear_combination -4 * h4
    · have hj' : j.val + 1 = N + 2 := by omega
      by_cases he : e = 0
      · subst he
        have h4 := r3 rfl x q j rfl hj'
        have h5 : j ≠ q := fun h => by have := congrArg Fin.val h; simp only [q] at this; omega
        rw [simpleFn_last_D (i := q) hj' rfl]
        simp only [add_dotProduct, single_dotProduct, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h5, Pi.single_eq_of_ne h5.symm]
        linear_combination -4 * h4
      · have h4 := r2 he x j hj'
        rw [simpleFn_last he hj']
        simp only [single_dotProduct, Pi.single_eq_same]
        linear_combination -4 * e * h4

/-- The types `D_r`, `B_r` and `C_r`, for `e = 0, 1, 2`. -/
def typeBCD (e : ℤ) (r : ℕ) : SimpleDynkinType := if e = 0 then .D r else if e = 1 then .B r else .C r

theorem exists_isCoordBCD_of_type (he : e = 0 ∨ e = 1 ∨ e = 2) (hss : IsSemisimpleGroup I hred hT) (ht : IsOfDynkinType I hred hT (typeBCD e (N + 3))) :
    ∃ (b : (reductiveRootDatum I hred hT).Base) (Y : CharLattice k I →+ (Fin (N + 3) → ℤ)), b.support.card = N + 3 ∧ IsCoordBCD b e id Y := by
  classical
  have := finite_rootSet_subtype I hT
  have key : ∀ (K : Matrix (Fin (N + 3)) (Fin (N + 3)) ℤ) (b : (reductiveRootDatum I hred hT).Base) (f : Fin (N + 3) ≃ b.support),
      b.cartanMatrix.submatrix f f = K → (∀ i, i ∈ b.support ↔ ∃ j, (f j).1 = i) ∧ ∀ i j, (weylRootDatum I hred hT).coroot (f j).1.1 (f i).1.1 = K i j := fun K b f hf => by
    refine ⟨fun i => ⟨fun hi => ⟨f.symm ⟨i, hi⟩, by simp⟩, ?_⟩, fun i j => ?_⟩
    · rintro ⟨t, rfl⟩; exact (f t).2
    · have h1 : b.cartanMatrix (f i) (f j) = K i j := congrFun (congrFun hf i) j
      rw [RootPairing.Base.cartanMatrix_eq_pairing] at h1
      exact h1
  have hcard : ∀ (b : (reductiveRootDatum I hred hT).Base) (_ : Fin (N + 3) ≃ b.support), b.support.card = N + 3 := fun b f => by
    simpa using (Fintype.card_congr f).symm
  rcases he with rfl | rfl | rfl
  · obtain ⟨b, f, hf⟩ : ∃ (b : (reductiveRootDatum I hred hT).Base) (f : Fin (N + 3) ≃ b.support), b.cartanMatrix.submatrix f f = CartanMatrix.DBourbaki (N + 3) := ht
    obtain ⟨h1, h2⟩ := key _ b f hf
    obtain ⟨Y, hY⟩ := exists_isCoordBCD (e := 0) le_rfl hss (a := fun j => (f j).1) h1 h2 simpleFn_D (fun h => absurd rfl h) fun _ => simpleFn_D_last
    exact ⟨b, Y, hcard b f, hY⟩
  · obtain ⟨b, f, hf⟩ : ∃ (b : (reductiveRootDatum I hred hT).Base) (f : Fin (N + 3) ≃ b.support), b.cartanMatrix.submatrix f f = CartanMatrix.B (N + 3) := ht
    obtain ⟨h1, h2⟩ := key _ b f hf
    obtain ⟨Y, hY⟩ := exists_isCoordBCD (e := 1) zero_le_one hss (a := fun j => (f j).1) h1 h2 (fun j i i' hi => by
      have := j.2; have := i'.2
      simp only [simpleFn, CartanMatrix.B, Matrix.of_apply, Fin.ext_iff, hi]
      split_ifs <;> omega) (fun _ j i hi => by
      have := j.2
      simp only [simpleFn, CartanMatrix.B, Matrix.of_apply, Fin.ext_iff]
      split_ifs <;> omega) fun h => absurd h one_ne_zero
    exact ⟨b, Y, hcard b f, hY⟩
  · obtain ⟨b, f, hf⟩ : ∃ (b : (reductiveRootDatum I hred hT).Base) (f : Fin (N + 3) ≃ b.support), b.cartanMatrix.submatrix f f = CartanMatrix.C (N + 3) := ht
    obtain ⟨h1, h2⟩ := key _ b f hf
    obtain ⟨Y, hY⟩ := exists_isCoordBCD (e := 2) zero_le_two hss (a := fun j => (f j).1) h1 h2 (fun j i i' hi => by
      have := j.2; have := i'.2
      simp only [simpleFn, CartanMatrix.C, Matrix.of_apply, Fin.ext_iff, hi]
      split_ifs <;> omega) (fun _ j i hi => by
      have := j.2
      simp only [simpleFn, CartanMatrix.C, Matrix.of_apply, Fin.ext_iff]
      split_ifs <;> omega) fun h => absurd h two_ne_zero
    exact ⟨b, Y, hcard b f, hY⟩

variable (hred hT) in
/-- `v` is twice the coordinate vector of a root, and the coroot is given by the scalar product. -/
def GoodRoot {M : ℕ} (Y : CharLattice k I →+ (Fin M → ℤ)) (v : Fin M → ℤ) : Prop :=
  ∃ g ∈ rootSet I hT.isTorus, Y g = v ∧ ∀ x, (v ⬝ᵥ v) * cor hred hT g x = 2 * (v ⬝ᵥ Y x)

namespace GoodRoot

variable {M : ℕ} {Y : CharLattice k I →+ (Fin M → ℤ)} {v w : Fin M → ℤ}

theorem neg (h : GoodRoot hred hT Y v) : GoodRoot hred hT Y (-v) := by
  obtain ⟨g, hg, rfl, hc⟩ := h
  exact ⟨-g, neg_mem_rootSet I hred hT hg, map_neg _ _, fun x => by rw [IsShortFamily.cor_neg hg]; simp only [neg_dotProduct, dotProduct_neg]; linear_combination -hc x⟩

theorem refl (hv : GoodRoot hred hT Y v) (hw : GoodRoot hred hT Y w) (h0 : v ⬝ᵥ v ≠ 0) {a : ℤ} (ha : (v ⬝ᵥ v) * a = 2 * (v ⬝ᵥ w)) :
    GoodRoot hred hT Y (w - a • v) := by
  obtain ⟨g, hg, rfl, hgc⟩ := hv
  obtain ⟨h, hh, rfl, hhc⟩ := hw
  have h1 : cor hred hT g h = a := mul_left_cancel₀ h0 (by rw [hgc, ha])
  refine ⟨h - cor hred hT g h • g, SmallModule.refl_mem hh hg, by rw [map_sub, map_zsmul, h1], fun x => ?_⟩
  rw [dot_refl ha, SmallModule.cor_refl hh hg]
  refine mul_left_cancel₀ h0 ?_
  have h2 := hhc x
  have h3 := hgc x
  have h4 := hhc g
  rw [dotProduct_comm (Y h) (Y g)] at h4
  simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]
  linear_combination (Y g ⬝ᵥ Y g) * h2 - (Y h ⬝ᵥ Y h) * cor hred hT h g * h3 - 2 * (Y g ⬝ᵥ Y x) * h4 + 2 * (Y g ⬝ᵥ Y x) * ha

theorem exists_smul (hv : GoodRoot hred hT Y v) (h0 : v ⬝ᵥ v ≠ 0) :
    ∃ w : WeylGroup k I, ∀ x a, (v ⬝ᵥ v) * a = 2 * (v ⬝ᵥ Y x) → Y (w • x) = Y x - a • v := by
  obtain ⟨g, hg, rfl, hgc⟩ := hv
  refine ⟨(weylRootDatum I hred hT).s g, fun x a ha => ?_⟩
  have h1 : cor hred hT g x = a := mul_left_cancel₀ h0 (by rw [hgc, ha])
  rw [SmallModule.s_smul_eq hg, h1, map_sub, map_zsmul]

/-- A saturated set of weights in coordinates. -/
theorem sub_mem {S : Set (CharLattice k I)} (hS : (reductiveRootDatum I hred hT).IsSaturatedSet S) (hv : GoodRoot hred hT Y v) (h0 : 0 < v ⬝ᵥ v)
    {z : Fin M → ℤ} (hz : z ∈ Y '' S) {m : ℤ} (hm : 0 ≤ m) (hm' : (v ⬝ᵥ v) * m ≤ 2 * (v ⬝ᵥ z)) : z - m • v ∈ Y '' S := by
  obtain ⟨g, hg, rfl, hgc⟩ := hv
  obtain ⟨x, hx, rfl⟩ := hz
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
  refine ⟨x - n • g, hS x hx ⟨g, hg⟩ n ?_, by rw [map_sub, map_nsmul, natCast_zsmul]⟩
  change (n : ℤ) ≤ cor hred hT g x
  rw [← hgc] at hm'
  exact le_of_mul_le_mul_left hm' h0

end GoodRoot

namespace IsCoordBCD

variable {Y : CharLattice k I →+ (Fin (N + 3) → ℤ)} (hb : IsCoordBCD b e id Y)

include hb

theorem good_simple {v : Fin (N + 3) → ℤ} (hv : SimpleVec e id v) : GoodRoot hred hT Y v := by
  obtain ⟨i, hi, rfl⟩ := hb.exists_simple v hv
  exact ⟨i.1, i.2, rfl, hb.coroot i hi⟩

omit hb in
theorem dot_pair {i j : Fin (N + 3)} (hij : i ≠ j) (c : ℤ) (z : Fin (N + 3) → ℤ) :
    (Pi.single i 2 + Pi.single j (2 * c)) ⬝ᵥ z = 2 * z i + 2 * c * z j ∧
      (Pi.single i 2 + Pi.single j (2 * c)) ⬝ᵥ (Pi.single i 2 + Pi.single j (2 * c) : Fin (N + 3) → ℤ) = 4 + 4 * c * c := by
  simp only [add_dotProduct, single_dotProduct, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm]
  exact ⟨trivial, by ring⟩

omit hb in
theorem sub_eq {i j : Fin (N + 3)} : (Pi.single i 2 - Pi.single j 2 : Fin (N + 3) → ℤ) = Pi.single i 2 + Pi.single j (2 * (-1)) := by
  rw [show (2 : ℤ) * (-1) = -2 by norm_num, Pi.single_neg, sub_eq_add_neg]

theorem good_sub {i j : Fin (N + 3)} (hij : i ≠ j) : GoodRoot hred hT Y (Pi.single i 2 - Pi.single j 2) := by
  have key : ∀ (m : ℕ) (i j : Fin (N + 3)), j.val = i.val + m + 1 → GoodRoot hred hT Y (Pi.single i 2 - Pi.single j 2) := fun m => by
    induction m with
    | zero => exact fun i j h => hb.good_simple (Or.inl ⟨i, j, h, rfl⟩)
    | succ m ih =>
      intro i j h
      let l : Fin (N + 3) := ⟨i.val + m + 1, by omega⟩
      have h1 : l ≠ j := fun h' => by have := congrArg Fin.val h'; simp only [l] at this; omega
      have h2 : i ≠ l := fun h' => by have := congrArg Fin.val h'; simp only [l] at this; omega
      have h3 : i ≠ j := fun h' => by have := congrArg Fin.val h'; omega
      have h4 := (hb.good_simple (Or.inl ⟨l, j, by simp only [l]; omega, rfl⟩)).refl (ih i l rfl) (a := -1) (by
        simp only [id]; rw [sub_eq, (dot_pair h1 _ 0).2]; norm_num) (by
        simp only [id]; rw [sub_eq (i := l), (dot_pair h1 _ 0).2, (dot_pair h1 _ _).1]
        simp [Pi.single_eq_of_ne h2.symm, Pi.single_eq_of_ne h3.symm, Pi.single_eq_of_ne h1.symm])
      convert h4 using 1
      simp only [id]; module
  rcases lt_or_gt_of_ne hij with h | h
  · exact key (j.val - i.val - 1) i j (by have : i.val < j.val := h; omega)
  · have := (key (i.val - j.val - 1) j i (by have : j.val < i.val := h; omega)).neg
    rwa [neg_sub] at this

theorem good_single (he : e ≠ 0) (i : Fin (N + 3)) : GoodRoot hred hT Y (Pi.single i (2 * e)) := by
  have h0 := hb.good_simple (Or.inr (Or.inl ⟨he, Fin.last _, by simp, rfl⟩))
  simp only [id] at h0
  by_cases hi : i = Fin.last _
  · rwa [hi]
  have h1 := (hb.good_sub hi).refl h0 (a := -e) (by rw [sub_eq, (dot_pair hi _ 0).2]; norm_num) (by
    rw [sub_eq, (dot_pair hi _ 0).2, (dot_pair hi _ _).1, Pi.single_eq_same, Pi.single_eq_of_ne hi]; ring)
  convert h1 using 1
  funext l
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  split_ifs <;> ring

theorem good_add (he : e = 0 ∨ e = 1 ∨ e = 2) {i j : Fin (N + 3)} (hij : i ≠ j) : GoodRoot hred hT Y (Pi.single i 2 + Pi.single j 2) := by
  by_cases h0 : e = 0
  · let p : Fin (N + 3) := ⟨N + 1, by omega⟩
    let q : Fin (N + 3) := Fin.last _
    have hpq : p ≠ q := fun h => by have := congrArg Fin.val h; simp [p, q] at this
    have h1 : GoodRoot hred hT Y (Pi.single p 2 + Pi.single q 2) := hb.good_simple (Or.inr (Or.inr ⟨h0, p, q, rfl, by simp [q], rfl⟩))
    have h2 : ∀ i, i ≠ q → GoodRoot hred hT Y (Pi.single i 2 + Pi.single q 2) := fun i hi => by
      by_cases hip : i = p
      · rwa [hip]
      have h3 := (hb.good_sub hip).refl h1 (a := -1) (by rw [sub_eq, (dot_pair hip _ 0).2]; norm_num) (by
        rw [sub_eq, (dot_pair hip _ 0).2, (dot_pair hip _ _).1]
        simp [Pi.single_eq_of_ne hip, Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hpq])
      convert h3 using 1
      module
    by_cases hj : j = q
    · subst hj; exact h2 i hij
    by_cases hi : i = q
    · subst hi; exact add_comm (Pi.single j 2 : Fin (N + 3) → ℤ) (Pi.single q 2) ▸ h2 j hij.symm
    have h3 := (hb.good_sub hj).refl (h2 i hi) (a := -1) (by rw [sub_eq, (dot_pair hj _ 0).2]; norm_num) (by
      rw [sub_eq, (dot_pair hj _ 0).2, (dot_pair hj _ _).1]
      simp [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hij.symm, Pi.single_eq_of_ne (Ne.symm hi)])
    convert h3 using 1
    module
  · obtain ⟨a, ha⟩ : ∃ a : ℤ, e * a = -2 := by
      rcases he with rfl | rfl | rfl
      · exact absurd rfl h0
      · exact ⟨-2, rfl⟩
      · exact ⟨-1, rfl⟩
    have h1 := (hb.good_single h0 j).refl (hb.good_sub hij) (a := a) (by rw [single_dotProduct, Pi.single_eq_same]; positivity) (by
      rw [single_dotProduct, single_dotProduct, Pi.single_eq_same, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm]
      linear_combination 4 * e * ha)
    convert h1 using 1
    funext l
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> first | ring1 | linear_combination 2 * ha

/-- The weights of the natural module. -/
theorem isNatural (he : e = 0 ∨ e = 1 ∨ e = 2) (hrk : N + 3 = Module.finrank ℤ (CharLattice k I)) {d : ℕ}
    {σ : Representation k (WithConv (A →ₐ[k] k)) (Fin d → k)} (hσ : IsRational σ) (hs : NoSub σ) {ω : CharLattice k I} (hh : IsHighest b σ ω)
    (hω : Y ω = Pi.single 0 2) : ∃ ε, IsNaturalBCD I Y σ ε := by
  have h01 : (0 : Fin (N + 3)) ≠ 1 := by simp
  have hpos : ∀ j : Fin (N + 3), ∃ w : WeylGroup k I, Y (w • ω) = Pi.single j 2 := fun j => by
    by_cases hj : 0 = j
    · subst hj; exact ⟨1, by rw [one_smul, hω]⟩
    obtain ⟨w, hw⟩ := (hb.good_sub hj).exists_smul (by rw [sub_eq, (dot_pair hj _ 0).2]; norm_num)
    refine ⟨w, (hw ω 1 (by rw [sub_eq, (dot_pair hj _ 0).2, (dot_pair hj _ _).1, hω, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hj)]; norm_num)).trans ?_⟩
    rw [hω]; module
  have hneg : ∀ j : Fin (N + 3), ∃ w : WeylGroup k I, Y (w • ω) = -Pi.single j 2 := fun j => by
    have h1 : ∀ j : Fin (N + 3), 0 ≠ j → ∃ w : WeylGroup k I, Y (w • ω) = -Pi.single j 2 := fun j hj => by
      have h5 := fun z => dot_pair hj 1 z
      simp only [mul_one] at h5
      obtain ⟨w, hw⟩ := (hb.good_add he hj).exists_smul (by rw [(h5 0).2]; norm_num)
      refine ⟨w, (hw ω 1 (by rw [(h5 0).2, (h5 _).1, hω, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hj)]; norm_num)).trans ?_⟩
      rw [hω]; module
    by_cases hj : 0 = j
    · subst hj
      obtain ⟨w1, hw1⟩ := h1 1 h01
      obtain ⟨w, hw⟩ := (hb.good_sub h01).exists_smul (by rw [sub_eq, (dot_pair h01 _ 0).2]; norm_num)
      refine ⟨w * w1, ?_⟩
      rw [mul_smul, hw (w1 • ω) 1 (by
        rw [sub_eq, (dot_pair h01 _ 0).2, (dot_pair h01 _ _).1, hw1, Pi.neg_apply, Pi.neg_apply, Pi.single_eq_same, Pi.single_eq_of_ne h01]; norm_num), hw1]
      module
    · exact h1 j hj
  have hone : Module.finrank k (wt I σ ω) = 1 := finrank_wt_eq_one hσ hs hh 1 (one_smul _ _)
  choose w hw using hpos
  have hcoord : ∀ ν, wt I σ ν ≠ ⊥ → ∀ l, 2 ∣ Y ν l := fun ν hν l => by
    have h1 := hb.cone_even (hh.sub_mem ν hν) l
    rw [map_sub, hω, Pi.sub_apply, Pi.single_apply] at h1
    split_ifs at h1 <;> omega
  -- a dominant weight has norm at most `4`
  have hdom : ∀ ν, wt I σ ν ≠ ⊥ → Dominant b ν → Y ν ⬝ᵥ Y ν ≤ 4 := fun ν hν hd => by
    have h1 := hh.sub_mem ν hν
    have h2 := hb.cone_first h1
    have h3 := hb.cone_induction (P := fun v => 0 ≤ v 0 + v 1) (by simp) (fun v w hv hw => by simp only [Pi.add_apply]; omega)
      (fun v hv => hv.first_two hb.nonneg) h1
    have h4 := (hb.dominant hd).1
    simp only [map_sub, hω, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne h01.symm, id] at h2 h3 h4
    have h5 : ∀ j : Fin (N + 3), j ≠ 0 → |Y ν j| ≤ Y ν 0 := fun j hj => h4 0 j (Fin.pos_iff_ne_zero.2 hj)
    have h6 := hcoord ν hν 0
    have h7 := abs_nonneg (Y ν 1)
    have h8 := h5 1 h01.symm
    have h9 : ∀ j : Fin (N + 3), j ≠ 0 → Y ν j = 0 := fun j hj => by
      have h10 := h5 j hj
      rcases (show Y ν 0 = 0 ∨ Y ν 0 = 2 by omega) with h11 | h11
      · exact abs_eq_zero.1 (le_antisymm (by omega) (abs_nonneg _))
      · have h12 : |Y ν ⟨2, by omega⟩| ≤ Y ν 1 := h4 1 ⟨2, by omega⟩ (Fin.lt_def.2 (show 1 < 2 by norm_num))
        have h13 : Y ν 1 = 0 := by have := abs_nonneg (Y ν ⟨2, by omega⟩); omega
        by_cases hj1 : j = 1
        · rw [hj1, h13]
        · have h14 := h4 1 j (Fin.lt_def.2 (by
            have h15 : j.val ≠ 0 := fun h => hj (Fin.ext h)
            have h16 : j.val ≠ 1 := fun h => hj1 (Fin.ext h)
            have : ((1 : Fin (N + 3)) : ℕ) = 1 := rfl
            omega))
          exact abs_eq_zero.1 (le_antisymm (by omega) (abs_nonneg _))
    rw [dotProduct, Finset.sum_eq_single 0 (fun j _ hj => by rw [h9 j hj, zero_mul]) (by simp)]
    have : 0 ≤ Y ν 0 := h7.trans h8
    nlinarith
  have hnorm : ∀ ν, wt I σ ν ≠ ⊥ → Y ν ⬝ᵥ Y ν ≤ 4 := by
    by_contra! h
    obtain ⟨ν₀, h1, h2⟩ := h
    obtain ⟨y, hy⟩ := exists_posOn b
    have hfin : {μ | wt I σ μ ≠ ⊥ ∧ 4 < Y μ ⬝ᵥ Y μ}.Finite := (finite_weights hT σ).subset fun μ h => h.1
    obtain ⟨ν, ⟨h3, h4⟩, h5⟩ := hfin.exists_maximalFor y _ ⟨ν₀, h1, h2⟩
    have h6 : ¬ Dominant b ν := fun hd => absurd (hdom ν h3 hd) (not_le.2 h4)
    simp only [Dominant, not_forall, not_le] at h6
    obtain ⟨i, hi, hlt⟩ := h6
    have h7 : y ν < y ((weylRootDatum I hred hT).s i.1 • ν) := by
      rw [(weylRootDatum I hred hT).s_smul i.2, map_sub, map_zsmul, smul_eq_mul]
      nlinarith [hy _ hi]
    refine absurd (h5 ⟨wt_smul_ne_bot _ h3, ?_⟩ h7.le) (not_le.2 h7)
    rw [(weylRootDatum I hred hT).s_smul i.2, map_sub, map_zsmul, dot_refl (hb.coroot i hi ν)]
    exact h4
  refine ⟨fun j => w j • ω, hrk, hσ, hw, fun j => by rw [finrank_wt_smul, hone], fun j => ?_, fun ν hν => ?_⟩
  · obtain ⟨w', hw'⟩ := hneg j
    rw [show -(w j • ω) = w' • ω from hb.inj (by rw [map_neg, hw, hw']), finrank_wt_smul, hone]
  · rcases eq_single_of_dot_le (hcoord ν hν) (hnorm ν hν) with h | ⟨j, h | h⟩
    · exact Or.inl (hb.inj (h.trans (map_zero Y).symm))
    · exact Or.inr ⟨j, Or.inl (hb.inj (h.trans (hw j).symm))⟩
    · exact Or.inr ⟨j, Or.inr (hb.inj (h.trans (by rw [map_neg, hw])))⟩

/-- **The natural module** exists if the fundamental weights exist in `X(T)`. -/
theorem exists_isNatural (he : e = 0 ∨ e = 1 ∨ e = 2) (hf : HasFundamental b) (hrk : N + 3 = Module.finrank ℤ (CharLattice k I)) :
    ∃ (d : ℕ) (σ : Representation k (WithConv (A →ₐ[k] k)) (Fin d → k)) (ε : Fin (N + 3) → CharLattice k I), IsNaturalBCD I Y σ ε := by
  obtain ⟨ω, hω⟩ := hf fun i => if Y i.1.1 0 = 0 then 0 else 1
  have h1 : ∀ v, SimpleVec e id v → v ⬝ᵥ (Y ω - Pi.single 0 2) = 0 := fun v hv => by
    obtain ⟨i, hi, rfl⟩ := hb.exists_simple v hv
    have h2 := hb.coroot i hi ω
    rw [hω ⟨i, hi⟩] at h2
    rw [dotProduct_sub, dotProduct_single]
    simp only at h2
    rcases hv.first with h3 | ⟨h3, h4⟩
    · rw [ite_eq_left h3] at h2; rw [h3]; omega
    · rw [ite_eq_right (by rw [h3]; norm_num), h4] at h2; rw [h3]; omega
  have h2 : Y ω - Pi.single 0 2 = 0 := eq_zero_of_simple (e := e) (fun i j hij => by
      have := h1 _ (Or.inl ⟨i, j, hij, rfl⟩)
      rw [sub_dotProduct, single_dotProduct, single_dotProduct] at this; simp only [id] at this; omega) (fun he' i hi => by
      have := h1 _ (Or.inr (Or.inl ⟨he', i, hi, rfl⟩))
      rw [single_dotProduct] at this
      exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero two_ne_zero he')) fun he' i j hi hj => by
      have := h1 _ (Or.inr (Or.inr ⟨he', i, j, hi, hj, rfl⟩))
      rw [add_dotProduct, single_dotProduct, single_dotProduct] at this; simp only [id] at this; omega
  obtain ⟨d, σ, hσ, hs, hh⟩ := hasSimple_iff_dominant.2 (show Dominant b ω from fun i hi => by rw [hω ⟨i, hi⟩]; dsimp only; split_ifs <;> simp)
  exact ⟨d, σ, hb.isNatural he hrk hσ hs hh (sub_eq_zero.1 h2)⟩

end IsCoordBCD

/-! ### Dimensions -/

section Modules

variable {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V}

/-- The weights of a module with a saturated set of weights, in coordinates. -/
theorem IsCoordBCD.exists_dClosed {Y : CharLattice k I →+ (Fin (N + 3) → ℤ)} (hb : IsCoordBCD b e id Y) (he : e = 0 ∨ e = 1 ∨ e = 2)
    (hS : (reductiveRootDatum I hred hT).IsSaturatedSet {μ | wt I ρ μ ≠ ⊥}) :
    ∃ S : Finset (Fin (N + 3) → ℤ), DClosed Finset.univ (S : Set (Fin (N + 3) → ℤ)) ∧ S.card ≤ Module.finrank k V ∧ ∀ ν, wt I ρ ν ≠ ⊥ → Y ν ∈ S := by
  classical
  have hfin : {μ | wt I ρ μ ≠ ⊥}.Finite := finite_weights hT ρ
  have hcoe : ((hfin.toFinset.image Y : Finset (Fin (N + 3) → ℤ)) : Set (Fin (N + 3) → ℤ)) = Y '' {μ | wt I ρ μ ≠ ⊥} := by rw [Finset.coe_image, hfin.coe_toFinset]
  have hneg : ∀ v : Fin (N + 3) → ℤ, -v ⬝ᵥ -v = v ⬝ᵥ v := fun v => by simp
  have hD : DClosed Finset.univ (Y '' {μ | wt I ρ μ ≠ ⊥}) := by
    refine ⟨fun z hz i _ j _ hij n hn h => ?_, fun z hz i _ j _ hij n h => ?_⟩
    · have h1 := (hb.good_sub hij).sub_mem hS (by rw [sub_eq, (dot_pair hij _ 0).2]; norm_num) hz hn (by
        rw [sub_eq, (dot_pair hij _ 0).2, (dot_pair hij _ _).1]; linarith)
      convert h1 using 1
      funext l
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      split_ifs <;> ring
    · have h5 := fun z => dot_pair hij 1 z
      simp only [mul_one] at h5
      rcases h with ⟨hn, h⟩ | ⟨hn, h⟩
      · have h1 := (hb.good_add he hij).sub_mem hS (by rw [(h5 0).2]; norm_num) hz hn (by rw [(h5 0).2, (h5 _).1]; linarith)
        convert h1 using 1
        funext l
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        split_ifs <;> ring
      · have h1 := (hb.good_add he hij).neg.sub_mem hS (by rw [hneg, (h5 0).2]; norm_num) hz (neg_nonneg.2 hn) (by
          rw [hneg, neg_dotProduct, (h5 0).2, (h5 _).1]; linarith)
        convert h1 using 1
        funext l
        simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        split_ifs <;> ring
  refine ⟨hfin.toFinset.image Y, hcoe ▸ hD, Finset.card_image_le.trans (card_le_finrank hT _ fun μ hμ => hfin.mem_toFinset.1 hμ),
    fun ν hν => Finset.mem_image_of_mem _ (hfin.mem_toFinset.2 hν)⟩

theorem IsCoordBCD.dominantBCD {Y : CharLattice k I →+ (Fin (N + 3) → ℤ)} (hb : IsCoordBCD b e id Y) {x : CharLattice k I} (hx : Dominant b x) :
    DominantBCD e (Y x) where
  abs_le := (hb.dominant hx).1
  nonneg := (hb.dominant hx).2
  parity := hb.parity x
  even he i := by
    subst he
    obtain ⟨j, hj, hv⟩ := hb.exists_simple _ (Or.inr (Or.inl ⟨two_ne_zero, Fin.last _, by simp, rfl⟩))
    have h1 := hb.coroot j hj x
    rw [hv] at h1
    simp only [id, single_dotProduct, Pi.single_eq_same] at h1
    have h2 := hb.parity x i (Fin.last _)
    omega

/-- **Linked weights in coordinates.** -/
theorem Linked.linkedPair {Y : CharLattice k I →+ (Fin (N + 3) → ℤ)} (hb : IsCoordBCD b e id Y) (he : e = 0 ∨ e = 1 ∨ e = 2) (hf : HasFundamental b)
    (hrk : N + 3 = Module.finrank ℤ (CharLattice k I)) (p : ℕ) [Fact p.Prime] [CharP k p] (hp2 : p ≠ 2) {mu lam : CharLattice k I} (h : Linked b mu lam)
    (hne : mu ≠ lam) : LinkedPair p e (Y mu) (Y lam) := by
  obtain ⟨d, σ, ε, hσ⟩ := hb.exists_isNatural he hf hrk
  have hrho : ∀ i, rhoBCD N e i = rhoVec (N + 3) e i := fun i => by simp only [rhoBCD, rhoVec]; push_cast; ring
  refine .of_linkage (linkageBCD (k := k) e p hp2) Fact.out hp2 ⟨A, _, _, inferInstance, inferInstance, I, inferInstance, inferInstance, hred, hT, b, N + 3, id, Y, d, σ, ε,
    mu, lam, hb, hσ, h, fun i => by rw [Pi.add_apply, hrho]; rfl, fun i => by rw [Pi.add_apply, hrho]; rfl⟩ (hb.dominantBCD h.dominant_left)
    (hb.dominantBCD h.dominant_right) (fun he1 => ?_) (hb.inj.ne hne)
  have h1 := hb.cone_four_dvd (by rcases he with rfl | rfl | rfl <;> simp at he1 ⊢) h.sub_mem
  simpa using h1

end Modules

/-! ### Simply connected groups -/

theorem typeBCD_isCanonical (he : e = 0 ∧ 1 ≤ N ∨ e = 1 ∨ e = 2) : (typeBCD e (N + 3)).IsCanonical := by
  rcases he with ⟨rfl, h⟩ | rfl | rfl
  · change 4 ≤ N + 3; omega
  · change 2 ≤ N + 3; omega
  · change 3 ≤ N + 3; omega

/-- Coordinates for a simply connected group of type `D_r`, `B_r` or `C_r`. -/
theorem exists_isCoordBCD_of_isSimplyConnected (he : e = 0 ∧ 1 ≤ N ∨ e = 1 ∨ e = 2) (hsc : IsSimplyConnected I hred hT)
    (ht : IsOfDynkinType I hred hT (typeBCD e (N + 3))) : Subsingleton (GroupRootComponent I hred hT) ∧
      ∃ (b : (reductiveRootDatum I hred hT).Base) (Y : CharLattice k I →+ (Fin (N + 3) → ℤ)), IsCoordBCD b e id Y ∧ HasFundamental b ∧
        N + 3 = Module.finrank ℤ (CharLattice k I) := by
  obtain ⟨b, Y, hc, hb⟩ := exists_isCoordBCD_of_type (he.imp_left And.left) hsc.isSemisimpleGroup ht
  have hf : HasFundamental b := .of_isSimplyConnected hsc
  exact ⟨IsOfDynkinType.subsingleton_groupRootComponent ht (typeBCD_isCanonical he), b, Y, hb, hf, by rw [finrank_charLattice_of_hasFundamental hf hsc.isSemisimpleGroup, hc]⟩

/-- Types `D_r` (`e = 0`), `B_r` (`e = 1`) and `C_r` (`e = 2`), `r = N + 3`. -/
theorem IsCoordBCD.hwTwoMul {N : ℕ} {e : ℤ} {Y : CharLattice k I →+ (Fin (N + 3) → ℤ)} (hb : IsCoordBCD b e id Y) (he : e = 0 ∨ e = 1 ∨ e = 2)
    (hsub : Subsingleton (GroupRootComponent I hred hT)) (hf : HasFundamental b) (hrk : N + 3 = Module.finrank ℤ (CharLattice k I)) (p : ℕ) [Fact p.Prime] [CharP k p]
    (hp2 : p ≠ 2) : HwTwoMul b p := by
  obtain ⟨g, hg, -⟩ := hb.good_sub (show (0 : Fin (N + 3)) ≠ 1 by simp)
  refine hwTwoMul_of_saturated p hsub ⟨g, hg⟩ fun V W _ _ _ _ _ _ ρ σ lam mu hl hm hL hne _ hS hS' => ?_
  obtain ⟨S, h1, h3, h4⟩ := hb.exists_dClosed he hS
  obtain ⟨S', h1', h3', h4'⟩ := hb.exists_dClosed he hS'
  exact ((hL.linkedPair hb he hf hrk p hp2 hne).two_mul_le Fact.out hp2 he h1 h1' (h4 _ hl.ne_bot) (h4' _ hm.ne_bot)).trans (add_le_add h3 h3')

/-- Types `D_r` (`e = 0`, `r ≥ 4`), `B_r` (`e = 1`) and `C_r` (`e = 2`), `r = N + 3`, for a simply connected group. -/
theorem exists_hwTwoMul_typeBCD {N : ℕ} {e : ℤ} (he : e = 0 ∧ 1 ≤ N ∨ e = 1 ∨ e = 2) (p : ℕ) [Fact p.Prime] [CharP k p] (hp2 : p ≠ 2)
    (hsc : IsSimplyConnected I hred hT) (ht : IsOfDynkinType I hred hT (typeBCD e (N + 3))) : ∃ b : (reductiveRootDatum I hred hT).Base, HwTwoMul b p := by
  obtain ⟨hsub, b, Y, hb, hf, hrk⟩ := exists_isCoordBCD_of_isSimplyConnected he hsc ht
  exact ⟨b, hb.hwTwoMul (he.imp_left And.left) hsub hf hrk p hp2⟩

/-- **Type `B_r`, `r ≥ 3`.** -/
theorem exists_hwTwoMul_B (p : ℕ) [Fact p.Prime] [CharP k p] (hp2 : p ≠ 2) {r : ℕ} (hr : 3 ≤ r) (hsc : IsSimplyConnected I hred hT)
    (ht : IsOfDynkinType I hred hT (.B r)) : ∃ b : (reductiveRootDatum I hred hT).Base, HwTwoMul b p := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' hr
  exact exists_hwTwoMul_typeBCD (e := 1) (Or.inr (Or.inl rfl)) p hp2 hsc ht

/-- **Type `C_r`, `r ≥ 3`.** -/
theorem exists_hwTwoMul_C (p : ℕ) [Fact p.Prime] [CharP k p] (hp2 : p ≠ 2) {r : ℕ} (hr : 3 ≤ r) (hsc : IsSimplyConnected I hred hT)
    (ht : IsOfDynkinType I hred hT (.C r)) : ∃ b : (reductiveRootDatum I hred hT).Base, HwTwoMul b p := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' hr
  exact exists_hwTwoMul_typeBCD (e := 2) (Or.inr (Or.inr rfl)) p hp2 hsc ht

/-- **Type `D_r`, `r ≥ 4`.** -/
theorem exists_hwTwoMul_D (p : ℕ) [Fact p.Prime] [CharP k p] (hp2 : p ≠ 2) {r : ℕ} (hr : 4 ≤ r) (hsc : IsSimplyConnected I hred hT)
    (ht : IsOfDynkinType I hred hT (.D r)) : ∃ b : (reductiveRootDatum I hred hT).Base, HwTwoMul b p := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ r by omega)
  exact exists_hwTwoMul_typeBCD (e := 0) (Or.inl ⟨rfl, by omega⟩) p hp2 hsc ht

end Core
end GroupScheme
end AlgebraicGeometry
