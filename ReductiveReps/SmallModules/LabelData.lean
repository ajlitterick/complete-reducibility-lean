/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.List.GetD
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import ReductiveReps.SmallModules.RootData
import ReductiveReps.Weights.MajorCount

/-!
# Saturated sets of weights in terms of labels

Weights are given by their labels, as vectors `v : Fin r → ℤ`. Let `S` be a finite set of such vectors which is closed under strings for the simple roots, that is, the
rows of a Cartan matrix. The size of `S` is bounded from below in terms of a dominant weight `v ∈ S`. The data for a root system are given by lists of integers
(`IntVector.Dat`), so that finite checks are computations. This is used for the types `E_6`, `E_7`, `E_8` and `F_4`.

* `IntVector.CartanClosed`, `IntVector.RootClosed`: closure under strings, for the simple roots and for one root; `IntVector.RootClosed.word`: for all roots in a sequence of
  reflections.
* `IntVector.CartanClosed.mem_of_dominant`: a closed set contains the dominant weights below its elements.
* `IntVector.choose_le_card_of_chain`: a chain of roots of type `A_s` gives `C(x + s, s)` elements.
* `IntVector.Dat.Valid.CC_le`: a bound for the Casimir value `(v, v + 2ρ)` in terms of `⟨v, θ^∨⟩`, for the highest short root `θ`.
* `IntVector.Dat.Growth`: a closed set of labels which contains the dominant weight `v ≠ 0` has at least `B x` elements, where `x = ⟨v, θ^∨⟩ = ∑ m_i v_i`.
* `IntVector.Dat.SmallPairs`: a finite check. If `w < v` are dominant with `x ≤ X`, and a prime `p ≥ 5` divides half the difference of the Casimir values, then
  `2 p ≤ B x + 1`.
* `IntVector.Dat.Valid.two_mul_le`: if also `c x ^ 2 + k x ≤ d (B x + 1)` for `x > X`, then `2 p ≤ B x + 1` for all such pairs `w < v`. Indeed `2 p` is at most the
  difference of the Casimir values, because this is an even multiple of `p`.
-/

namespace IntVector

/-! ### Closed sets for a Cartan matrix -/

section Closed

variable {r : ℕ}

/-- `n` lies between `0` and `x`. -/
def Between (n x : ℤ) : Prop := (0 ≤ n ∧ n ≤ x) ∨ (x ≤ n ∧ n ≤ 0)

/-- Weights are given by their labels, and the row `M i` consists of the labels of the simple root `α_i`. The set `S` is closed under the strings of the simple
roots: with `v` it contains `v - n α_i` for all `n` between `0` and the label `v i`. -/
def CartanClosed (M : Fin r → Fin r → ℤ) (S : Set (Fin r → ℤ)) : Prop := ∀ v ∈ S, ∀ i, ∀ n, Between n (v i) → v - n • M i ∈ S

/-- `S` is closed under the strings of a root with labels `b` and coroot `v ↦ ∑ j, f j * v j`. -/
def RootClosed (S : Set (Fin r → ℤ)) (b f : Fin r → ℤ) : Prop := ∀ v ∈ S, ∀ n, Between n (∑ j, f j * v j) → v - n • b ∈ S

variable {M : Fin r → Fin r → ℤ} {S : Set (Fin r → ℤ)}

theorem CartanClosed.refl (hS : CartanClosed M S) {v : Fin r → ℤ} (hv : v ∈ S) (i : Fin r) : v - v i • M i ∈ S :=
  hS v hv i _ (by rcases le_total 0 (v i) with h | h; exacts [.inl ⟨h, le_rfl⟩, .inr ⟨le_rfl, h⟩])

theorem CartanClosed.simple (hS : CartanClosed M S) (i : Fin r) : RootClosed S (M i) (Pi.single i 1) := fun v hv n hn => hS v hv i n (by
  rwa [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_mul]) (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, one_mul] at hn)

theorem RootClosed.neg {b f : Fin r → ℤ} (h : RootClosed S b f) : RootClosed S (-b) (-f) := fun v hv n hn => by
  have := h v hv (-n) (by
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at hn
    unfold Between at hn ⊢; omega)
  rwa [neg_smul, ← smul_neg] at this

/-- Closure under strings is inherited by the reflected root. -/
theorem RootClosed.reflect (hS : CartanClosed M S) (h2 : ∀ i, M i i = 2) {b f : Fin r → ℤ} (h : RootClosed S b f) (i : Fin r) :
    RootClosed S (b - b i • M i) (f - (∑ j, f j * M i j) • Pi.single i 1) := fun v hv n hn => by
  have h1 : ∑ j, (f - (∑ j, f j * M i j) • (Pi.single i 1 : Fin r → ℤ)) j * v j = ∑ j, f j * (v - v i • M i) j := by
    have e1 : ∀ c : ℤ, ∑ j, (c • (Pi.single i 1 : Fin r → ℤ)) j * v j = c * v i := fun c => by
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ i) h)]; simp
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub, e1, Pi.smul_apply _ (M i), smul_eq_mul]
    rw [Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1] at hn
  have h3 := hS.refl (h _ (hS.refl hv i) n hn) i
  convert h3 using 1
  funext j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h2]; ring

/-- Dominant weights below a weight of a closed set belong to the set. -/
theorem CartanClosed.mem_of_dominant (hS : CartanClosed M S) {G : Fin r → Fin r → ℤ} {d : ℤ} (hd : 0 < d) (hG : ∀ i j, 0 ≤ G i j)
    (hMG : ∀ i j, ∑ k, M i k * G k j = if i = j then d else 0) (hoff : ∀ i j, i ≠ j → M i j ≤ 0) {κ : Fin r → ℤ} (hκ : ∀ i, 0 ≤ κ i) :
    ∀ (N : ℕ) (v : Fin r → ℤ) (n : Fin r → ℕ), v ∈ S → ∑ i, n i = N → v - κ = ∑ i, (n i : ℤ) • M i → κ ∈ S
  | 0, v, n, hv, hN, h => by
    have h0 : ∀ i, n i = 0 := fun i => (Finset.sum_eq_zero_iff.1 hN) i (Finset.mem_univ i)
    rw [Finset.sum_eq_zero fun i _ => by rw [h0, Nat.cast_zero, zero_smul], sub_eq_zero] at h
    rwa [← h]
  | N + 1, v, n, hv, hN, h => by
    classical
    obtain ⟨i, hi, hvi⟩ : ∃ i, 0 < n i ∧ 0 < (∑ i, (n i : ℤ) • M i) i := by
      by_contra hcon
      push Not at hcon
      have h1 : ∀ i, (∑ i, (n i : ℤ) • M i) i ≤ 0 := fun i => by
        rcases Nat.eq_zero_or_pos (n i) with h0 | h0
        · rw [Finset.sum_apply]
          refine Finset.sum_nonpos fun j _ => ?_
          rw [Pi.smul_apply, smul_eq_mul]
          by_cases hij : j = i
          · subst hij; rw [h0]; simp
          · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hoff j i hij)
        · exact hcon i h0
      have h2 : ∀ j, d * n j ≤ 0 := fun j => by
        have : ∑ i, (∑ l, (n l : ℤ) • M l) i * G i j = d * n j := by
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
          rw [Finset.sum_comm]
          have : ∀ l, ∑ i, (n l : ℤ) * M l i * G i j = n l * if l = j then d else 0 := fun l => by
            rw [← hMG l j, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          simp only [this, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
        rw [← this]
        exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg (h1 i) (hG i j)
      have h3 : ∑ i, n i = 0 := Finset.sum_eq_zero fun j _ => by
        by_contra h0
        have := h2 j
        have : 0 < d * n j := mul_pos hd (by exact_mod_cast Nat.pos_of_ne_zero h0)
        omega
      omega
    have h4 : 1 ≤ v i := by
      have := congrFun h i
      rw [Pi.sub_apply] at this
      have := hκ i
      omega
    refine CartanClosed.mem_of_dominant hS hd hG hMG hoff hκ N (v - (1 : ℤ) • M i) (Function.update n i (n i - 1)) (hS v hv i 1 (.inl ⟨by norm_num, h4⟩)) ?_ ?_
    · rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hN
      rw [Finset.sdiff_singleton_eq_erase]; omega
    · have e : ∀ j ∈ Finset.univ.erase i, ((Function.update n i (n i - 1) j : ℕ) : ℤ) • M j = (n j : ℤ) • M j := fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [sub_right_comm, h, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase (a := i) _ _ (Finset.mem_univ i), Finset.sum_congr rfl e,
        Function.update_self]
      push_cast [Nat.cast_sub hi]
      rw [sub_smul]; abel

end Closed

theorem height_refl {r : ℕ} {M : Fin r → Fin r → ℤ} {h : Fin r → ℤ} (u : Fin r → ℤ) (i : Fin r) :
    ∑ j, (u - u i • M i) j * h j = ∑ j, u j * h j - u i * ∑ j, M i j * h j := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-! ### Computations with lists -/

/-- The scalar product of two lists. -/
def dot : List ℤ → List ℤ → ℤ
  | a :: as, b :: bs => a * b + dot as bs
  | _, _ => 0

theorem ofFn_vec {r : ℕ} {l : List ℤ} (h : l.length = r) : List.ofFn (vec r l) = l := by
  subst h; exact List.ext_getElem (by simp) fun i h1 h2 => by simp [vec, List.getElem?_eq_getElem h2]

theorem dot_eq : ∀ {r : ℕ} {a b : List ℤ}, a.length = r → b.length = r → dot a b = ∑ i, vec r a i * vec r b i
  | 0, [], [], _, _ => by simp [dot]
  | r + 1, a :: as, b :: bs, h1, h2 => by
    rw [dot, dot_eq (r := r) (by simpa using h1) (by simpa using h2), Fin.sum_univ_succ]
    rfl

/-! ### Enumeration of dominant vectors -/

/-- The lists `l` of natural numbers with `∑ m_i l_i ≤ X`. -/
def doms : List ℕ → ℕ → List (List ℤ)
  | [], _ => [[]]
  | m :: ms, X => (List.range (X / m + 1)).flatMap fun a => (doms ms (X - a * m)).map (List.cons (a : ℤ))

/-- `∑ m_i l_i` as a natural number. -/
def wdot : List ℕ → List ℤ → ℕ
  | m :: ms, a :: as => m * a.toNat + wdot ms as
  | _, _ => 0

theorem mem_doms : ∀ {ms : List ℕ} {X : ℕ} {l : List ℤ}, (∀ m ∈ ms, 0 < m) → (l ∈ doms ms X ↔ l.length = ms.length ∧ (∀ x ∈ l, 0 ≤ x) ∧ wdot ms l ≤ X)
  | [], X, l, _ => by
    rw [doms, List.mem_singleton]
    exact ⟨fun h => by subst h; simp [wdot], fun h => List.eq_nil_of_length_eq_zero h.1⟩
  | m :: ms, X, l, hm => by
    have hm0 : 0 < m := hm m List.mem_cons_self
    have ih := fun X l => mem_doms (ms := ms) (X := X) (l := l) fun m h => hm m (List.mem_cons_of_mem _ h)
    simp only [doms, List.mem_flatMap, List.mem_range, List.mem_map, ih]
    constructor
    · rintro ⟨a, ha, l, ⟨h1, h2, h3⟩, rfl⟩
      have h4 : a * m ≤ X := (Nat.le_div_iff_mul_le hm0).1 (Nat.lt_succ_iff.1 ha)
      refine ⟨by simp [h1], fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · positivity
        · exact h2 x hx
      · rw [wdot, Int.toNat_natCast, mul_comm]; omega
    · rintro ⟨h1, h2, h3⟩
      cases l with
      | nil => simp at h1
      | cons a l =>
        obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le (h2 a List.mem_cons_self)
        rw [wdot, Int.toNat_natCast, mul_comm] at h3
        exact ⟨a, Nat.lt_succ_iff.2 ((Nat.le_div_iff_mul_le hm0).2 (by omega)), l, ⟨by simpa using h1, fun x hx => h2 x (List.mem_cons_of_mem _ hx), by omega⟩, rfl⟩

/-! ### Coefficients with respect to the simple roots -/

namespace Dat

variable (D : Dat) (r : ℕ)

/-- `d` times the coefficients of the weight with labels `l` with respect to the simple roots. -/
def up (l : List ℤ) : List ℤ := D.GT.map (dot l)

/-- The coefficients `b - a` are natural numbers which are divisible by `d`. -/
def leB (d : ℕ) : List ℤ → List ℤ → Bool
  | a :: as, b :: bs => match b - a with
    | .ofNat n => Nat.beq (n % d) 0 && leB d as bs
    | .negSucc _ => false
  | _, _ => true

/-- `2 d` times the eigenvalue of the Casimir operator. -/
def cc (l : List ℤ) : ℤ := dot (List.zipWith (· * ·) (D.up l) D.q) (l.map (· + 2))

theorem leB_iff (d : ℕ) : ∀ {a b : List ℤ}, a.length = b.length → (leB d a b = true ↔ ∀ i < a.length, 0 ≤ b.getD i 0 - a.getD i 0 ∧ (d : ℤ) ∣ b.getD i 0 - a.getD i 0)
  | [], [], _ => by simp [leB]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
    have ih := leB_iff d (a := as) (b := bs) (by simpa using h)
    have e : (∀ i < (a :: as).length, 0 ≤ (b :: bs).getD i 0 - (a :: as).getD i 0 ∧ (d : ℤ) ∣ (b :: bs).getD i 0 - (a :: as).getD i 0) ↔
        (0 ≤ b - a ∧ (d : ℤ) ∣ b - a) ∧ ∀ i < as.length, 0 ≤ bs.getD i 0 - as.getD i 0 ∧ (d : ℤ) ∣ bs.getD i 0 - as.getD i 0 :=
      ⟨fun h => ⟨h 0 (by simp), fun i hi => h (i + 1) (by simpa using hi)⟩, fun h i hi => by
        cases i with
        | zero => exact h.1
        | succ i => exact h.2 i (by simpa using hi)⟩
    rw [e, ← ih, leB]
    rcases b - a with n | n
    · simp only [Bool.and_eq_true, Nat.beq_eq, Int.ofNat_eq_natCast, Int.natCast_dvd_natCast, Nat.dvd_iff_mod_eq_zero, Nat.cast_nonneg, true_and]
    · simp

/-- Closed sets of labels which contain a dominant weight `v ≠ 0` have at least `B x` elements, where `x = ∑ m_i v_i`. -/
def Growth (B : ℕ → ℕ) : Prop := ∀ (S : Finset (Fin r → ℤ)), CartanClosed (D.cart r) (S : Set (Fin r → ℤ)) → ∀ v ∈ S, (∀ i, 0 ≤ v i) → v ≠ 0 →
  ∀ x : ℕ, ∑ i, (D.mm r i : ℤ) * v i = x → B x ≤ S.card

/-- The number `p` has a proper divisor. -/
def np (p : ℕ) : Bool := (List.range p).any fun q => Nat.ble 2 q && Nat.beq (p % q) 0

/-- The check for the pairs of dominant weights `w < v` with `∑ m_i v_i ≤ X` and the primes `5 ≤ p < N`. -/
def SmallPairs (B : ℕ → ℕ) (X N : ℕ) : Prop := ∀ v ∈ doms D.m X, ∀ w ∈ doms D.m X, w ≠ v → leB D.d (D.up w) (D.up v) = true → ∀ p ∈ List.range N, 5 ≤ p →
  (2 * D.d * p : ℤ) ∣ D.cc v - D.cc w → np p = true ∨ 2 * p ≤ B (wdot D.m v) + 1

instance (B : ℕ → ℕ) (X N : ℕ) : Decidable (D.SmallPairs B X N) := by unfold SmallPairs; infer_instance

variable {D : Dat} {r : ℕ} (hD : D.Valid r)

include hD

theorem Valid.length_up (l : List ℤ) : (D.up l).length = r := by rw [up, List.length_map, hD.lG]

theorem Valid.up_eq {l : List ℤ} (hl : l.length = r) (j : Fin r) : (D.up l).getD j 0 = ∑ i, vec r l i * D.G r i j := by
  rw [up, List.getD_eq_getElem _ _ (by rw [List.length_map, hD.lG]; exact j.2), List.getElem_map, dot_eq hl]
  · exact Finset.sum_congr rfl fun i _ => by rw [G, vec, vec, List.getD_eq_getElem D.GT _ (by rw [hD.lG]; exact j.2)]
  · have := hD.lG' j
    rwa [List.getD_eq_getElem D.GT _ (by rw [hD.lG]; exact j.2)] at this

/-- The coefficients of `∑ n_i α_i`. -/
theorem Valid.coeff {v w n : Fin r → ℤ} (h : v - w = ∑ i, n i • D.cart r i) (j : Fin r) : ∑ i, v i * D.G r i j - ∑ i, w i * D.G r i j = D.d * n j := by
  rw [← Finset.sum_sub_distrib]
  have : ∀ i, v i * D.G r i j - w i * D.G r i j = ∑ l, n l * D.cart r l i * D.G r i j := fun i => by
    rw [← sub_mul, ← Pi.sub_apply, h, Finset.sum_apply, Finset.sum_mul]; rfl
  rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_comm]
  have : ∀ l, ∑ i, n l * D.cart r l i * D.G r i j = n l * if l = j then (D.d : ℤ) else 0 := fun l => by
    rw [← hD.MG l j, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [this, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring

/-- A vector is determined by its coefficients. -/
theorem Valid.sub_eq {v w n : Fin r → ℤ} (h : ∀ j, ∑ i, v i * D.G r i j - ∑ i, w i * D.G r i j = D.d * n j) : v - w = ∑ i, n i • D.cart r i := by
  funext t
  refine mul_left_cancel₀ (show (D.d : ℤ) ≠ 0 by exact_mod_cast hD.dpos.ne') ?_
  have h1 : ∀ v : Fin r → ℤ, ∑ j, (∑ i, v i * D.G r i j) * D.cart r j t = D.d * v t := fun v => by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    have : ∀ i, ∑ j, v i * D.G r i j * D.cart r j t = v i * if i = t then (D.d : ℤ) else 0 := fun i => by
      rw [← hD.GM i t, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [this, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
  rw [Pi.sub_apply, mul_sub, ← h1, ← h1, ← Finset.sum_sub_distrib, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [← sub_mul, h j]; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem Valid.leB_iff {v w : Fin r → ℤ} : leB D.d (D.up (List.ofFn w)) (D.up (List.ofFn v)) = true ↔ ∃ n : Fin r → ℕ, v - w = ∑ i, (n i : ℤ) • D.cart r i := by
  have hl : ∀ v : Fin r → ℤ, (List.ofFn v).length = r := fun v => List.length_ofFn
  rw [Dat.leB_iff _ (by rw [hD.length_up, hD.length_up]), hD.length_up]
  constructor
  · intro h
    have h1 : ∀ j : Fin r, ∃ n : ℕ, ∑ i, v i * D.G r i j - ∑ i, w i * D.G r i j = D.d * n := fun j => by
      obtain ⟨h2, n, h3⟩ := h j j.2
      rw [hD.up_eq (hl _), hD.up_eq (hl _), vec_ofFn, vec_ofFn] at h2 h3
      have hd : (0 : ℤ) < D.d := by exact_mod_cast hD.dpos
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by rw [h3] at h2; exact nonneg_of_mul_nonneg_right h2 hd)
      exact ⟨n, h3⟩
    choose n hn using h1
    exact ⟨n, hD.sub_eq hn⟩
  · rintro ⟨n, hn⟩ j hj
    have := hD.coeff hn ⟨j, hj⟩
    have e1 := hD.up_eq (hl v) ⟨j, hj⟩
    have e2 := hD.up_eq (hl w) ⟨j, hj⟩
    rw [vec_ofFn] at e1 e2
    change (D.up _).getD j 0 = _ at e1 e2
    rw [e1, e2, this]
    exact ⟨by positivity, dvd_mul_right _ _⟩

theorem Valid.height (i : Fin r) : 0 < ∑ j, D.cart r i j * ∑ l, D.G r j l := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun l _ => hD.MG i l, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i)]
  exact_mod_cast hD.dpos

omit hD in
theorem wdot_eq : ∀ {r : ℕ} {m : List ℕ} {v : Fin r → ℤ}, m.length = r → (∀ i, 0 ≤ v i) → (wdot m (List.ofFn v) : ℤ) = ∑ i : Fin r, (m.getD i 0 : ℤ) * v i
  | 0, [], v, _, _ => by simp [wdot]
  | r + 1, m :: ms, v, h, hv => by
    rw [List.ofFn_succ, wdot, Fin.sum_univ_succ]
    push_cast
    rw [wdot_eq (by simpa using h) fun i => hv _, Int.toNat_of_nonneg (hv 0)]; rfl

/-! ### The Casimir number -/

/-- `2 d` times the eigenvalue of the Casimir operator on a module of highest weight `v`. -/
def CC (D : Dat) {r : ℕ} (v : Fin r → ℤ) : ℤ := ∑ j, (∑ i, v i * D.G r i j) * D.qq r j * (v j + 2)

theorem Valid.cc_eq (v : Fin r → ℤ) : D.cc (List.ofFn v) = D.CC v := by
  have hl : (D.up (List.ofFn v)).length = r := hD.length_up _
  rw [cc, dot_eq (r := r) (by rw [List.length_zipWith, hl, hD.lq, min_self]) (by simp)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 := hD.up_eq (List.length_ofFn (f := v)) j
  rw [vec_ofFn] at h1
  rw [← h1, vec, vec, qq, List.getD_eq_getElem _ _ (by rw [List.length_zipWith, hl, hD.lq, min_self]; exact j.2), List.getElem_zipWith,
    List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getD_eq_getElem (D.up _) _ (by rw [hl]; exact j.2), List.getD_eq_getElem D.q _ (by rw [hD.lq]; exact j.2)]
  simp

omit hD in
/-- A symmetric integral form with even diagonal is even. -/
theorem even_form : ∀ {r : ℕ} (B : Fin r → Fin r → ℤ), (∀ i j, B i j = B j i) → (∀ i, Even (B i i)) → ∀ x : Fin r → ℤ, Even (∑ i, ∑ j, x i * x j * B i j)
  | 0, B, _, _, x => by simp
  | r + 1, B, hB, hB', x => by
    obtain ⟨a, ha⟩ := even_form (fun i j => B i.succ j.succ) (fun i j => hB _ _) (fun i => hB' _) fun i => x i.succ
    obtain ⟨c, hc⟩ := hB' 0
    refine ⟨a + x 0 * x 0 * c + ∑ j : Fin r, x 0 * x j.succ * B 0 j.succ, ?_⟩
    simp only [Fin.sum_univ_succ, Finset.sum_add_distrib]
    rw [ha, hc, Finset.sum_congr rfl fun i _ => show x (Fin.succ i) * x 0 * B i.succ 0 = x 0 * x i.succ * B 0 i.succ by rw [hB i.succ 0]; ring]
    ring

/-- The difference of two Casimir numbers. -/
theorem Valid.casimir {v w : Fin r → ℤ} {n : Fin r → ℕ} (h : v - w = ∑ i, (n i : ℤ) • D.cart r i) :
    ∃ y, 2 * y = ∑ j, n j * D.qq r j * (v j + w j + 2) ∧ D.CC v - D.CC w = 2 * D.d * y := by
  obtain ⟨a, ha⟩ := even_form (fun i j => D.cart r i j * D.qq r j) hD.symM (fun i => by rw [hD.diag]; exact even_two_mul _) fun i => (n i : ℤ)
  have h1 : ∑ j, n j * D.qq r j * (v j + w j + 2) = 2 * (a + ∑ j, n j * D.qq r j * (w j + 1)) := by
    have e : ∑ j, (n j : ℤ) * D.qq r j * (v j - w j) = a + a := by
      rw [← ha, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Pi.sub_apply, h, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [mul_add, Finset.mul_sum, two_mul a, ← e, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  refine ⟨_, h1.symm, ?_⟩
  have h2 : ∑ j, (∑ i, v i * D.G r i j) * D.qq r j * w j = ∑ j, (∑ i, w i * D.G r i j) * D.qq r j * v j := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    linear_combination (v j * w i) * hD.symG j i
  have h3 : 2 * (D.d : ℤ) * (a + ∑ j, n j * D.qq r j * (w j + 1)) = ∑ j, (D.d * n j) * D.qq r j * (v j + w j + 2) := by
    rw [mul_comm 2, mul_assoc, ← h1, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have h4 : ∑ j, (∑ i, v i * D.G r i j - ∑ i, w i * D.G r i j) * D.qq r j * (v j + w j + 2) = D.CC v - D.CC w +
      (∑ j, (∑ i, v i * D.G r i j) * D.qq r j * w j - ∑ j, (∑ i, w i * D.G r i j) * D.qq r j * v j) := by
    rw [CC, CC, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h3, Finset.sum_congr rfl fun j _ => by rw [← hD.coeff h j], h4, h2, sub_self, add_zero]

theorem Valid.CC_nonneg {v : Fin r → ℤ} (hv : ∀ i, 0 ≤ v i) : 0 ≤ D.CC v := Finset.sum_nonneg fun j _ =>
  mul_nonneg (mul_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hv i) (hD.Gnn i j)) (hD.qpos j).le) (by have := hv j; omega)

theorem Valid.CC_le {v : Fin r → ℤ} (hv : ∀ i, 0 ≤ v i) {x : ℤ} (hx : ∑ i, (D.mm r i : ℤ) * v i = x) : D.CC v ≤ D.c * x ^ 2 + D.k * x := by
  have h1 : D.CC v = ∑ i, ∑ j, v i * v j * (D.G r i j * D.qq r j) + ∑ i, v i * (2 * ∑ j, D.G r i j * D.qq r j) := by
    have : ∑ i, v i * (2 * ∑ j, D.G r i j * D.qq r j) = ∑ i, ∑ j, 2 * v i * (D.G r i j * D.qq r j) := Finset.sum_congr rfl fun i _ => by
      rw [← mul_assoc, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, ← Finset.sum_add_distrib, CC]
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : D.c * x ^ 2 + D.k * x = ∑ i, ∑ j, v i * v j * (D.c * (D.mm r i * D.mm r j) : ℤ) + ∑ i, v i * (D.k * D.mm r i) := by
    rw [← hx, sq, Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine congrArg₂ _ (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun i _ => by ring)
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2]
  exact add_le_add (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hD.b1 i j) (mul_nonneg (hv i) (hv j)))
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hD.b2 i) (hv i))

theorem Valid.casimir_pos {v w : Fin r → ℤ} {n : Fin r → ℕ} (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i) (hne : w ≠ v) (h : v - w = ∑ i, (n i : ℤ) • D.cart r i) :
    0 < ∑ j, n j * D.qq r j * (v j + w j + 2) := by
  have h0 : ∀ j ∈ Finset.univ, 0 ≤ n j * D.qq r j * (v j + w j + 2) := fun j _ =>
    mul_nonneg (mul_nonneg (by positivity) (hD.qpos j).le) (by have := hv j; have := hw j; omega)
  obtain ⟨j, hj⟩ : ∃ j, n j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [Finset.sum_eq_zero fun i _ => by rw [hcon, Nat.cast_zero, zero_smul], sub_eq_zero] at h
    exact hne h.symm
  refine Finset.sum_pos' h0 ⟨j, Finset.mem_univ j, mul_pos (mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hj) (hD.qpos j)) ?_⟩
  have := hv j; have := hw j; omega

/-! ### Primes which divide the difference of two Casimir numbers -/

/-- Half the difference of the Casimir numbers of two dominant weights `w < v`, if `p` divides the difference. -/
theorem Valid.exists_y {v w : Fin r → ℤ} {n : Fin r → ℕ} (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i) (hne : w ≠ v) (h : v - w = ∑ i, (n i : ℤ) • D.cart r i) {p : ℕ}
    (hp : p.Prime) (h5 : 5 ≤ p) (hd : (p : ℤ) ∣ ∑ j, n j * D.qq r j * (v j + w j + 2)) :
    ∃ y : ℕ, 0 < y ∧ p ∣ y ∧ D.CC v - D.CC w = 2 * D.d * y ∧ 2 * D.d * y ≤ D.CC v := by
  obtain ⟨y, h1, h2⟩ := hD.casimir h
  have h3 := hD.casimir_pos hv hw hne h
  rw [← h1] at h3 hd
  obtain ⟨y, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ y by omega)
  refine ⟨y, by omega, ?_, h2, ?_⟩
  · have h4 : p ∣ 2 * y := by exact_mod_cast hd
    exact (hp.dvd_mul.1 h4).resolve_left fun h => absurd (Nat.le_of_dvd (by norm_num) h) (by omega)
  · have := hD.CC_nonneg hw; rw [← h2]; omega

/-! ### Finite checks -/

omit hD in
theorem not_np {p : ℕ} (hp : p.Prime) : np p = false := by
  rw [← Bool.not_eq_true, np, List.any_eq_true]
  rintro ⟨q, h1, h2⟩
  rw [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h2
  rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero h2.2) with rfl | rfl
  · omega
  · exact absurd (List.mem_range.1 h1) (lt_irrefl _)

theorem Valid.wdot_ofFn {v : Fin r → ℤ} (hv : ∀ i, 0 ≤ v i) : (wdot D.m (List.ofFn v) : ℤ) = ∑ i, (D.mm r i : ℤ) * v i := wdot_eq hD.lm hv

theorem Valid.ofFn_mem_doms {v : Fin r → ℤ} (hv : ∀ i, 0 ≤ v i) {X : ℕ} (hX : ∑ i, (D.mm r i : ℤ) * v i ≤ X) : List.ofFn v ∈ doms D.m X := by
  refine (mem_doms hD.mpos).2 ⟨by rw [List.length_ofFn, hD.lm], fun x hx => ?_, by rw [← hD.wdot_ofFn hv] at hX; exact_mod_cast hX⟩
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
  exact hv i

theorem Valid.eq_zero_of_wdot {v : Fin r → ℤ} (hv : ∀ i, 0 ≤ v i) (h : ∑ i, (D.mm r i : ℤ) * v i = 0) : v = 0 := by
  funext i
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (by positivity) (hv i)).1 h i (Finset.mem_univ i)
  refine (mul_eq_zero.1 h1).resolve_left ?_
  have : 0 < D.mm r i := by
    rw [mm, List.getD_eq_getElem _ _ (by rw [hD.lm]; exact i.2)]; exact hD.mpos _ (List.getElem_mem _)
  exact_mod_cast this.ne'

/-! ### Pairs of dominant weights -/

/-- The value at the coroot of the highest short root is monotone. -/
theorem Valid.sum_mm_le {v w : Fin r → ℤ} {n : Fin r → ℕ} (h : v - w = ∑ i, (n i : ℤ) • D.cart r i) :
    ∑ i, (D.mm r i : ℤ) * w i ≤ ∑ i, (D.mm r i : ℤ) * v i := by
  rw [← sub_nonneg, ← Finset.sum_sub_distrib]
  have : ∀ i, (D.mm r i : ℤ) * v i - D.mm r i * w i = ∑ j, (n j : ℤ) * (D.cart r j i * D.mm r i) := fun i => by
    rw [← mul_sub, ← Pi.sub_apply, h, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
  rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_comm]
  exact Finset.sum_nonneg fun j _ => by rw [← Finset.mul_sum]; exact mul_nonneg (by positivity) (hD.mdom j)

/-- **Pairs of dominant weights with the Casimir condition.** -/
theorem Valid.two_mul_le {B : ℕ → ℕ} {X N : ℕ} (hsmall : D.SmallPairs B X N) (hN : D.c * X ^ 2 + D.k * X < 2 * D.d * N)
    (hbig : ∀ x, X < x → D.c * x ^ 2 + D.k * x ≤ D.d * (B x + 1)) {v w : Fin r → ℤ} {n : Fin r → ℕ} (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i) (hne : w ≠ v)
    (h : v - w = ∑ i, (n i : ℤ) • D.cart r i) {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hd : (p : ℤ) ∣ ∑ j, n j * D.qq r j * (v j + w j + 2)) {x : ℕ}
    (hx : ∑ i, (D.mm r i : ℤ) * v i = x) : 2 * p ≤ B x + 1 := by
  obtain ⟨y, h0, h1, h2, h3⟩ := hD.exists_y hv hw hne h hp h5 hd
  have h4 : 2 * D.d * y ≤ D.c * x ^ 2 + D.k * x := by exact_mod_cast h3.trans (hD.CC_le hv hx)
  have h5' : 2 * D.d * p ≤ D.c * x ^ 2 + D.k * x := (Nat.mul_le_mul_left _ (Nat.le_of_dvd h0 h1)).trans h4
  rcases Nat.lt_or_ge X x with hX | hX
  · have := h5'.trans (hbig x hX)
    refine le_of_mul_le_mul_left ?_ hD.dpos
    linarith
  · have hpN : p < N := by
      have h6 : D.c * x ^ 2 + D.k * x ≤ D.c * X ^ 2 + D.k * X := by gcongr
      exact lt_of_mul_lt_mul_left ((h5'.trans h6).trans_lt hN) (Nat.zero_le _)
    have e : wdot D.m (List.ofFn v) = x := by exact_mod_cast (hD.wdot_ofFn hv).trans hx
    have h7 := hsmall _ (hD.ofFn_mem_doms hv (X := X) (by rw [hx]; exact_mod_cast hX)) _
      (hD.ofFn_mem_doms hw (X := X) ((hD.sum_mm_le h).trans (by rw [hx]; exact_mod_cast hX))) (fun h => hne (List.ofFn_injective h)) (hD.leB_iff.2 ⟨n, h⟩) p
      (List.mem_range.2 hpN) h5 (by rw [hD.cc_eq, hD.cc_eq, h2]; exact mul_dvd_mul_left _ (by exact_mod_cast h1))
    rw [e, not_np hp] at h7
    exact h7.resolve_left Bool.false_ne_true

end Dat

/-! ### Chains of roots -/

section Chains

open Equiv in
theorem comp_perm_mem {n : ℕ} {Z : Set (Fin (n + 1) → ℤ)} (h : ∀ z ∈ Z, ∀ t : Fin n, z ∘ swap t.castSucc t.succ ∈ Z) (σ : Perm (Fin (n + 1))) : ∀ z ∈ Z, z ∘ σ ∈ Z := by
  have h1 : σ ∈ Submonoid.closure (Set.range fun i : Fin n => swap i.castSucc i.succ) := by rw [Perm.mclosure_swap_castSucc_succ]; trivial
  induction h1 using Submonoid.closure_induction with
  | mem x hx => obtain ⟨t, rfl⟩ := hx; exact fun z hz => h z hz t
  | one => exact fun z hz => hz
  | mul x y _ _ hx hy => exact fun z hz => hy _ (hx z hz)

open Equiv in
/-- A set of integer vectors which is closed under strings for neighbouring coordinates is closed under strings. -/
theorem stringClosed_of_adjacent {n : ℕ} {Z : Set (Fin (n + 1) → ℤ)}
    (h : ∀ z ∈ Z, ∀ t : Fin n, ∀ u, Between u (z t.castSucc - z t.succ) → move z t.castSucc t.succ u ∈ Z) : StringClosed Finset.univ Z := by
  have hσ := comp_perm_mem (Z := Z) fun z hz t => by
    have h1 := h z hz t (z t.castSucc - z t.succ) (by rcases le_total 0 (z t.castSucc - z t.succ) with h | h; exacts [.inl ⟨h, le_rfl⟩, .inr ⟨le_rfl, h⟩])
    convert h1 using 1
    have hne : t.castSucc ≠ t.succ := (Fin.castSucc_lt_succ).ne
    funext j
    rw [Function.comp_apply]
    by_cases h2 : j = t.castSucc
    · rw [h2, swap_apply_left, move_left _ hne]; ring
    · by_cases h3 : j = t.succ
      · rw [h3, swap_apply_right, move_right _ hne]; ring
      · rw [swap_apply_of_ne_of_ne h2 h3, move_other _ h2 h3]
  intro z hz i _ j _ hij u h0 hu
  cases n with
  | zero => exact absurd (Fin.ext (by omega)) hij
  | succ n =>
    obtain ⟨σ, h1, h2⟩ : ∃ σ : Perm (Fin (n + 2)), σ (0 : Fin (n + 1)).castSucc = i ∧ σ (0 : Fin (n + 1)).succ = j := by
      have hj' : swap 0 i j ≠ 0 := fun h => hij (by have := congrArg (swap 0 i) h; rwa [swap_apply_self, swap_apply_left, eq_comm] at this)
      refine ⟨swap 0 i * swap 1 (swap 0 i j), ?_, ?_⟩
      · rw [Fin.castSucc_zero, Perm.mul_apply, swap_apply_of_ne_of_ne (by simp) hj'.symm, swap_apply_left]
      · rw [Fin.succ_zero_eq_one, Perm.mul_apply, swap_apply_left, swap_apply_self]
    have h3 := hσ σ⁻¹ _ (h _ (hσ σ z hz) 0 u (.inl ⟨h0, by simpa only [Function.comp_apply, h1, h2] using hu⟩))
    convert h3 using 1
    funext l
    have e1 : ∀ a b, σ a = b → (σ⁻¹ l = a ↔ l = b) := fun a b h => by rw [Perm.inv_eq_iff_eq, h]
    simp only [move, Function.comp_apply, Pi.add_apply, Pi.sub_apply, show σ (σ⁻¹ l) = l from σ.apply_symm_apply l, Pi.single_apply, e1 _ _ h1, e1 _ _ h2]

theorem diff_unique {s : ℕ} {z z' : Fin (s + 1) → ℤ} (h : ∀ t : Fin s, z t.castSucc - z t.succ = z' t.castSucc - z' t.succ) (hs : ∑ i, z i = ∑ i, z' i) : z = z' := by
  have h1 : ∀ j, z j - z' j = z 0 - z' 0 := fun j => by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih => have := h j; omega
  have h2 : ∑ i, (z i - z' i) = 0 := by rw [Finset.sum_sub_distrib, hs, sub_self]
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have h3 := (mul_eq_zero.1 h2).resolve_left (by positivity)
  funext j; have := h1 j; omega

/-- **Chains of roots of type `A`.** Let `β_1, …, β_s` be roots whose pairings with the coroots `f_1, …, f_s` are given by the Cartan matrix of type `A_s`. A finite set
which is closed under the strings of these roots and contains `v` has at least `C(x + s, s)` elements, where `x = f_t(v) ≥ 0`. -/
theorem choose_le_card_of_chain {r s : ℕ} {S : Finset (Fin r → ℤ)} (B F : Fin s → Fin r → ℤ) (hS : ∀ t, RootClosed (S : Set (Fin r → ℤ)) (B t) (F t))
    (hA : ∀ a b, ∑ j, F a j * B b j = if a = b then 2 else if a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 then -1 else 0) {v : Fin r → ℤ} (hv : v ∈ S) (t : Fin s) {x : ℕ}
    (hx : ∑ j, F t j * v j = x) : (x + s).choose s ≤ S.card := by
  classical
  let P : (Fin r → ℤ) → (Fin (s + 1) → ℤ) → Prop := fun v z => ∀ t : Fin s, z t.castSucc - z t.succ = ∑ j, F t j * v j
  obtain ⟨z0, h0⟩ : ∃ z0, P v z0 := ⟨fun j => -∑ t : Fin s with t.val < j.val, ∑ j, F t j * v j, fun t => by
    have : (Finset.univ.filter fun a : Fin s => a.val < t.succ.val) = insert t (Finset.univ.filter fun a : Fin s => a.val < t.castSucc.val) := by
      ext a; simp [Fin.ext_iff]; omega
    beta_reduce
    rw [this, Finset.sum_insert (by simp)]; ring⟩
  let Q : (Fin r → ℤ) → (Fin (s + 1) → ℤ) → Prop := fun v z => ∑ i, z i = ∑ i, z0 i ∧ P v z
  let g : (Fin r → ℤ) → Finset (Fin (s + 1) → ℤ) := fun v => if h : ∃ z, Q v z then {h.choose} else ∅
  have hg : ∀ v z, z ∈ g v ↔ Q v z := fun v z => by
    simp only [g]
    split
    · rename_i h
      rw [Finset.mem_singleton]
      refine ⟨fun h1 => h1 ▸ h.choose_spec, fun h1 => diff_unique (fun t => ?_) (h1.1.trans h.choose_spec.1.symm)⟩
      rw [h1.2 t, h.choose_spec.2 t]
    · rename_i h
      exact ⟨fun h1 => absurd h1 (Finset.notMem_empty _), fun h1 => absurd ⟨z, h1⟩ h⟩
  have hcard : (S.biUnion g).card ≤ S.card := by
    refine (Finset.card_biUnion_le_card_mul S g 1 fun v _ => ?_).trans (by rw [mul_one])
    simp only [g]; split <;> simp
  have hclosed : StringClosed Finset.univ ((S.biUnion g : Finset (Fin (s + 1) → ℤ)) : Set (Fin (s + 1) → ℤ)) := by
    refine stringClosed_of_adjacent fun z hz a u hu => ?_
    rw [Finset.mem_coe, Finset.mem_biUnion] at hz ⊢
    obtain ⟨w, hw, hz⟩ := hz
    rw [hg] at hz
    have hne : a.castSucc ≠ a.succ := (Fin.castSucc_lt_succ).ne
    refine ⟨w - u • B a, hS a w hw u (by rw [← hz.2 a]; exact hu), (hg _ _).2 ⟨?_, fun b => ?_⟩⟩
    · rw [← hz.1]
      simp only [move, Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_pi_single', Finset.mem_univ, ite_true]
      ring
    · have e1 : ∑ j, F b j * (w - u • B a) j = ∑ j, F b j * w j - u * ∑ j, F b j * B a j := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [e1, hA, ← hz.2 b]
      simp only [move, Pi.add_apply, Pi.sub_apply, Pi.single_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> omega
  have h1 := choose_le_card_of_stringClosed (r := s) (by rw [Fintype.card_fin]) hclosed (z := z0)
    (by rw [Finset.mem_biUnion]; exact ⟨v, hv, (hg _ _).2 ⟨rfl, h0⟩⟩) t.castSucc t.succ (x := x) (by rw [h0 t, hx])
  exact h1.trans hcard

/-- Check for a sequence of reflections: each entry `(i, b', f')` contains the image of the previous root and coroot under the reflection in `α_i`. -/
def wordB {r : ℕ} (M : Fin r → Fin r → ℤ) : (b f : Fin r → ℤ) → List (Fin r × List ℤ × List ℤ) → Bool
  | _, _, [] => true
  | b, f, e :: L => decide (∀ j, vec r e.2.1 j = b j - b e.1 * M e.1 j) && (decide (∀ j, vec r e.2.2 j = f j - if j = e.1 then ∑ l, f l * M e.1 l else 0) &&
      wordB M (vec r e.2.1) (vec r e.2.2) L)

/-- Closure under strings for all roots in a sequence of reflections. -/
theorem RootClosed.word {r : ℕ} {M : Fin r → Fin r → ℤ} {S : Set (Fin r → ℤ)} (hS : CartanClosed M S) (h2 : ∀ i, M i i = 2) : ∀ {b f : Fin r → ℤ}
    (L : List (Fin r × List ℤ × List ℤ)), RootClosed S b f → wordB M b f L = true → ∀ e ∈ L, RootClosed S (vec r e.2.1) (vec r e.2.2)
  | b, f, [], _, _ => fun e he => by simp at he
  | b, f, e :: L, h, hw => by
    rw [wordB, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hw
    have h1 : RootClosed S (vec r e.2.1) (vec r e.2.2) := by
      convert h.reflect hS h2 e.1 using 1
      · funext j; rw [hw.1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      · funext j; rw [hw.2.1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
    intro e' he'
    rcases List.mem_cons.1 he' with rfl | he'
    · exact h1
    · exact RootClosed.word hS h2 L h1 hw.2.2 e' he'

end Chains
end IntVector
