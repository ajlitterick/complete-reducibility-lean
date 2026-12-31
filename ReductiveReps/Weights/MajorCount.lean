/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Pi.Interval
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Choose.Sum

/-!
# The number of integer vectors majorised by a given vector

Let `S` be a finite set of integer vectors `z : ι → ℤ` which contains with `z` also the strings `z - n • (e i - e j)` for `0 ≤ n ≤ z i - z j`
(a saturated set for the roots `e i - e j` of type `A`). We bound the cardinality of `S` from below.

* `StringClosed`: the closure condition.
* `choose_le_card_of_stringClosed`: if `z ∈ S` and `z i - z j = x` then `S` has at least `C(x + r, r)` elements, where `r + 1` is the number of coordinates.
* `card_ge_of_stringClosed_three`: for three coordinates and `z = (a, c, b)` with `b ≤ c ≤ a`, the bound `C(x + 2, 2) + (a - c) * (c - b)`, where `x = a - b`
  (stated without the division by two).
* `Majorised`: majorisation of integer vectors of length `n` by a decreasing vector. `finite_majorised`, `stringClosed_majorised`: the majorised vectors form a
  finite set, closed under strings.
* `choose_le_card_majorised`: the number of integer vectors of length `r + 1` majorised by a decreasing vector `l` is at least `C(x + r, r)`, `x = l 0 - l r`.
-/

namespace IntVector

variable {ι : Type*} [DecidableEq ι]

/-- The vector `z - n • (e i - e j)`. -/
def move (z : ι → ℤ) (i j : ι) (n : ℤ) : ι → ℤ := z - Pi.single i n + Pi.single j n

theorem move_left (z : ι → ℤ) {i j : ι} (h : i ≠ j) (n : ℤ) : move z i j n i = z i - n := by simp [move, h]

theorem move_right (z : ι → ℤ) {i j : ι} (h : i ≠ j) (n : ℤ) : move z i j n j = z j + n := by simp [move, h.symm]

theorem move_other (z : ι → ℤ) {i j k : ι} (hi : k ≠ i) (hj : k ≠ j) (n : ℤ) : move z i j n k = z k := by simp [move, hi, hj]

/-- A set of integer vectors is closed under strings for the coordinates in `T` if it contains with `z` also `z - n • (e i - e j)` for `i, j ∈ T` and
`0 ≤ n ≤ z i - z j`. -/
def StringClosed (T : Finset ι) (S : Set (ι → ℤ)) : Prop :=
  ∀ z ∈ S, ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∀ n : ℤ, 0 ≤ n → n ≤ z i - z j → move z i j n ∈ S

/-- The slice of a set closed under strings, where one coordinate is fixed. -/
theorem StringClosed.slice {T : Finset ι} {S : Finset (ι → ℤ)} (hS : StringClosed T (S : Set (ι → ℤ))) (m : ι) (v : ℤ) :
    StringClosed (T.erase m) ((S.filter fun z => z m = v : Finset (ι → ℤ)) : Set (ι → ℤ)) := by
  intro z hz i hi j hj hij n h0 hn
  rw [Finset.mem_coe, Finset.mem_filter] at hz ⊢
  rw [Finset.mem_erase] at hi hj
  exact ⟨hS z hz.1 i hi.2 j hj.2 hij n h0 hn, by rw [move_other z hi.1.symm hj.1.symm]; exact hz.2⟩

omit [DecidableEq ι] in
/-- The sum over the slices: for `s, t : ℕ` and any lower bounds `f` for the slices at the values `c + u`, `u ≤ s`, and `c - 1 - u`, `u < t`. -/
theorem sum_slices_le (S : Finset (ι → ℤ)) (m : ι) (c : ℤ) (s t : ℕ) (f g : ℕ → ℕ) (hf : ∀ u ≤ s, f u ≤ (S.filter fun z => z m = c + u).card)
    (hg : ∀ u < t, g u ≤ (S.filter fun z => z m = c - 1 - u).card) :
    ∑ u ∈ Finset.range (s + 1), f u + ∑ u ∈ Finset.range t, g u ≤ S.card := by
  classical
  have h1 : ∑ u ∈ Finset.range (s + 1), f u ≤ (S.filter fun z => c ≤ z m).card := by
    refine (Finset.sum_le_sum fun u hu => hf u (by simpa [Nat.lt_succ_iff] using hu)).trans ?_
    rw [← Finset.card_biUnion]
    · refine Finset.card_le_card fun z hz => ?_
      simp only [Finset.mem_biUnion, Finset.mem_filter] at hz ⊢
      obtain ⟨u, -, hz, h⟩ := hz
      exact ⟨hz, by omega⟩
    · intro a _ b _ hab
      exact Finset.disjoint_filter.2 fun z _ h1 h2 => hab (by omega)
  have h2 : ∑ u ∈ Finset.range t, g u ≤ (S.filter fun z => ¬ c ≤ z m).card := by
    refine (Finset.sum_le_sum fun u hu => hg u (by simpa using hu)).trans ?_
    rw [← Finset.card_biUnion]
    · refine Finset.card_le_card fun z hz => ?_
      simp only [Finset.mem_biUnion, Finset.mem_filter] at hz ⊢
      obtain ⟨u, -, hz, h⟩ := hz
      exact ⟨hz, by omega⟩
    · intro a _ b _ hab
      exact Finset.disjoint_filter.2 fun z _ h1 h2 => hab (by omega)
  have h3 := S.card_filter_add_card_filter_not (fun z => c ≤ z m)
  omega

/-- The slices of a set closed under strings through a vector `z` with `z j ≤ z m ≤ z i`. At the value `z m + u` there is a vector with `i`-th coordinate
`z i - u`, and at the value `z m - u` a vector with `j`-th coordinate `z j + u`. -/
theorem StringClosed.exists_slice {T : Finset ι} {S : Set (ι → ℤ)} (hS : StringClosed T S) {z : ι → ℤ} (hz : z ∈ S) {i j m : ι} (hi : i ∈ T)
    (hj : j ∈ T) (hm : m ∈ T) (him : i ≠ m) (hjm : j ≠ m) (hij : i ≠ j) :
    (∀ u : ℕ, (u : ℤ) ≤ z i - z m → ∃ y ∈ S, y m = z m + u ∧ y i - y j = z i - z j - u) ∧
      ∀ u : ℕ, (u : ℤ) ≤ z m - z j → ∃ y ∈ S, y m = z m - u ∧ y i - y j = z i - z j - u := by
  refine ⟨fun u hu => ⟨move z i m u, hS z hz i hi m hm him u (by positivity) hu, move_right z him u, ?_⟩,
    fun u hu => ⟨move z m j u, hS z hz m hm j hj hjm.symm u (by positivity) hu, move_left z hjm.symm u, ?_⟩⟩
  · rw [move_left z him, move_other z hij.symm hjm]; ring
  · rw [move_right z hjm.symm, move_other z him hij]; ring

theorem choose_le_card_aux (r : ℕ) : ∀ (T : Finset ι) (S : Finset (ι → ℤ)), T.card = r + 1 → StringClosed T (S : Set (ι → ℤ)) → ∀ z ∈ S, ∀ i ∈ T, ∀ j ∈ T,
    ∀ x : ℕ, z i - z j = x → (x + r).choose r ≤ S.card := by
  classical
  induction r with
  | zero =>
    intro T S hT _ z hz i hi j hj x hx
    simpa using Finset.card_pos.2 ⟨z, hz⟩
  | succ r ih =>
    intro T S hT hS z hz i₀ hi₀ j₀ hj₀ x₀ hx₀
    obtain ⟨i, hi, hmax⟩ := T.exists_max_image z ⟨i₀, hi₀⟩
    obtain ⟨j, hj, hmin⟩ := T.exists_min_image z ⟨i₀, hi₀⟩
    have hzij := hmax j hj
    obtain ⟨x, hx⟩ : ∃ x : ℕ, z i - z j = x := ⟨(z i - z j).toNat, by omega⟩
    have hle : x₀ ≤ x := by
      have := hmax i₀ hi₀
      have := hmin j₀ hj₀
      omega
    refine (Nat.choose_le_choose _ (by omega : x₀ + (r + 1) ≤ x + (r + 1))).trans ?_
    by_cases hij : i = j
    · subst hij
      obtain rfl : x = 0 := by omega
      simpa using Finset.card_pos.2 ⟨z, hz⟩
    rcases r with _ | r
    · -- two coordinates
      have h1 : ∀ u ∈ Finset.range (x + 1), move z i j u ∈ S := fun u hu => hS z hz i hi j hj hij u (by positivity) (by
        rw [Finset.mem_range] at hu; omega)
      have h2 : ((Finset.range (x + 1)).image fun u : ℕ => move z i j u).card = x + 1 := by
        rw [Finset.card_image_of_injective, Finset.card_range]
        intro a b hab
        have := congrFun hab i
        simp only [move_left z hij] at this
        omega
      have h3 := Finset.card_le_card (Finset.image_subset_iff.2 h1)
      rw [h2] at h3
      simpa using h3
    -- a third coordinate
    obtain ⟨m, hm⟩ : ((T.erase i).erase j).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hij, hj⟩), Finset.card_erase_of_mem hi]; omega
    simp only [Finset.mem_erase] at hm
    obtain ⟨hmj, hmi, hm⟩ := hm
    have h1 := hmax m hm
    have h2 := hmin m hm
    obtain ⟨s, hs⟩ : ∃ s : ℕ, z i - z m = s := ⟨(z i - z m).toNat, by omega⟩
    obtain ⟨t, ht⟩ : ∃ t : ℕ, z m - z j = t := ⟨(z m - z j).toNat, by omega⟩
    have hst : x = s + t := by omega
    have hc : (T.erase m).card = r + 1 + 1 := by rw [Finset.card_erase_of_mem hm]; omega
    have hi' : i ∈ T.erase m := Finset.mem_erase.2 ⟨hmi.symm, hi⟩
    have hj' : j ∈ T.erase m := Finset.mem_erase.2 ⟨hmj.symm, hj⟩
    obtain ⟨e1, e2⟩ := hS.exists_slice hz hi hj hm hmi.symm hmj.symm hij
    have key := sum_slices_le S m (z m) s t (fun u => (x - u + (r + 1)).choose (r + 1)) (fun u => (x - (u + 1) + (r + 1)).choose (r + 1))
      (fun u hu => by
        obtain ⟨y, hy, h1, h2⟩ := e1 u (by omega)
        exact ih (T.erase m) _ hc (hS.slice m _) y (Finset.mem_filter.2 ⟨hy, h1⟩) i hi' j hj' (x - u) (by omega))
      (fun u hu => by
        obtain ⟨y, hy, h1, h2⟩ := e2 (u + 1) (by push_cast; omega)
        exact ih (T.erase m) _ hc (hS.slice m _) y (Finset.mem_filter.2 ⟨hy, by push_cast at h1; omega⟩) i hi' j hj' (x - (u + 1)) (by push_cast at h2; omega))
    refine le_trans ?_ key
    have h3 : (x + (r + 1 + 1)).choose (r + 1 + 1) = ∑ u ∈ Finset.range (x + 1), (x - u + (r + 1)).choose (r + 1) := by
      rw [show x + (r + 1 + 1) = x + (r + 1) + 1 by ring, ← Nat.sum_range_add_choose, ← Finset.sum_range_reflect]
      exact Finset.sum_congr rfl fun u _ => by rw [show x + 1 - 1 - u = x - u by omega]
    rw [h3, hst, show s + t + 1 = s + 1 + t by ring, Finset.sum_range_add]
    refine Nat.add_le_add_left (Finset.sum_le_sum fun u hu => Nat.choose_le_choose _ ?_) _
    rw [Finset.mem_range] at hu
    omega

/-- Let `S` be a finite set of integer vectors with `r + 1` coordinates, closed under strings. If `S` contains a vector `z` with `z i - z j = x` then `S` has
at least `C(x + r, r)` elements. -/
theorem choose_le_card_of_stringClosed [Fintype ι] {r : ℕ} (hr : Fintype.card ι = r + 1) {S : Finset (ι → ℤ)}
    (hS : StringClosed Finset.univ (S : Set (ι → ℤ))) {z : ι → ℤ} (hz : z ∈ S) (i j : ι) {x : ℕ} (hx : z i - z j = x) : (x + r).choose r ≤ S.card :=
  choose_le_card_aux r Finset.univ S hr hS z hz i (Finset.mem_univ i) j (Finset.mem_univ j) x hx

omit [DecidableEq ι] in
theorem sum_row (x : ℕ) : ∀ n ≤ x + 1, ((∑ u ∈ Finset.range n, (x - u + 1) : ℕ) : ℤ) * 2 = n * (2 * x + 3 - n)
  | 0, _ => by simp
  | n + 1, h => by
    have ih := sum_row x n (by omega)
    obtain ⟨d, rfl⟩ : ∃ d, x = n + d := ⟨x - n, by omega⟩
    rw [Finset.sum_range_succ, show n + d - n + 1 = d + 1 by omega, Nat.cast_add, add_mul, ih]
    push_cast
    ring

/-- The bound for three coordinates: a finite set closed under strings which contains a vector with coordinates `a, c, b` with `a - c = s ≥ 0` and
`c - b = t ≥ 0` has at least `C(s + t + 2, 2) + s * t` elements. (This is the exact number for the least such set.) -/
theorem card_ge_of_stringClosed_three [Fintype ι] (hr : Fintype.card ι = 3) {S : Finset (ι → ℤ)} (hS : StringClosed Finset.univ (S : Set (ι → ℤ)))
    {z : ι → ℤ} (hz : z ∈ S) {i m j : ι} (him : i ≠ m) (hmj : m ≠ j) (hij : i ≠ j) {s t : ℕ} (hs : z i - z m = s) (ht : z m - z j = t) :
    (s + t + 1) * (s + t + 2) + 2 * (s * t) ≤ 2 * S.card := by
  have hc : (Finset.univ.erase m).card = 1 + 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ, hr]
  have hi' : i ∈ Finset.univ.erase m := Finset.mem_erase.2 ⟨him, Finset.mem_univ i⟩
  have hj' : j ∈ Finset.univ.erase m := Finset.mem_erase.2 ⟨hmj.symm, Finset.mem_univ j⟩
  obtain ⟨e1, e2⟩ := hS.exists_slice hz (Finset.mem_univ i) (Finset.mem_univ j) (Finset.mem_univ m) him hmj.symm hij
  have key := sum_slices_le S m (z m) s t (fun u => s + t - u + 1) (fun u => s + t - (u + 1) + 1)
    (fun u hu => by
      obtain ⟨y, hy, h1, h2⟩ := e1 u (by omega)
      simpa using choose_le_card_aux 1 _ _ hc (hS.slice m _) y (Finset.mem_filter.2 ⟨hy, h1⟩) i hi' j hj' (s + t - u) (by omega))
    (fun u hu => by
      obtain ⟨y, hy, h1, h2⟩ := e2 (u + 1) (by push_cast; omega)
      simpa using choose_le_card_aux 1 _ _ hc (hS.slice m _) y (Finset.mem_filter.2 ⟨hy, by push_cast at h1; omega⟩) i hi' j hj' (s + t - (u + 1))
        (by push_cast at h2; omega))
  have h1 := sum_row (s + t) (s + 1) (by omega)
  have h2 := sum_row (s + t) (t + 1) (by omega)
  rw [Finset.sum_range_succ'] at h2
  zify at key ⊢
  push_cast at h1 h2 key ⊢
  simp only [Nat.sub_zero] at h2
  push_cast at h2
  nlinarith

section Majorised

variable {n : ℕ}

/-- The integer vector `z` is majorised by `l` (for a decreasing vector `l`): the sums of all coordinates agree, and the sum of any `k` coordinates of `z` is at
most the sum of the first `k` coordinates of `l`. For type `A` these are the weights below the dominant weight `l`, and all their conjugates. -/
def Majorised (z l : Fin n → ℤ) : Prop :=
  ∑ i, z i = ∑ i, l i ∧ ∀ s : Finset (Fin n), ∑ i ∈ s, z i ≤ ∑ i with i.val < s.card, l i

/-- A decreasing vector is majorised by itself. -/
theorem majorised_self {l : Fin n → ℤ} (hl : Antitone l) : Majorised l l := by
  classical
  refine ⟨rfl, fun s => ?_⟩
  set I : Finset (Fin n) := Finset.univ.filter fun i => i.val < s.card with hI
  have hsn : s.card ≤ n := by simpa using s.card_le_univ
  have hIc : I.card = s.card := by
    rw [hI, Fin.card_filter_val_lt, min_eq_right hsn]
  rcases hsn.eq_or_lt with h | h
  · have h1 : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using h)
    have h2 : I = Finset.univ := Finset.eq_univ_of_card I (by rw [hIc]; simpa using h)
    rw [h1, h2]
  · set c := l ⟨s.card, h⟩
    have h1 : ∑ i ∈ s, (l i - c) ≤ ∑ i ∈ s ∩ I, (l i - c) := by
      rw [← Finset.sum_inter_add_sum_sdiff s I]
      refine add_le_of_nonpos_right (Finset.sum_nonpos fun i hi => sub_nonpos.2 (hl ?_))
      rw [Finset.mem_sdiff, hI, Finset.mem_filter] at hi
      rw [Fin.le_def]
      have := hi.2
      simp only [Finset.mem_univ, true_and, not_lt] at this
      exact this
    have h2 : ∑ i ∈ s ∩ I, (l i - c) ≤ ∑ i ∈ I, (l i - c) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun i hi _ => sub_nonneg.2 (hl ?_)
      rw [hI, Finset.mem_filter] at hi
      exact Fin.le_def.2 hi.2.le
    have h3 := h1.trans h2
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const, hIc] at h3
    linarith

theorem finite_majorised (l : Fin n → ℤ) : {z | Majorised z l}.Finite := by
  classical
  set F : ℕ → ℤ := fun k => ∑ i with i.val < k, l i
  refine (Set.finite_Icc (fun _ => ∑ i, l i - F (n - 1)) (fun _ => F 1)).subset fun z hz => ⟨fun i => ?_, fun i => ?_⟩
  · have h1 := hz.2 (Finset.univ.erase i)
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at h1
    have h2 := Finset.add_sum_erase Finset.univ z (Finset.mem_univ i)
    have h3 := hz.1
    change ∑ i, l i - F (n - 1) ≤ z i
    change _ ≤ F (n - 1) at h1
    linarith
  · simpa [F] using hz.2 {i}

theorem stringClosed_majorised (l : Fin n → ℤ) : StringClosed Finset.univ {z | Majorised z l} := by
  classical
  intro z hz i _ j _ hij u h0 hu
  have hsum : ∀ s : Finset (Fin n), ∑ k ∈ s, move z i j u k = ∑ k ∈ s, z k - (if i ∈ s then u else 0) + if j ∈ s then u else 0 := fun s => by
    simp only [move, Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_pi_single']
  refine ⟨by rw [hsum]; simpa using hz.1, fun s => ?_⟩
  rw [hsum]
  by_cases hj : j ∈ s
  · by_cases hi : i ∈ s
    · simpa [hi, hj] using hz.2 s
    · have h1 := hz.2 (insert i (s.erase j))
      have hi' : i ∉ s.erase j := fun h => hi (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem hi', Finset.card_erase_add_one hj, Finset.sum_insert hi'] at h1
      have h2 := Finset.add_sum_erase s z hj
      simp only [hi, hj, ite_true, ite_false]
      linarith
  · have := hz.2 s
    simp only [hj, ite_false]
    split_ifs <;> linarith

/-- The number of integer vectors of length `r + 1` which are majorised by a decreasing vector `l` is at least `C(x + r, r)`, where `x = l 0 - l r`. -/
theorem choose_le_card_majorised {r : ℕ} {l : Fin (r + 1) → ℤ} (hl : Antitone l) {x : ℕ} (hx : l 0 - l (Fin.last r) = x) :
    (x + r).choose r ≤ {z | Majorised z l}.ncard := by
  classical
  have hf := finite_majorised l
  rw [Set.ncard_eq_toFinset_card _ hf]
  exact choose_le_card_of_stringClosed (by simp) (by rw [hf.coe_toFinset]; exact stringClosed_majorised l) (hf.mem_toFinset.2 (majorised_self hl)) 0
    (Fin.last r) hx

end Majorised

end IntVector
