/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.SmallModules.Linkage

/-!
# Linked weights of type `B`, `C`, `D`: counting

Let `S` be a finite set of integer vectors `z : ι → ℤ`. We think of `z` as `2 μ` for a weight `μ` in the usual coordinates, so that the spin weights are
included. Let `T` be a set of `n + 3` coordinates. We assume only that `S` is saturated for the roots `± e i ± e j`, `i, j ∈ T`; this holds for the
saturated sets of weights of type `B`, `C` and `D`.

* `DClosed`: the closure condition; `DClosed.put_mem`: the vectors obtained from `z ∈ S` by strings for one pair of coordinates.
* `DClosed.card_three`: the bound for three coordinates.
* `DClosed.card_even_one`, `DClosed.card_even`, `DClosed.card_two_ne`, `DClosed.card_odd_linear`: linear bounds for `|S|` in any rank, by induction on `n`: a coordinate is fixed, and
  the slices are counted.

In the second part we consider weights of the root systems `D_r`, `B_r`, `C_r`, `r = n + 3`, multiplied by two. The type is given by `e = 0, 1, 2`, so that
`2 ρ = (2 (r - 1) + e, …, 2 + e, e)` (`rhoBCD`).

* `DominantBCD`: twice a dominant weight. `LinkedPair p e W Z`: the properties of twice two weights `μ ≠ lam`, where `L(μ)` is a composition factor of a highest weight
  module of weight `lam`, which are used: the difference is in the root lattice, the Casimir operator, and `p < 2 (lam 0 + ρ 0)`.
  `LinkedPair.of_linkage`: they follow from `LinkageBCD`.
* `LinkedPair.two_mul_le`: let `lam` and `μ ≠ lam` be linked weights, `p` an odd prime. Two finite saturated sets which contain `lam` and `μ` have together at least `2 p`
  elements. The proof uses the inequality `p < 2 (lam 0 + ρ 0)`, and the Casimir operator for `lam = e₁` in type `B_r` and for two weights in type `C₃`.
-/

namespace IntVector

/-! ### Counting the fibres of a coordinate -/

/-- A lower bound for the number of elements of a set from lower bounds for some of its fibres. -/
theorem sum_le_card_of_fibres {α κ : Type*} (S : Finset α) (φ : α → ℤ) (I : Finset κ) (v : κ → ℤ) (hv : Set.InjOn v I) (f : κ → ℕ)
    (hf : ∀ i ∈ I, f i ≤ (S.filter fun z => φ z = v i).card) : ∑ i ∈ I, f i ≤ S.card := by
  classical
  refine (Finset.sum_le_sum hf).trans ?_
  rw [← Finset.card_biUnion]
  · refine Finset.card_le_card fun z hz => ?_
    simp only [Finset.mem_biUnion, Finset.mem_filter] at hz
    exact hz.choose_spec.2.1
  · intro a ha b hb hab
    exact Finset.disjoint_filter.2 fun z _ h1 h2 => hab (hv ha hb (h1.symm.trans h2))

variable {ι : Type*} [DecidableEq ι]

/-- A set of integer vectors `z = 2 μ` is saturated for the roots `± e i ± e j`, `i, j ∈ T`: it contains with `μ` the vectors `μ - n β`, for `n` between `0` and
`⟨μ, β^∨⟩`. -/
structure DClosed (T : Finset ι) (S : Set (ι → ℤ)) : Prop where
  sub : ∀ z ∈ S, ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∀ n : ℤ, 0 ≤ n → 2 * n ≤ z i - z j → z - Pi.single i (2 * n) + Pi.single j (2 * n) ∈ S
  add : ∀ z ∈ S, ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∀ n : ℤ, (0 ≤ n ∧ 2 * n ≤ z i + z j) ∨ (n ≤ 0 ∧ z i + z j ≤ 2 * n) →
    z - Pi.single i (2 * n) - Pi.single j (2 * n) ∈ S

/-- The vector `z` with the entries at `i` and `j` replaced by `a` and `b`. -/
def put (z : ι → ℤ) (i j : ι) (a b : ℤ) : ι → ℤ := fun l => if l = i then a else if l = j then b else z l

theorem put_left (z : ι → ℤ) (i j : ι) (a b : ℤ) : put z i j a b i = a := by simp [put]

theorem put_right (z : ι → ℤ) {i j : ι} (h : i ≠ j) (a b : ℤ) : put z i j a b j = b := by simp [put, h.symm]

theorem put_other (z : ι → ℤ) {i j l : ι} (hi : l ≠ i) (hj : l ≠ j) (a b : ℤ) : put z i j a b l = z l := by simp [put, hi, hj]

namespace DClosed

variable {T : Finset ι}

/-- The strings for the roots `± e i ± e j`: the sum and the difference of the entries can be changed independently. -/
theorem put_mem {S : Set (ι → ℤ)} (hS : DClosed T S) {z : ι → ℤ} (hz : z ∈ S) {i j : ι} (hi : i ∈ T) (hj : j ∈ T) (hij : i ≠ j) {a b : ℤ}
    (h1 : 4 ∣ (z i - z j) - (a - b)) (h2 : 4 ∣ (z i + z j) - (a + b)) (h3 : |a - b| ≤ |z i - z j|) (h4 : |a + b| ≤ |z i + z j|) : put z i j a b ∈ S := by
  obtain ⟨c, hc⟩ := h1
  obtain ⟨d, hd⟩ := h2
  have key : ∃ y ∈ S, y i = z i - 2 * c ∧ y j = z j + 2 * c ∧ ∀ l, l ≠ i → l ≠ j → y l = z l := by
    rcases lt_trichotomy 0 c with h0 | h0 | h0
    · refine ⟨_, hS.sub z hz i hi j hj hij c h0.le ?_, by simp [hij], by simp [hij.symm], fun l hl hl' => by simp [hl, hl']⟩
      rcases abs_cases (a - b) with h | h <;> rcases abs_cases (z i - z j) with h' | h' <;> omega
    · exact ⟨z, hz, by omega, by omega, fun _ _ _ => rfl⟩
    · refine ⟨_, hS.sub z hz j hj i hi hij.symm (-c) (by omega) ?_, by simp [hij]; ring, by simp [hij.symm], fun l hl hl' => by simp [hl, hl']⟩
      rcases abs_cases (a - b) with h | h <;> rcases abs_cases (z i - z j) with h' | h' <;> omega
  obtain ⟨y, hy, y1, y2, y3⟩ := key
  have h5 := hS.add y hy i hi j hj hij d (by
    rw [y1, y2]
    rcases abs_cases (a + b) with h | h <;> rcases abs_cases (z i + z j) with h' | h' <;> omega)
  convert h5 using 1
  funext l
  by_cases hl : l = i
  · subst hl; simp [put, hij, y1]; omega
  by_cases hl' : l = j
  · subst hl'; simp [put, hij.symm, y2]; omega
  simp [put, hl, hl', y3 l hl hl']

/-- The slice, where one coordinate is fixed. -/
theorem slice {S : Finset (ι → ℤ)} (hS : DClosed T (S : Set (ι → ℤ))) (m : ι) (v : ℤ) :
    DClosed (T.erase m) ((S.filter fun z => z m = v : Finset (ι → ℤ)) : Set (ι → ℤ)) := by
  constructor
  · intro z hz i hi j hj hij n h0 hn
    rw [Finset.mem_coe, Finset.mem_filter] at hz ⊢
    rw [Finset.mem_erase] at hi hj
    exact ⟨hS.sub z hz.1 i hi.2 j hj.2 hij n h0 hn, by simpa [hi.1.symm, hj.1.symm] using hz.2⟩
  · intro z hz i hi j hj hij n hn
    rw [Finset.mem_coe, Finset.mem_filter] at hz ⊢
    rw [Finset.mem_erase] at hi hj
    exact ⟨hS.add z hz.1 i hi.2 j hj.2 hij n hn, by simpa [hi.1.symm, hj.1.symm] using hz.2⟩

/-- Two coordinates: the vectors obtained by strings for `± e i ± e j`. -/
theorem card_pair {S : Finset (ι → ℤ)} (hS : DClosed T (S : Set (ι → ℤ))) {z : ι → ℤ} (hz : z ∈ S) {i j m : ι} (hi : i ∈ T) (hj : j ∈ T) (hij : i ≠ j)
    (hmi : m ≠ i) (hmj : m ≠ j) {P Q : ℕ} (hP : z i - z j = 2 * P) (hQ : z i + z j = 2 * Q) {v : ℤ} (hv : z m = v) :
    (P + 1) * (Q + 1) ≤ (S.filter fun y => y m = v).card := by
  classical
  let f : ℕ × ℕ → ι → ℤ := fun x => put z i j (P + Q - 2 * x.1 - 2 * x.2) (Q - P + 2 * x.1 - 2 * x.2)
  have h1 : ((Finset.range (P + 1) ×ˢ Finset.range (Q + 1)).image f).card = (P + 1) * (Q + 1) := by
    rw [Finset.card_image_of_injective, Finset.card_product, Finset.card_range, Finset.card_range]
    intro x y hxy
    have h2 := congrFun hxy i
    have h3 := congrFun hxy j
    simp only [f, put_left, put_right z hij] at h2 h3
    ext <;> omega
  rw [← h1]
  refine Finset.card_le_card (Finset.image_subset_iff.2 fun x hx => ?_)
  simp only [Finset.mem_product, Finset.mem_range] at hx
  refine Finset.mem_filter.2 ⟨hS.put_mem hz hi hj hij (by omega) (by omega) ?_ ?_, by simp only [f]; rw [put_other z hmi hmj, hv]⟩
  · rw [hP, abs_of_nonneg (show (0 : ℤ) ≤ 2 * P by positivity), abs_le]; omega
  · rw [hQ, abs_of_nonneg (show (0 : ℤ) ≤ 2 * Q by positivity), abs_le]; omega

theorem sum_mul_range (x y : ℤ) (n : ℕ) :
    6 * ∑ u ∈ Finset.range n, (x + u) * (y - u) = n * (6 * x * y + 3 * (n - 1) * (y - x) - (n - 1) * (2 * n - 1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem sum_mul_range' (x y : ℤ) (n : ℕ) :
    6 * ∑ u ∈ Finset.range n, (x + u) * (y + u) = n * (6 * x * y + 3 * (n - 1) * (y + x) + (n - 1) * (2 * n - 1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

/-- Three coordinates `z i ≥ z k ≥ |z j|`, with `z i - z k = 2 w`, `z k - z j = 2 p`, `z k + z j = 2 q`. -/
theorem card_three_aux {S : Finset (ι → ℤ)} (hS : DClosed T (S : Set (ι → ℤ))) {z : ι → ℤ} (hz : z ∈ S) {i k j : ι} (hi : i ∈ T) (hk : k ∈ T) (hj : j ∈ T)
    (hik : i ≠ k) (hij : i ≠ j) (hkj : k ≠ j) {p q w : ℕ} (h1 : z i = 2 * w + p + q) (h2 : z k = p + q) (h3 : z j = q - p) :
    (p ^ 3 + 3 * p ^ 2 * q + 6 * p ^ 2 * w + 6 * p ^ 2 + 3 * p * q ^ 2 + 24 * p * q * w + 18 * p * q + 12 * p * w ^ 2 + 24 * p * w + 11 * p + q ^ 3
      + 6 * q ^ 2 * w + 6 * q ^ 2 + 12 * q * w ^ 2 + 24 * q * w + 11 * q + 4 * w ^ 3 + 12 * w ^ 2 + 14 * w + 6 : ℤ) ≤ 6 * S.card := by
  have a1 : ∀ x : ℕ, |(2 * x : ℤ)| = 2 * x := fun x => abs_of_nonneg (by positivity)
  have key := sum_le_card_of_fibres S (fun y => y j)
    (((Finset.range (p + 1)).disjSum (Finset.range q)).disjSum ((Finset.range w).disjSum (Finset.range w)))
    (Sum.elim (Sum.elim (fun u : ℕ => (q - p + 2 * u : ℤ)) (fun u : ℕ => (q - p - 2 * (u + 1) : ℤ)))
      (Sum.elim (fun u : ℕ => (p + q + 2 * (w - u) : ℤ)) (fun u : ℕ => (-(p + q) - 2 * (w - u) : ℤ))))
    (by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_disjSum, Finset.mem_range] at ha hb
      rcases ha with ⟨a, ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩, rfl⟩ | ⟨a, ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩, rfl⟩ <;>
      rcases hb with ⟨b, ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩, rfl⟩ | ⟨b, ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩, rfl⟩ <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at hab <;> (congr 2; omega))
    (Sum.elim (Sum.elim (fun u : ℕ => (w + u + 1) * (w + (p - u) + q + 1)) (fun u : ℕ => (w + u + 1 + 1) * (w + p + (q - (u + 1)) + 1)))
      (Sum.elim (fun u : ℕ => (p + u + 1) * (q + u + 1)) (fun u : ℕ => (q + u + 1) * (p + u + 1))))
    (by
      intro a ha
      simp only [Finset.mem_disjSum, Finset.mem_range] at ha
      rcases ha with ⟨u, ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩, rfl⟩ | ⟨u, ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩, rfl⟩ <;> simp only [Sum.elim_inl, Sum.elim_inr]
      · have m1 : put z k j (p + q - 2 * u) (q - p + 2 * u) ∈ S := hS.put_mem hz hk hj hkj (by omega) (by omega)
          (by rw [h2, h3, abs_le, abs_of_nonneg] <;> omega) (by rw [h2, h3, abs_le, abs_of_nonneg] <;> omega)
        refine hS.card_pair m1 hi hk hik hij.symm hkj.symm ?_ ?_ (put_right z hkj _ _) <;> rw [put_left, put_other z hik hij, h1] <;> omega
      · have m1 : put z k j (p + q - 2 * (u + 1)) (q - p - 2 * (u + 1)) ∈ S := hS.put_mem hz hk hj hkj (by omega) (by omega)
          (by rw [h2, h3, abs_le, abs_of_nonneg] <;> omega) (by rw [h2, h3, abs_le, abs_of_nonneg] <;> omega)
        refine hS.card_pair m1 hi hk hik hij.symm hkj.symm ?_ ?_ (put_right z hkj _ _) <;> rw [put_left, put_other z hik hij, h1] <;> omega
      · have m1 : put z k j (q - p) (p + q) ∈ S := hS.put_mem hz hk hj hkj (by omega) (by omega)
          (by rw [h2, h3, abs_le, abs_of_nonneg] <;> omega) (by rw [h2, h3, abs_le, abs_of_nonneg] <;> omega)
        have e1 : put z k j (q - p) (p + q) i = 2 * w + p + q := by rw [put_other z hik hij, h1]
        have e2 : put z k j (q - p) (p + q) j = p + q := put_right z hkj _ _
        have m2 := hS.put_mem m1 hi hj hij (a := p + q + 2 * u) (b := p + q + 2 * (w - u)) (by omega) (by omega)
          (by rw [e1, e2, abs_le, abs_of_nonneg] <;> omega) (by rw [e1, e2, abs_le, abs_of_nonneg] <;> omega)
        refine hS.card_pair m2 hi hk hik hij.symm hkj.symm ?_ ?_ (put_right _ hij _ _) <;> rw [put_left, put_other _ hik.symm hkj, put_left] <;> omega
      · have m1 : put z k j (p - q) (-(p + q)) ∈ S := hS.put_mem hz hk hj hkj (by omega) (by omega)
          (by rw [h2, h3, abs_le, abs_of_nonneg] <;> omega) (by rw [h2, h3, abs_le, abs_of_nonneg] <;> omega)
        have e1 : put z k j (p - q) (-(p + q)) i = 2 * w + p + q := by rw [put_other z hik hij, h1]
        have e2 : put z k j (p - q) (-(p + q)) j = -(p + q) := put_right z hkj _ _
        have m2 := hS.put_mem m1 hi hj hij (a := p + q + 2 * u) (b := -(p + q) - 2 * (w - u)) (by omega) (by omega)
          (by rw [e1, e2, abs_le, abs_of_nonneg] <;> omega) (by rw [e1, e2, abs_le, abs_of_nonneg] <;> omega)
        refine hS.card_pair m2 hi hk hik hij.symm hkj.symm ?_ ?_ (put_right _ hij _ _) <;> rw [put_left, put_other _ hik.symm hkj, put_left] <;> omega)
  simp only [Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr] at key
  zify at key
  have s1 := sum_mul_range (w + 1) (w + p + q + 1) (p + 1)
  have s2 := sum_mul_range (w + 2) (w + p + q) q
  have s3 := sum_mul_range' (p + 1) (q + 1) w
  have e1 : ∑ u ∈ Finset.range (p + 1), ((w + u + 1 : ℕ) * (w + (p - u) + q + 1 : ℕ) : ℤ)
      = ∑ u ∈ Finset.range (p + 1), (w + 1 + u : ℤ) * (w + p + q + 1 - u) := Finset.sum_congr rfl fun u hu => by
    rw [Finset.mem_range] at hu; rw [show ((w + (p - u) + q + 1 : ℕ) : ℤ) = w + p + q + 1 - u by omega]; push_cast; ring
  have e2 : ∑ u ∈ Finset.range q, ((w + u + 1 + 1 : ℕ) * (w + p + (q - (u + 1)) + 1 : ℕ) : ℤ)
      = ∑ u ∈ Finset.range q, (w + 2 + u : ℤ) * (w + p + q - u) := Finset.sum_congr rfl fun u hu => by
    rw [Finset.mem_range] at hu; rw [show ((w + p + (q - (u + 1)) + 1 : ℕ) : ℤ) = w + p + q - u by omega]; push_cast; ring
  have e3 : ∑ u ∈ Finset.range w, ((p + u + 1 : ℕ) * (q + u + 1 : ℕ) : ℤ) = ∑ u ∈ Finset.range w, (p + 1 + u : ℤ) * (q + 1 + u) :=
    Finset.sum_congr rfl fun u _ => by push_cast; ring
  have e4 : ∑ u ∈ Finset.range w, ((q + u + 1 : ℕ) * (p + u + 1 : ℕ) : ℤ) = ∑ u ∈ Finset.range w, (p + 1 + u : ℤ) * (q + 1 + u) :=
    Finset.sum_congr rfl fun u _ => by push_cast; ring
  push_cast at key e1 e2 e3 e4 s1 s2 s3
  rw [e1, e2, e3, e4] at key
  linarith

/-- Three coordinates with entries of the same parity. Let `|z i|` be the largest absolute value. Up to signs and order the vector is as in `card_three_aux`. -/
theorem card_three {S : Finset (ι → ℤ)} (hS : DClosed T (S : Set (ι → ℤ))) (hT : T.card = 3) {z : ι → ℤ} (hz : z ∈ S)
    (hpar : ∀ i ∈ T, ∀ j ∈ T, 2 ∣ z i - z j) {i : ι} (hi : i ∈ T) (hmax : ∀ l ∈ T, |z l| ≤ |z i|) :
    ∃ p q w : ℕ, |z i| = 2 * w + p + q ∧ ((∃ l ∈ T, l ≠ i ∧ z l ≠ 0) → 1 ≤ p + q) ∧
      (p ^ 3 + 3 * p ^ 2 * q + 6 * p ^ 2 * w + 6 * p ^ 2 + 3 * p * q ^ 2 + 24 * p * q * w + 18 * p * q + 12 * p * w ^ 2 + 24 * p * w + 11 * p + q ^ 3
      + 6 * q ^ 2 * w + 6 * q ^ 2 + 12 * q * w ^ 2 + 24 * q * w + 11 * q + 4 * w ^ 3 + 12 * w ^ 2 + 14 * w + 6 : ℤ) ≤ 6 * S.card := by
  obtain ⟨k, j, hkj, hT'⟩ := Finset.card_eq_two.1 (by rw [Finset.card_erase_of_mem hi, hT] : (T.erase i).card = 2)
  wlog hle : |z j| ≤ |z k| generalizing k j
  · exact this j k hkj.symm (by rw [hT', Finset.pair_comm]) (le_of_not_ge hle)
  have hk := Finset.mem_erase.1 (hT' ▸ Finset.mem_insert_self k {j} : k ∈ T.erase i)
  have hj := Finset.mem_erase.1 (hT' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j) : j ∈ T.erase i)
  have p1 := hpar i hi k hk.2
  have p2 := hpar i hi j hj.2
  have p3 := hpar k hk.2 j hj.2
  have m1 := hmax k hk.2
  -- normalise the signs
  obtain ⟨y, hy, y1, y2, y3⟩ : ∃ y ∈ S, y i = |z i| ∧ y k = z k ∧ |y j| = |z j| := by
    rcases abs_cases (z i) with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact ⟨z, hz, h.symm, rfl, rfl⟩
    · refine ⟨put z i j (-z i) (-z j), hS.put_mem hz hi hj.2 hj.1.symm (by omega) (by omega) ?_ ?_, by rw [put_left, h], put_other z hk.1 hkj _ _,
        by rw [put_right z hj.1.symm, abs_neg]⟩
      · rw [show -z i - -z j = -(z i - z j) by ring, abs_neg]
      · rw [show -z i + -z j = -(z i + z j) by ring, abs_neg]
  obtain ⟨x, hx, x1, x2, x3⟩ : ∃ x ∈ S, x i = |z i| ∧ x k = |z k| ∧ |x j| = |z j| := by
    rcases abs_cases (z k) with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact ⟨y, hy, y1, by rw [y2, h], y3⟩
    · have : 2 ∣ y k - y j := by rcases abs_cases (y j) with h1 | h1 <;> rcases abs_cases (z j) with h2 | h2 <;> omega
      refine ⟨put y k j (-y k) (-y j), hS.put_mem hy hk.2 hj.2 hkj (by omega) (by omega) ?_ ?_, by rw [put_other y hk.1.symm hj.1.symm, y1],
        by rw [put_left, h, y2], by rw [put_right y hkj, abs_neg, y3]⟩
      · rw [show -y k - -y j = -(y k - y j) by ring, abs_neg]
      · rw [show -y k + -y j = -(y k + y j) by ring, abs_neg]
  have n1 := abs_nonneg (z k)
  have b1 : -|z k| ≤ x j ∧ x j ≤ |z k| := abs_le.1 (by rw [x3]; exact hle)
  have c1 : 2 ∣ |z k| - x j := by
    rcases abs_cases (x j) with h1 | h1 <;> rcases abs_cases (z j) with h2 | h2 <;> rcases abs_cases (z k) with h3 | h3 <;> omega
  have c2 : 2 ∣ |z i| - |z k| := by rcases abs_cases (z i) with h2 | h2 <;> rcases abs_cases (z k) with h3 | h3 <;> omega
  refine ⟨((|z k| - x j) / 2).toNat, ((|z k| + x j) / 2).toNat, ((|z i| - |z k|) / 2).toNat, by omega, ?_,
    hS.card_three_aux hx hi hk.2 hj.2 hk.1.symm hj.1.symm hkj (by omega) (by omega) (by omega)⟩
  rintro ⟨l, hl, hli, hl0⟩
  have h1 : 0 < |z k| := by
    have h2 : l ∈ ({k, j} : Finset ι) := hT' ▸ Finset.mem_erase.2 ⟨hli, hl⟩
    rcases Finset.mem_insert.1 h2 with rfl | h2
    · exact abs_pos.2 hl0
    · rw [Finset.mem_singleton] at h2; subst h2; exact (abs_pos.2 hl0).trans_le hle
  omega

/-! ### Strings for one pair of coordinates -/

/-- The entry at `m` can be moved to any `v` with `|v| ≤ max |z m| |z j|`, where only the entry at `j` is changed. -/
theorem exists_move {S : Set (ι → ℤ)} (hS : DClosed T S) {z : ι → ℤ} (hz : z ∈ S) {m j : ι} (hm : m ∈ T) (hj : j ∈ T) (hmj : m ≠ j)
    (hpar : 2 ∣ z m - z j) {v : ℤ} (hv : 2 ∣ v - z m) (h : |v| ≤ |z m| ∨ |v| ≤ |z j|) :
    ∃ y ∈ S, y m = v ∧ (∀ l, l ≠ m → l ≠ j → y l = z l) ∧ 2 ∣ y j - z j ∧ (|y j| ≤ |z m| ∨ |y j| ≤ |z j|) := by
  -- first change the difference, then the sum
  obtain ⟨D, hD, hD0, hD'⟩ : ∃ D : ℤ, (D = z m - z j ∨ D = -(z m - z j)) ∧ 0 ≤ D ∧ |z m - z j| = D := ⟨|z m - z j|, abs_choice _, abs_nonneg _, rfl⟩
  obtain ⟨E, hE, hE0, hE'⟩ : ∃ E : ℤ, (E = z m + z j ∨ E = -(z m + z j)) ∧ 0 ≤ E ∧ |z m + z j| = E := ⟨|z m + z j|, abs_choice _, abs_nonneg _, rfl⟩
  have hv' : -(D + E) ≤ 2 * v ∧ 2 * v ≤ D + E := by
    rcases h with h | h <;> rw [abs_le] at h <;> [rcases abs_cases (z m) with h' | h'; rcases abs_cases (z j) with h' | h'] <;> omega
  obtain ⟨c, hc⟩ : ∃ c, D + E - 2 * v = 4 * c := by
    have : 4 ∣ D + E - 2 * v := by omega
    exact this
  obtain ⟨d, hd⟩ : ∃ d, D = 2 * d := (show 2 ∣ D by omega)
  have hb : ∃ n₁ n₂ : ℤ, n₁ + n₂ = c ∧ 0 ≤ n₁ ∧ n₁ ≤ d ∧ 0 ≤ n₂ ∧ 2 * n₂ ≤ E := by
    rcases le_total c d with h1 | h1
    · exact ⟨c, 0, by omega, by omega, h1, le_rfl, by omega⟩
    · exact ⟨d, c - d, by omega, by omega, le_rfl, by omega, by omega⟩
  obtain ⟨n₁, n₂, hn, a1, a2, a3, a4⟩ := hb
  obtain ⟨b, hb⟩ : ∃ b, E - D + 4 * n₁ - 4 * n₂ = 2 * b := (show 2 ∣ E - D + 4 * n₁ - 4 * n₂ by omega)
  refine ⟨put z m j v b, hS.put_mem hz hm hj hmj (by omega) (by omega) ?_ ?_, put_left _ _ _ _ _, fun l h1 h2 => put_other z h1 h2 _ _, ?_, ?_⟩
  · rw [hD', abs_le]; omega
  · rw [hE', abs_le]; omega
  · rw [put_right z hmj]; omega
  · rw [put_right z hmj]
    rcases abs_cases (z m) with h' | h' <;> rcases abs_cases (z j) with h'' | h'' <;> rcases abs_cases b with h3 | h3 <;> omega

/-- If `|z m| ≤ |v| ≤ |z i|` then there is a vector with entry `v` at `m` and with an entry of absolute value at least `|z i| - |v|` at `i`. -/
theorem exists_move_max {S : Set (ι → ℤ)} (hS : DClosed T S) {z : ι → ℤ} (hz : z ∈ S) {m i : ι} (hm : m ∈ T) (hi : i ∈ T) (hmi : m ≠ i)
    (hpar : 2 ∣ z m - z i) {v : ℤ} (hv : 2 ∣ v - z m) (h1 : |z m| ≤ |v|) (h2 : |v| ≤ |z i|) :
    ∃ y ∈ S, y m = v ∧ (∀ l, l ≠ m → l ≠ i → y l = z l) ∧ 2 ∣ y i - z i ∧ |z i| - |v| ≤ |y i| := by
  obtain ⟨ε, hε, h⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (4 ∣ (z m - z i) - (v - ε * (|z i| + |z m| - |v|)) ∧ 4 ∣ (z m + z i) - (v + ε * (|z i| + |z m| - |v|)) ∧
      |v - ε * (|z i| + |z m| - |v|)| ≤ |z m - z i| ∧ |v + ε * (|z i| + |z m| - |v|)| ≤ |z m + z i|) := by
    rcases abs_cases (z m) with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;> rcases abs_cases (z i) with ⟨h4, h4'⟩ | ⟨h4, h4'⟩ <;> rcases abs_cases v with ⟨h5, h5'⟩ | ⟨h5, h5'⟩ <;>
      rw [h3, h5] at h1 <;> rw [h4, h5] at h2 <;> rw [h3, h4, h5] <;>
      first
      | (refine ⟨1, Or.inl rfl, by omega, by omega, ?_, ?_⟩ <;> [rcases abs_cases (z m - z i) with h | h; rcases abs_cases (z m + z i) with h | h] <;>
          rw [h.1, abs_le] <;> omega)
      | (refine ⟨-1, Or.inr rfl, by omega, by omega, ?_, ?_⟩ <;> [rcases abs_cases (z m - z i) with h | h; rcases abs_cases (z m + z i) with h | h] <;>
          rw [h.1, abs_le] <;> omega)
  refine ⟨put z m i v (ε * (|z i| + |z m| - |v|)), hS.put_mem hz hm hi hmi h.1 h.2.1 h.2.2.1 h.2.2.2, put_left _ _ _ _ _, fun l h1 h2 => put_other z h1 h2 _ _,
    ?_, ?_⟩
  · rw [put_right z hmi]; have h3 := h.1; have h4 := h.2.1; rcases hε with rfl | rfl <;> omega
  · rw [put_right z hmi, abs_mul, show |ε| = 1 by rcases hε with rfl | rfl <;> simp, one_mul,
      abs_of_nonneg (show 0 ≤ |z i| + |z m| - |v| by have := abs_nonneg (z m); omega)]
    have := abs_nonneg (z m); omega

/-- The slices `z m = v` for `|v| ≤ |z i|`: there is a vector with an entry of absolute value at least `|z i| - |v|`. -/
theorem exists_slice {S : Set (ι → ℤ)} (hS : DClosed T S) {z : ι → ℤ} (hz : z ∈ S) {m i j : ι} (hm : m ∈ T) (hi : i ∈ T) (hj : j ∈ T) (hmi : m ≠ i)
    (hmj : m ≠ j) (hij : i ≠ j) (hpar : ∀ i ∈ T, ∀ j ∈ T, 2 ∣ z i - z j) {v : ℤ} (hv : 2 ∣ v - z m) (h : |v| ≤ |z i|) :
    ∃ y ∈ S, y m = v ∧ (∀ l ∈ T, 2 ∣ y l - z l) ∧ |z i| - |v| ≤ |y i| := by
  rcases le_total |v| |z m| with h1 | h1
  · obtain ⟨y, hy, y1, y2, y3, -⟩ := hS.exists_move hz hm hj hmj (hpar m hm j hj) hv (Or.inl h1)
    refine ⟨y, hy, y1, fun l _ => ?_, by rw [y2 i hmi.symm hij]; have := abs_nonneg v; omega⟩
    by_cases h2 : l = m
    · subst h2; rwa [y1]
    by_cases h3 : l = j
    · subst h3; exact y3
    rw [y2 l h2 h3]; simp
  · obtain ⟨y, hy, y1, y2, y3, y4⟩ := hS.exists_move_max hz hm hi hmi (hpar m hm i hi) hv h1 h
    refine ⟨y, hy, y1, fun l _ => ?_, y4⟩
    by_cases h2 : l = m
    · subst h2; rwa [y1]
    by_cases h3 : l = i
    · subst h3; exact y3
    rw [y2 l h2 h3]; simp

theorem card_three_ge {S : Finset (ι → ℤ)} (hS : DClosed T (S : Set (ι → ℤ))) (hT : T.card = 3) {z : ι → ℤ} (hz : z ∈ S)
    (hpar : ∀ i ∈ T, ∀ j ∈ T, 2 ∣ z i - z j) {i : ι} (hi : i ∈ T) : (|z i| + 2) * (|z i| ^ 2 + 4 * |z i| + 6) ≤ 12 * S.card := by
  obtain ⟨i₀, hi₀, hmax⟩ := T.exists_max_image (fun l => |z l|) ⟨i, hi⟩
  obtain ⟨p, q, w, h1, -, h2⟩ := hS.card_three hT hz hpar hi₀ hmax
  have h3 := hmax i hi
  have h4 := abs_nonneg (z i)
  have h5 : (|z i| + 2) * (|z i| ^ 2 + 4 * |z i| + 6) ≤ (|z i₀| + 2) * (|z i₀| ^ 2 + 4 * |z i₀| + 6) := by gcongr
  refine h5.trans ?_
  rw [h1]
  have h6 : (0 : ℤ) ≤ p ^ 3 + 3 * p ^ 2 * q + 6 * p ^ 2 * w + 6 * p ^ 2 + 3 * p * q ^ 2 + 36 * p * q * w + 24 * p * q + 12 * p * w ^ 2 + 24 * p * w + 8 * p
    + q ^ 3 + 6 * q ^ 2 * w + 6 * q ^ 2 + 12 * q * w ^ 2 + 24 * q * w + 8 * q := by positivity
  nlinarith

theorem card_three_odd_linear {S : Finset (ι → ℤ)} (hS : DClosed T (S : Set (ι → ℤ))) (hT : T.card = 3) {z : ι → ℤ} (hz : z ∈ S)
    (hodd : ∀ i ∈ T, ¬ 2 ∣ z i) {i : ι} (hi : i ∈ T) {s : ℕ} (hs : 1 ≤ s) (h : 2 * s + 1 ≤ |z i|) : 4 * s + 10 ≤ S.card := by
  have hpar : ∀ i ∈ T, ∀ j ∈ T, 2 ∣ z i - z j := fun i hi j hj => by have := hodd i hi; have := hodd j hj; omega
  obtain ⟨i₀, hi₀, hmax⟩ := T.exists_max_image (fun l => |z l|) ⟨i, hi⟩
  have h3 := hmax i hi
  have h4 := hS.card_three_ge hT hz hpar hi₀
  have h0 := hodd i₀ hi₀
  generalize hA : |z i₀| = A at *
  have hA2 : ¬ 2 ∣ A := by rcases abs_cases (z i₀) with h | h <;> omega
  have hsA : (2 * s + 1 : ℤ) ≤ A := h.trans h3
  zify
  rcases (show A = 3 ∨ 5 ≤ A by omega) with rfl | h5
  · obtain rfl : s = 1 := by omega
    obtain ⟨p, q, w, h1, -, h2⟩ := hS.card_three hT hz hpar hi₀ (fun l hl => by rw [hA]; exact hmax l hl)
    rw [hA] at h1
    have h5 : (w = 0 ∧ p = 0 ∧ q = 3) ∨ (w = 0 ∧ p = 1 ∧ q = 2) ∨ (w = 0 ∧ p = 2 ∧ q = 1) ∨ (w = 0 ∧ p = 3 ∧ q = 0) ∨ (w = 1 ∧ p = 0 ∧ q = 1) ∨
      (w = 1 ∧ p = 1 ∧ q = 0) := by omega
    rcases h5 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num at h2 ⊢ <;> omega
  · have h6 : (2 * s + 1 : ℤ) ^ 2 + 4 * (2 * s + 1) + 11 ≤ A ^ 2 + 4 * A + 11 := by gcongr
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ A - 5 by omega) (show (0 : ℤ) ≤ A ^ 2 + 4 * A + 6 by nlinarith)]

end DClosed

/-- A set of coordinates with more elements than `P` contains a coordinate which is not in `P`. -/
theorem exists_notMem {T : Finset ι} (P : Finset ι) (hP : P.card < T.card) : ∃ m ∈ T, m ∉ P := by
  by_contra! h
  have := Finset.card_le_card (show T ⊆ P from h)
  omega

omit [DecidableEq ι] in
/-- The sum over the three slices `z m = 0, 2, -2`. -/
theorem card_ge_of_slices {S : Finset (ι → ℤ)} {m : ι} {c d : ℕ} (h0 : c ≤ (S.filter fun z => z m = 0).card)
    (h1 : ∀ v : ℤ, v = 2 ∨ v = -2 → d ≤ (S.filter fun z => z m = v).card) : c + 2 * d ≤ S.card := by
  have := sum_le_card_of_fibres S (fun y => y m) (Finset.univ : Finset (Fin 3)) ![0, 2, -2] (fun a _ b _ h => by fin_cases a <;> fin_cases b <;> simp_all)
    ![c, d, d] (fun i _ => by
      fin_cases i
      · exact h0
      · exact h1 2 (Or.inl rfl)
      · exact h1 (-2) (Or.inr rfl))
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at this
  omega

/-! ### Linear bounds -/

namespace DClosed

/-- Vectors with even entries which are not all zero. -/
theorem card_even_one (n : ℕ) : ∀ {T : Finset ι} {S : Finset (ι → ℤ)}, DClosed T (S : Set (ι → ℤ)) → T.card = n + 3 → ∀ {z : ι → ℤ}, z ∈ S →
    (∀ i ∈ T, 2 ∣ z i) → ∀ {i : ι}, i ∈ T → 2 ≤ |z i| → 2 * n + 6 ≤ S.card := by
  induction n with
  | zero =>
    intro T S hS hT z hz h2 i hi ha
    have h1 := hS.card_three_ge hT hz (fun i hi j hj => dvd_sub (h2 i hi) (h2 j hj)) hi
    nlinarith
  | succ n ih =>
    intro T S hS hT z hz h2 i hi ha
    obtain ⟨m, hm, hmi⟩ := exists_notMem (T := T) {i} (by rw [Finset.card_singleton]; omega)
    obtain ⟨j, hj, hj'⟩ := exists_notMem (T := T) {i, m} (Finset.card_le_two.trans_lt (by omega))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmi hj'
    have h3 : ∀ v : ℤ, 2 ∣ v → |v| ≤ |z i| → ∃ y ∈ S.filter (fun z => z m = v), (∀ l ∈ T.erase m, 2 ∣ y l) ∧ |z i| - |v| ≤ |y i| := fun v hv hv' => by
      obtain ⟨y, hy, y1, y2, y3⟩ := hS.exists_slice hz hm hi hj hmi (Ne.symm hj'.2) (Ne.symm hj'.1) (fun i hi j hj => dvd_sub (h2 i hi) (h2 j hj))
        (dvd_sub hv (h2 m hm)) hv'
      exact ⟨y, Finset.mem_filter.2 ⟨hy, y1⟩, fun l hl => (dvd_iff_dvd_of_dvd_sub (y2 l (Finset.mem_of_mem_erase hl))).2 (h2 l (Finset.mem_of_mem_erase hl)), y3⟩
    have := card_ge_of_slices (S := S) (m := m) (c := 2 * n + 6) (d := 1) (by
      obtain ⟨y, hy, y1, y2⟩ := h3 0 (dvd_zero 2) (by simp)
      exact ih (hS.slice m 0) (by rw [Finset.card_erase_of_mem hm]; omega) hy y1 (Finset.mem_erase.2 ⟨Ne.symm hmi, hi⟩) (by rw [abs_zero] at y2; omega)) fun v hv => by
      obtain ⟨y, hy, -⟩ := h3 v (by omega) (by rcases hv with rfl | rfl <;> simpa)
      exact Finset.card_pos.2 ⟨y, hy⟩
    omega

/-- Vectors with even entries, one of them of absolute value at least `4`. -/
theorem card_even (n : ℕ) {a : ℕ} (ha2 : 2 ≤ a) : ∀ {T : Finset ι} {S : Finset (ι → ℤ)}, DClosed T (S : Set (ι → ℤ)) → T.card = n + 3 → ∀ {z : ι → ℤ}, z ∈ S →
    (∀ i ∈ T, 2 ∣ z i) → ∀ {i : ι}, i ∈ T → 2 * (a : ℤ) ≤ |z i| → 4 * a + 4 * n + 9 ≤ S.card := by
  induction n with
  | zero =>
    intro T S hS hT z hz h2 i hi ha
    have h1 := hS.card_three_ge hT hz (fun i hi j hj => dvd_sub (h2 i hi) (h2 j hj)) hi
    have h3 : (2 * a + 2 : ℤ) * ((2 * a) ^ 2 + 4 * (2 * a) + 6) ≤ (|z i| + 2) * (|z i| ^ 2 + 4 * |z i| + 6) := by gcongr
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ha2
    zify
    push_cast at h3
    nlinarith [pow_nonneg (Int.natCast_nonneg u) 3, pow_nonneg (Int.natCast_nonneg u) 2]
  | succ n ih =>
    intro T S hS hT z hz h2 i hi ha
    obtain ⟨m, hm, hmi⟩ := exists_notMem (T := T) {i} (by rw [Finset.card_singleton]; omega)
    obtain ⟨j, hj, hj'⟩ := exists_notMem (T := T) {i, m} (Finset.card_le_two.trans_lt (by omega))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmi hj'
    have hc : (T.erase m).card = n + 3 := by rw [Finset.card_erase_of_mem hm]; omega
    have hi' := Finset.mem_erase.2 ⟨Ne.symm hmi, hi⟩
    have h3 : ∀ v : ℤ, 2 ∣ v → |v| ≤ |z i| → ∃ y ∈ S.filter (fun z => z m = v), (∀ l ∈ T.erase m, 2 ∣ y l) ∧ |z i| - |v| ≤ |y i| := fun v hv hv' => by
      obtain ⟨y, hy, y1, y2, y3⟩ := hS.exists_slice hz hm hi hj hmi (Ne.symm hj'.2) (Ne.symm hj'.1) (fun i hi j hj => dvd_sub (h2 i hi) (h2 j hj))
        (dvd_sub hv (h2 m hm)) hv'
      exact ⟨y, Finset.mem_filter.2 ⟨hy, y1⟩, fun l hl => (dvd_iff_dvd_of_dvd_sub (y2 l (Finset.mem_of_mem_erase hl))).2 (h2 l (Finset.mem_of_mem_erase hl)), y3⟩
    have := card_ge_of_slices (S := S) (m := m) (c := 4 * a + 4 * n + 9) (d := 2 * n + 6) (by
      obtain ⟨y, hy, y1, y2⟩ := h3 0 (dvd_zero 2) (by simp)
      exact ih (hS.slice m 0) hc hy y1 hi' (by rw [abs_zero] at y2; omega)) fun v hv => by
      have hv' : |v| = 2 := by rcases hv with rfl | rfl <;> rfl
      obtain ⟨y, hy, y1, y2⟩ := h3 v (by omega) (by omega)
      exact card_even_one n (hS.slice m v) hc hy y1 hi' (by omega)
    omega

/-- Vectors with even entries, two of them not zero. -/
theorem card_two_ne (n : ℕ) : ∀ {T : Finset ι} {S : Finset (ι → ℤ)}, DClosed T (S : Set (ι → ℤ)) → T.card = n + 3 → ∀ {z : ι → ℤ}, z ∈ S →
    (∀ i ∈ T, 2 ∣ z i) → ∀ {i j : ι}, i ∈ T → j ∈ T → i ≠ j → z i ≠ 0 → z j ≠ 0 → 8 * n + 10 ≤ S.card := by
  induction n with
  | zero =>
    intro T S hS hT z hz h2 i j hi hj hij hi0 hj0
    obtain ⟨i₀, hi₀, hmax⟩ := T.exists_max_image (fun l => |z l|) ⟨i, hi⟩
    obtain ⟨p, q, w, h1, h4, h5⟩ := hS.card_three hT hz (fun i hi j hj => dvd_sub (h2 i hi) (h2 j hj)) hi₀ hmax
    have h6 := h4 (by
      by_cases h : i = i₀
      · exact ⟨j, hj, fun h' => hij (h.trans h'.symm), hj0⟩
      · exact ⟨i, hi, h, hi0⟩)
    have h7 : 2 ∣ |z i₀| := (dvd_abs _ _).2 (h2 i₀ hi₀)
    have h8 : (2 : ℤ) ≤ p + q := by omega
    have h9 : (0 : ℤ) ≤ 6 * p ^ 2 * w + 24 * p * q * w + 6 * p * q + 12 * p * w ^ 2 + 24 * p * w + 6 * q ^ 2 * w + 12 * q * w ^ 2 + 24 * q * w + 4 * w ^ 3
      + 12 * w ^ 2 + 14 * w := by positivity
    have h10 : (60 : ℤ) ≤ (p + q + 1) * (p + q + 2) * (p + q + 3) := by
      have : (0 : ℤ) ≤ p + q - 2 := by omega
      nlinarith [mul_nonneg this this, mul_nonneg this (mul_nonneg this this)]
    zify
    nlinarith
  | succ n ih =>
    intro T S hS hT z hz h2 i j hi hj hij hi0 hj0
    have hpar : ∀ i ∈ T, ∀ j ∈ T, 2 ∣ z i - z j := fun i hi j hj => dvd_sub (h2 i hi) (h2 j hj)
    obtain ⟨m, hm, hm'⟩ := exists_notMem (T := T) {i, j} (Finset.card_le_two.trans_lt (by omega))
    obtain ⟨l, hl, hl'⟩ := exists_notMem (T := T) {i, j, m} (Finset.card_le_three.trans_lt (by omega))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm' hl'
    have hc : (T.erase m).card = n + 3 := by rw [Finset.card_erase_of_mem hm]; omega
    have ei : i ∈ T.erase m := Finset.mem_erase.2 ⟨Ne.symm hm'.1, hi⟩
    have ej : j ∈ T.erase m := Finset.mem_erase.2 ⟨Ne.symm hm'.2, hj⟩
    -- the entry at `m` is changed together with the entry at `k`
    have hmove : ∀ k ∈ T, m ≠ k → ∀ v : ℤ, 2 ∣ v → (|v| ≤ |z m| ∨ |v| ≤ |z k|) → ∃ y ∈ S.filter (fun y => y m = v),
        (∀ l, l ≠ m → l ≠ k → y l = z l) ∧ ∀ l ∈ T.erase m, 2 ∣ y l := by
      intro k hk hmk v hv hv'
      obtain ⟨y, hy, y1, y2, y3, -⟩ := hS.exists_move hz hm hk hmk (hpar m hm k hk) (dvd_sub hv (h2 m hm)) hv'
      refine ⟨y, Finset.mem_filter.2 ⟨hy, y1⟩, y2, fun l hl => ?_⟩
      rw [Finset.mem_erase] at hl
      by_cases h3 : l = k
      · subst h3; have := h2 l hk; omega
      · rw [y2 l hl.1 h3]; exact h2 l hl.2
    have habs : ∀ {x v : ℤ}, 2 ∣ x → x ≠ 0 → v = 2 ∨ v = -2 → |v| ≤ |x| := fun {x v} h h0 hv => by
      have : |v| = 2 := by rcases hv with rfl | rfl <;> rfl
      rcases abs_cases x with h1 | h1 <;> omega
    by_cases hm0 : z m = 0
    · have := card_ge_of_slices (S := S) (m := m) (c := 8 * n + 10) (d := 2 * n + 6)
        (ih (hS.slice m 0) hc (Finset.mem_filter.2 ⟨hz, hm0⟩) (fun l hl => h2 l (Finset.mem_of_mem_erase hl)) ei ej hij hi0 hj0) fun v hv => by
        obtain ⟨y, hy, y1, y2⟩ := hmove j hj hm'.2 v (by omega) (Or.inr (habs (h2 j hj) hj0 hv))
        exact card_even_one n (hS.slice m v) hc hy y2 ei (by rw [y1 i (Ne.symm hm'.1) hij]; exact habs (v := 2) (h2 i hi) hi0 (Or.inl rfl))
      omega
    · have := card_ge_of_slices (S := S) (m := m) (c := 0) (d := 8 * n + 10) (Nat.zero_le _) fun v hv => by
        obtain ⟨y, hy, y1, y2⟩ := hmove l hl (Ne.symm hl'.2.2) v (by omega) (Or.inl (habs (h2 m hm) hm0 hv))
        exact ih (hS.slice m v) hc hy y2 ei ej hij (by rwa [y1 i (Ne.symm hm'.1) (Ne.symm hl'.1)]) (by rwa [y1 j (Ne.symm hm'.2) (Ne.symm hl'.2.1)])
      omega

/-- Vectors with odd entries, one of them of absolute value at least `3`. -/
theorem card_odd_linear (n : ℕ) {s : ℕ} (hs : 1 ≤ s) : ∀ {T : Finset ι} {S : Finset (ι → ℤ)}, DClosed T (S : Set (ι → ℤ)) → T.card = n + 3 → ∀ {z : ι → ℤ}, z ∈ S →
    (∀ i ∈ T, ¬ 2 ∣ z i) → ∀ {i : ι}, i ∈ T → 2 * (s : ℤ) + 1 ≤ |z i| → 4 * s + 4 * n + 10 ≤ S.card := by
  induction n with
  | zero =>
    intro T S hS hT z hz h2 i hi ha
    have := hS.card_three_odd_linear hT hz h2 hi hs ha
    omega
  | succ n ih =>
    intro T S hS hT z hz h2 i hi ha
    obtain ⟨m, hm, hmi⟩ := exists_notMem (T := T) {i} (by rw [Finset.card_singleton]; omega)
    obtain ⟨j, hj, hj'⟩ := exists_notMem (T := T) {i, m} (Finset.card_le_two.trans_lt (by omega))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmi hj'
    have h0 : 1 ≤ |z m| := Int.one_le_abs fun h => h2 m hm (by rw [h]; exact dvd_zero 2)
    have h1 : ∀ v : ℤ, |v| = 1 → 4 * s + 4 * n + 10 ≤ (S.filter fun z => z m = v).card := fun v hv => by
      have hv' : v = 1 ∨ v = -1 := by rcases abs_cases v with h | h <;> omega
      have p1 : 2 ∣ z m - z j := by have := h2 m hm; have := h2 j hj; omega
      obtain ⟨y, hy, y1, y2, y3, -⟩ := hS.exists_move hz hm hj (Ne.symm hj'.2) p1 (v := v) (by have := h2 m hm; omega) (Or.inl (by omega))
      refine ih (hS.slice m v) (by rw [Finset.card_erase_of_mem hm]; omega) (Finset.mem_filter.2 ⟨hy, y1⟩) (fun l hl => ?_)
        (Finset.mem_erase.2 ⟨Ne.symm hmi, hi⟩) (by rw [y2 i (Ne.symm hmi) (Ne.symm hj'.1)]; exact ha)
      rw [Finset.mem_erase] at hl
      by_cases h3 : l = j
      · subst h3; have := h2 l hl.2; omega
      · rw [y2 l hl.1 h3]; exact h2 l hl.2
    have key := sum_le_card_of_fibres S (fun y => y m) (Finset.univ : Finset Bool) (fun b => if b then 1 else -1)
      (fun a _ b _ hab => by cases a <;> cases b <;> simp_all) (fun _ => 4 * s + 4 * n + 10) (fun b _ => h1 _ (by cases b <;> simp))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, smul_eq_mul] at key
    omega

end DClosed

/-! ### Linked weights -/

variable {n : ℕ}

/-- Twice `ρ` for the types `D` (`e = 0`), `B` (`e = 1`) and `C` (`e = 2`), of rank `n + 3`. -/
def rhoBCD (n : ℕ) (e : ℤ) (i : Fin (n + 3)) : ℤ := 2 * (n + 2 - (i : ℕ)) + e

/-- Twice a dominant weight of type `D` (`e = 0`), `B` (`e = 1`) or `C` (`e = 2`), of rank `n + 3`. -/
structure DominantBCD (e : ℤ) (Z : Fin (n + 3) → ℤ) : Prop where
  abs_le : ∀ i j, i < j → |Z j| ≤ Z i
  nonneg : e ≠ 0 → ∀ i, 0 ≤ Z i
  parity : ∀ i j, 2 ∣ Z i - Z j
  even : e = 2 → ∀ i, 2 ∣ Z i

/-- The properties of twice two weights `μ ≠ lam` (`W = 2 μ`, `Z = 2 lam`) such that `L(μ)` is a composition factor of a highest weight module of weight `lam`. -/
structure LinkedPair (p : ℕ) (e : ℤ) (W Z : Fin (n + 3) → ℤ) : Prop where
  dom_left : DominantBCD e W
  dom_right : DominantBCD e Z
  sub : ∀ i, 2 ∣ Z i - W i
  /-- the root lattice of type `C` and `D` -/
  lattice : e ≠ 1 → 4 ∣ ∑ i, (Z i - W i)
  first_le : W 0 ≤ Z 0
  casimir : (p : ℤ) ∣ ∑ i, (Z i + rhoBCD n e i) ^ 2 - ∑ i, (W i + rhoBCD n e i) ^ 2
  lt : p < Z 0 + rhoBCD n e 0
  ne : W ≠ Z

/-! ### Elementary lemmas -/

/-- The second and third coordinate. -/
abbrev i1 (n : ℕ) : Fin (n + 3) := (0 : Fin (n + 2)).succ

abbrev i2 (n : ℕ) : Fin (n + 3) := (0 : Fin (n + 1)).succ.succ

theorem i1_lt_i2 (n : ℕ) : i1 n < i2 n := Fin.succ_lt_succ_iff.2 (Fin.succ_pos _)

theorem sum_eq_of_zero (f : Fin (n + 3) → ℤ) (h : ∀ i : Fin (n + 1), f i.succ.succ = 0) : ∑ i, f i = f 0 + f (i1 n) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ => h i, add_zero]

theorem casimir_eq {e : ℤ} {Z W : Fin (n + 3) → ℤ} (hZ : ∀ i : Fin (n + 1), Z i.succ.succ = 0) (hW : ∀ i : Fin (n + 1), W i.succ.succ = 0) :
    ∑ i, (Z i + rhoBCD n e i) ^ 2 - ∑ i, (W i + rhoBCD n e i) ^ 2 = (Z 0 - W 0) * (Z 0 + W 0 + 2 * (2 * n + 4 + e))
      + (Z (i1 n) - W (i1 n)) * (Z (i1 n) + W (i1 n) + 2 * (2 * n + 2 + e)) := by
  rw [← Finset.sum_sub_distrib, sum_eq_of_zero _ fun i => by rw [hZ, hW]; ring]
  simp only [rhoBCD, Fin.val_zero, Fin.val_succ]
  push_cast
  ring

namespace DominantBCD

variable {e : ℤ} {Z : Fin (n + 3) → ℤ} (h : DominantBCD e Z)

include h

theorem abs_le_zero (i : Fin (n + 3)) : |Z i| ≤ Z 0 := by
  have h0 : 0 ≤ Z 0 := (abs_nonneg _).trans (h.abs_le 0 (i1 n) (Fin.succ_pos _))
  by_cases hi : i = 0
  · rw [hi, abs_of_nonneg h0]
  · exact h.abs_le 0 i (Fin.pos_of_ne_zero hi)

theorem zero_nonneg : 0 ≤ Z 0 := (abs_nonneg _).trans (h.abs_le_zero 0)

theorem eq_zero (h0 : Z 0 = 0) : Z = 0 := funext fun i => abs_eq_zero.1 (le_antisymm (by have := h.abs_le_zero i; rwa [h0] at this) (abs_nonneg _))

theorem i1_nonneg : 0 ≤ Z (i1 n) := (abs_nonneg _).trans (h.abs_le (i1 n) (i2 n) (i1_lt_i2 n))

theorem i1_le : Z (i1 n) ≤ Z 0 := (le_abs_self _).trans (h.abs_le_zero _)

theorem tail_zero (h2 : Z (i2 n) = 0) (i : Fin (n + 1)) : Z i.succ.succ = 0 := by
  by_cases hi : i = 0
  · subst hi; exact h2
  · have := h.abs_le (i2 n) i.succ.succ (Fin.succ_lt_succ_iff.2 (Fin.succ_lt_succ_iff.2 (Fin.pos_of_ne_zero hi)))
    rw [h2] at this
    exact abs_eq_zero.1 (le_antisymm this (abs_nonneg _))

theorem i2_zero (h1 : Z (i1 n) = 0) : Z (i2 n) = 0 := by
  have := h.abs_le (i1 n) (i2 n) (i1_lt_i2 n)
  rw [h1] at this
  exact abs_eq_zero.1 (le_antisymm this (abs_nonneg _))

theorem all_even (h0 : 2 ∣ Z 0) (i : Fin (n + 3)) : 2 ∣ Z i := by have := h.parity 0 i; omega

/-! Bounds for the number of elements of a saturated set which contains `Z`. -/

variable {S : Finset (Fin (n + 3) → ℤ)} (hS : DClosed Finset.univ (S : Set (Fin (n + 3) → ℤ))) (hZ : Z ∈ S)

include hS hZ

theorem card_even_one (h0 : 2 ∣ Z 0) (ha : 2 ≤ Z 0) : 2 * n + 6 ≤ S.card :=
  hS.card_even_one n (by simp) hZ (fun i _ => h.all_even h0 i) (Finset.mem_univ 0) (ha.trans (le_abs_self _))

theorem card_even (h0 : 2 ∣ Z 0) {a : ℕ} (ha2 : 2 ≤ a) (ha : 2 * (a : ℤ) ≤ Z 0) : 4 * a + 4 * n + 9 ≤ S.card :=
  hS.card_even n ha2 (by simp) hZ (fun i _ => h.all_even h0 i) (Finset.mem_univ 0) (ha.trans (le_abs_self _))

theorem card_two_ne (h0 : 2 ∣ Z 0) (h0' : Z 0 ≠ 0) (h1 : Z (i1 n) ≠ 0) : 8 * n + 10 ≤ S.card :=
  hS.card_two_ne n (by simp) hZ (fun i _ => h.all_even h0 i) (Finset.mem_univ 0) (Finset.mem_univ (i1 n)) (Fin.succ_ne_zero _).symm h0' h1

theorem card_odd_linear (h0 : ¬ 2 ∣ Z 0) {s : ℕ} (hs : 1 ≤ s) (hs' : 2 * (s : ℤ) + 1 ≤ Z 0) : 4 * s + 4 * n + 10 ≤ S.card :=
  hS.card_odd_linear n hs (by simp) hZ (fun i _ => by have := h.parity 0 i; omega) (Finset.mem_univ 0) (hs'.trans (le_abs_self _))

end DominantBCD

theorem DominantBCD.eq_two {e : ℤ} {Z : Fin (n + 3) → ℤ} (h : DominantBCD e Z) (h0 : Z 0 = 2) :
    (Z (i1 n) ≠ 0 → Z (i1 n) = 2) ∧ (e ≠ 0 → ∀ i, Z i ≠ 0 → Z i = 2) := by
  constructor
  · intro h1; have := h.i1_nonneg; have := h.i1_le; have := h.parity 0 (i1 n); omega
  · intro he i hi; have := h.nonneg he i; have := _root_.abs_le.1 (h.abs_le_zero i); have := h.parity 0 i; omega

theorem ext_of_tail {W Z : Fin (n + 3) → ℤ} (h0 : W 0 = Z 0) (h1 : W (i1 n) = Z (i1 n)) (hW : ∀ i : Fin (n + 1), W i.succ.succ = 0)
    (hZ : ∀ i : Fin (n + 1), Z i.succ.succ = 0) : W = Z := by
  funext i
  refine Fin.cases h0 (fun i => ?_) i
  exact Fin.cases h1 (fun i => by rw [hW, hZ]) i

theorem ext_three {W Z : Fin (0 + 3) → ℤ} (h0 : W 0 = Z 0) (h1 : W (i1 0) = Z (i1 0)) (h2 : W (i2 0) = Z (i2 0)) : W = Z := by
  funext i
  refine Fin.cases h0 (fun i => ?_) i
  refine Fin.cases h1 (fun i => ?_) i
  rw [Subsingleton.elim i 0]; exact h2

/-- The properties `LinkedPair` follow from the axioms `LinkageBCD`, for the vectors `2 (μ + ρ)` and `2 (lam + ρ)`. -/
theorem LinkedPair.of_linkage {p : ℕ} {R : ∀ n, (Fin n → ℤ) → (Fin n → ℤ) → Prop} (h : LinkageBCD p R) (hp : p.Prime) (hp2 : p ≠ 2) {e : ℤ}
    {W Z : Fin (n + 3) → ℤ} (hR : R (n + 3) (W + rhoBCD n e) (Z + rhoBCD n e)) (hW : DominantBCD e W) (hZ : DominantBCD e Z)
    (hl : e ≠ 1 → 4 ∣ ∑ i, (Z i - W i)) (hne : W ≠ Z) : LinkedPair p e W Z where
  dom_left := hW
  dom_right := hZ
  sub i := by have := h.parity hR i i; simp only [Pi.add_apply] at this; omega
  lattice := hl
  first_le := by have := h.first_le hR; simpa using this
  casimir := by simpa using h.casimir hR
  lt := by
    obtain ⟨_, h1⟩ := h.lt_of_ne (by exact_mod_cast hp.odd_of_ne_two hp2) hR fun h1 => hne (add_right_cancel h1)
    exact h1
  ne := hne

namespace LinkedPair

variable {p : ℕ} {e : ℤ} {W Z : Fin (n + 3) → ℤ}

/-- The first coordinate of `lam` is not `1 / 2`: otherwise all coordinates of `lam` and `μ` are `± 1 / 2`, and `μ = lam`. -/
theorem zero_ne_one (h : LinkedPair p e W Z) : Z 0 ≠ 1 := fun h0 => by
  refine h.ne ?_
  have hz := h.dom_right
  have hw := h.dom_left
  have a1 : ∀ i, Z i = 1 ∨ Z i = -1 := fun i => by
    have := abs_le.1 (hz.abs_le_zero i); have := hz.parity 0 i; omega
  have a2 : ∀ i, W i = 1 ∨ W i = -1 := fun i => by
    have := abs_le.1 (hw.abs_le_zero i); have := h.sub i; have := h.first_le; have := a1 i; omega
  have a3 : ∀ i, i ≠ Fin.last (n + 2) → Z i = 1 ∧ W i = 1 := fun i hi => by
    have h1 := hz.abs_le i _ (Fin.lt_last_iff_ne_last.2 hi)
    have h2 := hw.abs_le i _ (Fin.lt_last_iff_ne_last.2 hi)
    have := abs_nonneg (Z (Fin.last (n + 2))); have := abs_nonneg (W (Fin.last (n + 2))); have := a1 i; have := a2 i; omega
  funext i
  by_cases hi : i = Fin.last (n + 2)
  · subst hi
    have b1 := a1 (Fin.last (n + 2)); have b2 := a2 (Fin.last (n + 2))
    by_cases he0 : e = 0
    · have := h.lattice (by omega)
      rw [Finset.sum_eq_single (Fin.last (n + 2)) (fun i _ hi => by rw [(a3 i hi).1, (a3 i hi).2]; rfl) (by simp)] at this
      omega
    · have := hz.nonneg he0 (Fin.last (n + 2)); have := hw.nonneg he0 (Fin.last (n + 2)); omega
  · rw [(a3 i hi).1, (a3 i hi).2]

/-- **Linked weights.** Let `μ ≠ lam` be linked weights of type `D_r` (`e = 0`), `B_r` (`e = 1`) or `C_r` (`e = 2`), `r = n + 3`, and `p` an odd prime. Two finite
saturated sets which contain `lam` and `μ` have together at least `2 p` elements. Only the roots `± e i ± e j` are used. -/
theorem two_mul_le (h : LinkedPair p e W Z) (hp : p.Prime) (hp2 : p ≠ 2) (he : e = 0 ∨ e = 1 ∨ e = 2) {S T : Finset (Fin (n + 3) → ℤ)}
    (hS : DClosed Finset.univ (S : Set (Fin (n + 3) → ℤ))) (hT : DClosed Finset.univ (T : Set (Fin (n + 3) → ℤ))) (hZ : Z ∈ S) (hW : W ∈ T) :
    2 * p ≤ S.card + T.card := by
  obtain ⟨q, hq⟩ := hp.odd_of_ne_two hp2
  have hlt : (p : ℤ) < Z 0 + 2 * n + 4 + e := by have := h.lt; simp only [rhoBCD, Fin.val_zero] at this; push_cast at this; linarith
  have hz := h.dom_right
  have hw := h.dom_left
  have hz0 := hz.zero_nonneg
  have hw0 := hw.zero_nonneg
  have hwz := h.first_le
  have hs0 := h.sub 0
  have hT1 : 1 ≤ T.card := Finset.card_pos.2 ⟨W, hW⟩
  by_cases h2 : 2 ∣ Z 0
  swap
  · -- half-integral weights
    have he2 : e ≠ 2 := fun he2 => h2 (hz.even he2 0)
    have := h.zero_ne_one
    obtain ⟨s, hs⟩ : ∃ s : ℕ, Z 0 = 2 * s + 1 := ⟨((Z 0 - 1) / 2).toNat, by omega⟩
    have h1 := hz.card_odd_linear hS hZ h2 (s := s) (by omega) hs.ge
    omega
  obtain ⟨a, ha⟩ : ∃ a : ℕ, Z 0 = 2 * a := ⟨(Z 0 / 2).toNat, by omega⟩
  rcases (show a = 0 ∨ a = 1 ∨ 2 ≤ a by omega) with rfl | rfl | ha2
  · exact absurd ((hw.eq_zero (by omega)).trans (hz.eq_zero (by omega)).symm) h.ne
  swap
  · have := hz.card_even hS hZ h2 ha2 ha.ge
    omega
  have h0 : Z 0 = 2 := by omega
  have h1 := hz.card_even_one hS hZ h2 h0.ge
  by_cases hz1 : Z (i1 n) = 0
  · -- `lam = e₁`
    have hzt := hz.tail_zero (hz.i2_zero hz1)
    rcases (show W 0 = 0 ∨ W 0 = 2 by omega) with hw1 | hw1
    · have hW0 := hw.eq_zero hw1
      have he1 : e = 1 := by
        by_contra he1
        have hl := h.lattice he1
        rw [sum_eq_of_zero _ (fun i => by rw [hzt, hW0]; rfl), hz1, h0, hW0] at hl
        norm_num at hl
      have hc := h.casimir
      rw [casimir_eq hzt (fun i => by rw [hW0]; rfl), hz1, hW0, h0, he1] at hc
      simp only [Pi.zero_apply] at hc
      have h3 : p ∣ 2 ^ 3 * (n + 3) := by zify; convert hc using 1; ring
      have h4 := Nat.le_of_dvd (by omega)
        ((Nat.Coprime.pow_right 3 ((Nat.coprime_primes hp Nat.prime_two).2 hp2)).dvd_of_dvd_mul_left h3)
      omega
    · have hw2 : W (i1 n) ≠ 0 := fun h3 =>
        h.ne (ext_of_tail (by rw [hw1, h0]) (by rw [h3, hz1]) (hw.tail_zero (hw.i2_zero h3)) hzt)
      have h3 := hw.card_two_ne hT hW (by omega) (by omega) hw2
      omega
  -- two coordinates of `lam` are not zero
  have h3 := hz.card_two_ne hS hZ h2 (by omega) hz1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  swap
  · omega
  by_cases hp7 : p = 7
  swap
  · push_cast at hlt
    omega
  -- type `C₃` and `p = 7`
  exfalso
  subst hp7
  obtain rfl : e = 2 := by push_cast at hlt; omega
  have hl := h.lattice (by norm_num)
  have hc := h.casimir
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, rhoBCD] at hl hc
  have b1 : Z (0 : Fin 2).succ = 2 := (hz.eq_two h0).1 hz1
  have b2 : Z (0 : Fin 1).succ.succ = 0 ∨ Z (0 : Fin 1).succ.succ = 2 := or_iff_not_imp_left.2 ((hz.eq_two h0).2 (by norm_num) _)
  have hne : ¬ (W 0 = Z 0 ∧ W (0 : Fin 2).succ = Z (0 : Fin 2).succ ∧ W (0 : Fin 1).succ.succ = Z (0 : Fin 1).succ.succ) := fun ⟨c0, c1, c2⟩ =>
    h.ne (ext_three c0 c1 c2)
  have hw3 : W 0 = 0 ∨ W 0 = 2 := by omega
  rcases hw3 with hw3 | hw3
  · rw [hw.eq_zero hw3] at hl hc
    simp only [Pi.zero_apply] at hl hc
    rw [h0, b1] at hl hc
    rcases b2 with b2 | b2 <;> rw [b2] at hl hc <;> first | (norm_num at hl; done) | norm_num at hc
  · have c1 : W (0 : Fin 2).succ = 0 ∨ W (0 : Fin 2).succ = 2 := or_iff_not_imp_left.2 (hw.eq_two hw3).1
    have c2 : W (0 : Fin 1).succ.succ = 0 ∨ W (0 : Fin 1).succ.succ = 2 := or_iff_not_imp_left.2 ((hw.eq_two hw3).2 (by norm_num) _)
    rw [h0, b1] at hl hc hne
    rcases b2 with b2 | b2 <;> rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2 <;> rw [hw3, b2, c1, c2] at hl hc hne <;>
      first | exact hne ⟨rfl, rfl, rfl⟩ | (norm_num at hl; done) | norm_num at hc

end LinkedPair
end IntVector
