/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.Char.States
import CompleteReducibility.SerreRankBound.Char.Tables

/-!
# Exclusion of values of the simple roots by finite computations

* `Chain.exists_state`: a chain leads to a state in a table (`Char.Tables`), if there is a simple root with a value greater than `2 q`, or if there is no such simple root.
* `Lis.not_up`, `Lis.not_down`, `Lis.not_tr`, `Lis.not_eig`, `Lis.not_twice`, `Chain.not_short`, `Chain.not_jump`: values of the form `x_s = X_s q + D_s z`, with `D = 0` or with `0 < z < q`, are
  excluded by a finite computation. In the second case one uses the set of roots `β` for which `D` vanishes; it is closed under steps of value `2 q`, since `q` is a power of the prime `p > 12`.
-/

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1

variable {p i r : ℕ} {j : Fin r} {x : Fin r → ℤ}

/-! ### Chains and tables -/

theorem valL_ofFn : ∀ {r : ℕ} (x : Fin r → ℤ) {l : List ℕ}, l.length = r → valL l (List.ofFn x) = valN x l := by
  intro r
  induction r with
  | zero => intro x l hl; rw [List.length_eq_zero_iff.1 hl]; simp [valL, valN]
  | succ r ih =>
    intro x l hl
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    rw [List.ofFn_succ, valL, ih _ (by simpa using hl), valN, valN, Fin.sum_univ_succ]
    simp

theorem leB_of_le : ∀ {l m : List ℕ}, l.length = m.length → (∀ s < l.length, l.getD s 0 ≤ m.getD s 0) → leB l m = true
  | [], [], _, _ => rfl
  | a :: l, b :: m, h, h' => by
    rw [leB, Bool.and_eq_true, decide_eq_true_iff]
    exact ⟨by simpa using h' 0 (by simp), leB_of_le (by simpa using h) fun s hs => by simpa using h' (s + 1) (by simpa using hs)⟩
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

theorem sum_eq_sum : ∀ {r : ℕ} {l : List ℕ}, l.length = r → l.sum = ∑ s : Fin r, l.getD s 0 := by
  intro r
  induction r with
  | zero => intro l hl; rw [List.length_eq_zero_iff.1 hl]; simp
  | succ r ih =>
    intro l hl
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    rw [List.sum_cons, ih (by simpa using hl), Fin.sum_univ_succ]
    simp

section Step
variable {q : ℤ} {l l' : List ℕ} (h0 : ∀ s, s ≠ j → 0 ≤ x s) (h : StpN r j x q l l')
include h0 h

theorem StpN.sum_eq : ∑ s : Fin r, (((l'.getD s 0 : ℕ) : ℤ) - (l.getD s 0 : ℕ)) * x s = 2 * q ∧ ∀ s : Fin r, 0 ≤ (((l'.getD s 0 : ℕ) : ℤ) - (l.getD s 0 : ℕ)) * x s := by
  constructor
  · simp only [sub_mul, Finset.sum_sub_distrib]
    have := h.2.2; rw [valN, valN] at this; linarith
  · intro s
    by_cases hs : s = j
    · rw [hs, h.1, sub_self, zero_mul]
    · exact mul_nonneg (sub_nonneg.2 (by exact_mod_cast h.2.1 s)) (h0 s hs)

/-- The coefficient of a simple root with a large value does not change. -/
theorem StpN.fix {g : Fin r} (hg : 2 * q < x g) : l'.getD g 0 = l.getD g 0 := by
  obtain ⟨h1, h2⟩ := h.sum_eq h0
  by_contra hne
  have h3 : (1 : ℤ) ≤ ((l'.getD g 0 : ℕ) : ℤ) - (l.getD g 0 : ℕ) := by
    have h4 := h.2.1 g
    have : l.getD g 0 + 1 ≤ l'.getD g 0 := by omega
    have : ((l.getD g 0 + 1 : ℕ) : ℤ) ≤ (l'.getD g 0 : ℕ) := by exact_mod_cast this
    push_cast at this; linarith
  have h4 := Finset.single_le_sum (fun s _ => h2 s) (Finset.mem_univ g)
  rw [h1] at h4
  have h5 := h2 j
  by_cases hq : 0 ≤ q
  · nlinarith
  · have := Finset.sum_nonneg fun s (_ : s ∈ Finset.univ) => h2 s
    omega

/-- The growth of the height, if the simple roots which occur have values `≤ 2 u`. -/
theorem StpN.height {N : ℕ} {u : ℤ} (hu : 0 < u) (hN : q = N * u) (hl : l.length = r) (hl' : l'.length = r) (h1 : ∀ s : Fin r, l.getD s 0 ≠ l'.getD s 0 → x s ≤ 2 * u) : l.sum + N ≤ l'.sum := by
  obtain ⟨h2, h3⟩ := h.sum_eq h0
  have h4 : ∑ s : Fin r, (((l'.getD s 0 : ℕ) : ℤ) - (l.getD s 0 : ℕ)) * x s ≤ ∑ s : Fin r, (((l'.getD s 0 : ℕ) : ℤ) - (l.getD s 0 : ℕ)) * (2 * u) := by
    refine Finset.sum_le_sum fun s _ => ?_
    by_cases h5 : l.getD s 0 = l'.getD s 0
    · rw [h5, sub_self, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (h1 s h5) (sub_nonneg.2 (by exact_mod_cast h.2.1 s))
  rw [h2, ← Finset.sum_mul, Finset.sum_sub_distrib, hN] at h4
  have h5 : (N : ℤ) ≤ (∑ s : Fin r, ((l'.getD s 0 : ℕ) : ℤ)) - ∑ s : Fin r, ((l.getD s 0 : ℕ) : ℤ) := le_of_mul_le_mul_right (by linarith) (show 0 < 2 * u by omega)
  rw [sum_eq_sum hl, sum_eq_sum hl']
  have h6 : ((∑ s : Fin r, l.getD s 0 + N : ℕ) : ℤ) ≤ (∑ s : Fin r, l'.getD s 0 : ℕ) := by push_cast; linarith
  exact_mod_cast h6

end Step

namespace Chain
variable {P : List (List ℕ)} {c : ℕ → List ℕ} {l₂ : List ℕ} (h : Chain p i r P j x c l₂)
include h

theorem lev : ∀ s ≤ p - 2, (c s).getD j 0 = (c 0).getD j 0 := fun s => by
  induction s with
  | zero => intro _; rfl
  | succ s ih => intro hs; rw [(h.step s hs).1, ih (Nat.le_of_succ_le hs)]

theorem mono : ∀ s ≤ p - 2, ∀ t : Fin r, (c 0).getD t 0 ≤ (c s).getD t 0 := fun s => by
  induction s with
  | zero => intro _ t; exact le_rfl
  | succ s ih => intro hs t; exact (ih (Nat.le_of_succ_le hs) t).trans ((h.step s hs).2.1 t)

theorem value : ∀ s ≤ p - 2, valN x (c s) = -(2 * (p - 1 : ℕ) * (p ^ i : ℕ)) + 2 * s * (p ^ i : ℕ) := fun s => by
  induction s with
  | zero => intro _; rw [h.first]; simp
  | succ s ih => intro hs; rw [(h.step s hs).2.2, ih (Nat.le_of_succ_le hs)]; push_cast; ring

theorem fix {g : Fin r} (hg : 2 * ((p ^ i : ℕ) : ℤ) < x g) : ∀ s ≤ p - 2, (c s).getD g 0 = (c 0).getD g 0 := fun s => by
  induction s with
  | zero => intro _; rfl
  | succ s ih => intro hs; rw [(h.step s hs).fix h.nonneg hg, ih (Nat.le_of_succ_le hs)]

/-- Either the last step changes the coefficient of a simple root with a large value, or all values which matter are small. -/
theorem split : (∃ g, g ≠ j ∧ 2 * ((p ^ i : ℕ) : ℤ) < x g ∧ (c (p - 2)).getD g 0 < l₂.getD g 0) ∨ ∀ s : Fin r, (c 0).getD s 0 ≠ l₂.getD s 0 → x s ≤ 2 * (p ^ i : ℕ) := by
  by_cases hG : ∃ g, g ≠ j ∧ 2 * ((p ^ i : ℕ) : ℤ) < x g ∧ (c (p - 2)).getD g 0 < l₂.getD g 0
  · exact .inl hG
  · refine .inr fun s hs => ?_
    by_contra h1
    rw [not_le] at h1
    have h2 := h.fix h1 (p - 2) le_rfl
    refine hG ⟨s, fun hsj => ?_, h1, lt_of_le_of_ne (h.last.2.1 s) fun h3 => hs (h2.symm.trans h3)⟩
    rw [hsj] at hs
    exact hs ((h.lev (p - 2) le_rfl).symm.trans h.last.1.symm)

/-- **States of a chain.** -/
theorem exists_state (hp : 0 < p) (hlen : ∀ l ∈ P, l.length = r) {S : List (List ℕ)} {M : ℕ} {tb : ℕ → Layer} {fin : List (List ℕ × ℕ)} (hSP : ∀ l ∈ S, l ∈ P)
    (h0 : ∀ l ∈ S, l.sum + (p - 2) ≤ M → enc (List.replicate r 3, []) ∈ look (tb 0) l l) (he : dec (enc (List.replicate r 3, [])) = (List.replicate r 3, []))
    (hs : ∀ s < p - 2, chkS S (p - 2 - 1 - s) M (tb s) (tb (s + 1)) = true) (hfin : chkF (tb (p - 2)) fin = true) (hc : ∀ s ≤ p - 2, c s ∈ S) (hM : (c (p - 2)).sum ≤ M) :
    ∃ e, (c 0, e) ∈ fin ∧ Sat ((p ^ i : ℕ) : ℤ) (dec e) (List.ofFn x) := by
  have hq : (0 : ℤ) < (p ^ i : ℕ) := by exact_mod_cast pow_pos hp i
  have hK : ∀ (r : ℕ) (x : Fin r → ℤ), SatK ((p ^ i : ℕ) : ℤ) (List.replicate r 3) (List.ofFn x) := fun r => by
    induction r with
    | zero => intro x; simp [SatK]
    | succ r ih => intro x; rw [List.replicate_succ, List.ofFn_succ]; exact ⟨fun h => absurd rfl h, ih _⟩
  obtain ⟨e, he1, he2⟩ := walk (X := List.ofFn x) hq (fun l hl => by rw [hlen l (hSP l hl), List.length_ofFn]) (fun l hl hl' => ⟨_, h0 l hl hl', by rw [he]; exact ⟨hK r x, by simp⟩⟩) hs hc
    (fun s hs' => by
      have h1 := h.step s hs'
      have h2 := hlen _ (h.mem s hs'.le)
      have h3 := hlen _ (h.mem (s + 1) hs')
      refine ⟨leB_of_le (h2.trans h3.symm) fun t ht => h1.2.1 ⟨t, h2 ▸ ht⟩, fun t ht => ?_, by rw [valL_ofFn x h2, valL_ofFn x h3]; exact h1.2.2⟩
      by_cases htr : t < r
      · have h4 : (⟨t, htr⟩ : Fin r) ≠ j := fun h5 => ht (by rw [← h5] at h1; exact h1.1.symm)
        have := h.nonneg _ h4
        simpa [htr] using this
      · simp [htr]) hM
  exact ⟨e, mem_fin hfin he1, he2⟩

/-- The short string. -/
theorem not_short {X : Fin r → ℤ} (hx : x = fun s => X s * (p ^ i : ℕ)) {l₀ : List ℕ} (hl : c 0 = l₀)
    (hchk : ((signed P).filter fun l => l.getD j 0 = ((l₀.getD j 0 : ℕ) : ℤ) ∧ val X l = -(2 * (p - 1 : ℕ))).length = 1 ∧
      (∃ l ∈ signed P, l.getD j 0 = ((l₀.getD j 0 : ℕ) : ℤ) ∧ val X l = -(2 * (p - 1 : ℕ) + 4)) ∧ ∀ l ∈ signed P, l.getD j 0 = ((l₀.getD j 0 : ℕ) : ℤ) → val X l ≠ -(2 * (p - 1 : ℕ) + 6)) : False := by
  subst hl
  exact h.short (val X) (fun l _ _ => by rw [hx, val_scaled]) hchk.1 hchk.2.1 hchk.2.2

end Chain

/-! ### Values of the form `X q + D z` -/

section Affine
variable {q z : ℤ} {X D : Fin r → ℤ}

/-- The condition for the parameter `z`. -/
def Par (q z : ℤ) (D : Fin r → ℤ) : Prop := (∀ s, D s = 0) ∨ 0 < z ∧ z < q

theorem val_affine (X D : Fin r → ℤ) (q z : ℤ) (l : List ℤ) : val (fun s => X s * q + D s * z) l = val X l * q + val D l * z := by
  rw [val, val, val, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by ring

theorem valN_affine (X D : Fin r → ℤ) (q z : ℤ) (l : List ℕ) : valN (fun s => X s * q + D s * z) l = valN X l * q + valN D l * z := by
  rw [valN, valN, valN, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- A small multiple of `z` is not a multiple of `q`. -/
theorem eq_zero_of_affine [Fact p.Prime] (hp : 12 < p) (hq : q = ((p ^ i : ℕ) : ℤ)) (hz : 0 < z ∧ z < q) {A B : ℤ} (hB : -12 ≤ B) (hB' : B ≤ 12) (h : A * q + B * z = 0) : B = 0 := by
  by_contra hB0
  have h1 : ¬ (p : ℤ) ∣ B := fun h1 => by
    rcases lt_or_gt_of_ne hB0 with h2 | h2
    · have := Int.le_of_dvd (by omega) ((dvd_neg).2 h1); omega
    · have := Int.le_of_dvd h2 h1; omega
  have h2 : IsCoprime q B := by
    rw [hq]; push_cast
    exact ((Nat.prime_iff_prime_int.1 (Fact.out : p.Prime)).coprime_iff_not_dvd.2 h1).pow_left
  have h3 : q ∣ z := h2.dvd_of_dvd_mul_left ⟨-A, by linear_combination h⟩
  have := Int.le_of_dvd hz.1 h3
  omega

/-- The set of the roots of level `e` for which the coefficient at `g` is `m₂` (if this is given) and `D` vanishes. -/
def Cl (j g : Fin r) (D : Fin r → ℤ) (e : ℤ) (m₂ : Option ℤ) (l : List ℤ) : Prop := l.getD j 0 = e ∧ (m₂ = none ∨ m₂ = some (l.getD g 0)) ∧ val D l = 0

instance (j g : Fin r) (D : Fin r → ℤ) (e : ℤ) (m₂ : Option ℤ) : DecidablePred (Cl j g D e m₂) := fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

variable {Z : List (List ℤ)} {g : Fin r} {e c₀ : ℤ} {m₂ : Option ℤ}

/-- The hypotheses which do not depend on the computation. -/
structure Hyp (p i r : ℕ) (j g : Fin r) (x X D : Fin r → ℤ) (q z : ℤ) (m₂ : Option ℤ) : Prop where
  hp : 12 < p
  hq : q = ((p ^ i : ℕ) : ℤ)
  hx : x = fun s => X s * q + D s * z
  hz : Par q z D
  h0 : ∀ s, s ≠ j → 0 ≤ x s
  hg : m₂ = none ∨ g ≠ j ∧ 2 * q < x g

/-- The bound for `D` on a level. -/
def Bnd (Z : List (List ℤ)) (j : Fin r) (D : Fin r → ℤ) (e c₀ : ℤ) : Prop := ∀ l ∈ zer r :: Z, l.getD j 0 = e → -6 ≤ val D l - c₀ ∧ val D l - c₀ ≤ 6

theorem Hyp.value (H : Hyp p i r j g x X D q z m₂) (l : List ℤ) (hl : Cl j g D e m₂ l) : val x l = val X l * (p ^ i : ℕ) := by
  rw [H.hx, val_affine, hl.2.2, zero_mul, add_zero, H.hq]

theorem Hyp.closed [Fact p.Prime] (H : Hyp p i r j g x X D q z m₂) (hb : Bnd Z j D e c₀) : Closed r Z j x (p ^ i : ℕ) (Cl j g D e m₂) := by
  intro l l' hl hl' ⟨h1, h2, h3⟩
  rw [← H.hq] at h3
  have hm : ∀ {l}, (l ∈ Z ∨ l = zer r) → l ∈ zer r :: Z := fun h => by rcases h with h | h <;> simp [h]
  by_cases hj : l.getD j 0 = e
  swap
  · exact ⟨fun h => absurd h.1 hj, fun h => absurd (h1.symm.trans h.1) hj⟩
  have hD : val D l' = val D l := by
    rcases H.hz with h4 | h4
    · rw [val, val]; exact (Finset.sum_eq_zero fun s _ => by rw [h4, mul_zero]).trans (Finset.sum_eq_zero fun s _ => by rw [h4, mul_zero]).symm
    · have h5 := hb l (hm hl) hj
      have h6 := hb l' (hm hl') (h1.trans hj)
      rw [H.hx, val_affine, val_affine] at h3
      have := eq_zero_of_affine H.hp H.hq h4 (A := val X l' - val X l - 2) (B := val D l' - val D l) (by omega) (by omega) (by linear_combination h3)
      omega
  have hG : m₂ = none ∨ l'.getD g 0 = l.getD g 0 := H.hg.imp id fun ⟨h4, h5⟩ => by
    by_contra hne
    have h6 : ∀ s : Fin r, 0 ≤ (l'.getD s 0 - l.getD s 0) * x s := fun s => by
      by_cases hs : s = j
      · rw [hs, h1, sub_self, zero_mul]
      · exact mul_nonneg (sub_nonneg.2 (h2 s)) (H.h0 s hs)
    have h7 : ∑ s : Fin r, (l'.getD s 0 - l.getD s 0) * x s = 2 * q := by
      simp only [sub_mul, Finset.sum_sub_distrib]; rw [val, val] at h3; linarith
    have h8 := Finset.single_le_sum (fun s _ => h6 s) (Finset.mem_univ g)
    rw [h7] at h8
    have h9 : 1 ≤ l'.getD g 0 - l.getD g 0 := by have := lt_of_le_of_ne (h2 g) (Ne.symm hne); omega
    have h10 := H.h0 g h4
    nlinarith
  rw [Cl, Cl, h1, hD]
  rcases hG with hG | hG
  · simp [hG]
  · rw [hG]

variable [Fact p.Prime]

theorem Lis.not_tr (S : Lis p i r Z j x) (H : Hyp p i r j g x X D q z m₂) (e c₀ : ℤ) (hchk : Bnd Z j D e c₀ ∧ ¬ (p : ℤ) ∣ ((Z.filter (Cl j g D e m₂)).map (val X)).sum) : False :=
  hchk.2 (S.tr _ _ (fun l _ hl => H.value l hl) (H.closed hchk.1))

theorem Lis.not_up (S : Lis p i r Z j x) (H : Hyp p i r j g x X D q z m₂) (e c₀ m : ℤ) (n : ℕ) (hchk : Bnd Z j D e c₀ ∧ ¬ (p : ℤ) ∣ m ∧ (Cl j g D e m₂ (zer r) → m ≠ 2) ∧ n + m % p ≤ p ∧
    (Z.filter fun l => Cl j g D e m₂ l ∧ val X l = m - 2).length < (Z.filter fun l => Cl j g D e m₂ l ∧ val X l = m).length ∧ ∀ l ∈ zer r :: Z, Cl j g D e m₂ l → val X l ≠ m + 2 * n) : False := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hchk
  obtain ⟨l, h7, h8, h9⟩ := S.up _ _ (fun l _ hl => H.value l hl) (H.closed h1) m h2 h3 h5 n h4
  exact h6 l (by rcases h7 with h7 | h7 <;> simp [h7]) h8 h9

theorem Lis.not_down (S : Lis p i r Z j x) (H : Hyp p i r j g x X D q z m₂) (e c₀ m : ℤ) (n : ℕ) (hchk : Bnd Z j D e c₀ ∧ ¬ (p : ℤ) ∣ m ∧ (Cl j g D e m₂ (zer r) → m ≠ 2) ∧ n + m % p ≤ p ∧
    (Z.filter fun l => Cl j g D e m₂ l ∧ val X l = -(m - 2)).length < (Z.filter fun l => Cl j g D e m₂ l ∧ val X l = -m).length ∧ ∀ l ∈ zer r :: Z, Cl j g D e m₂ l → val X l ≠ -(m + 2 * n)) :
    False := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hchk
  obtain ⟨l, h7, h8, h9⟩ := S.down _ _ (fun l _ hl => H.value l hl) (H.closed h1) m h2 h3 h5 n h4
  exact h6 l (by rcases h7 with h7 | h7 <;> simp [h7]) h8 h9

omit [Fact p.Prime] in
theorem Lis.not_eig (S : Lis p i r Z j x) (hx : x = fun s => X s * (p ^ i : ℕ)) (e t : ℤ) (ks : List ℕ) (hchk : e ≠ 0 ∧
    (∀ k ∈ ks, 0 < k ∧ ¬ (p : ℤ) ∣ -t - 2 * k ∧ k + (-t - 2 * k) % p ≤ p ∧
      (Z.filter fun l => l.getD j 0 = e ∧ val X l = t + 2 * k + 2).length < (Z.filter fun l => l.getD j 0 = e ∧ val X l = t + 2 * k).length) ∧
    (ks.map fun k : ℕ => (k * (-t - k - 1)) % (p : ℤ)).Nodup ∧ (Z.filter fun l => l.getD j 0 = e ∧ val X l = t).length < ks.length) : False :=
  absurd (S.eig e hchk.1 (val X) (fun l _ _ => by rw [hx, val_scaled]) t ks hchk.2.1 hchk.2.2.1) (not_le.2 hchk.2.2.2)

omit [Fact p.Prime] in
theorem Lis.not_twice (S : Lis p i r Z j x) (hx : x = fun s => X s * (p ^ i : ℕ)) (e : ℤ) (n : ℕ) (hchk : e ≠ 0 ∧ (∃ l ∈ Z, l.getD j 0 = e ∧ val X l = 2 * p) ∧
    (∀ l ∈ Z, l.getD j 0 = e → val X l ≤ 2 * p ∧ val X l ≠ 2 * p - 2 ∧ val X l ≠ -(2 + 2 * n)) ∧
    (Z.filter fun l => l.getD j 0 = e ∧ val X l = 0).length ≤ (Z.filter fun l => l.getD j 0 = e ∧ val X l = -2).length ∧ n + 2 ≤ p) : False := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hchk
  obtain ⟨l, h6, h7, h8⟩ := S.twice e h1 (val X) (fun l _ _ => by rw [hx, val_scaled]) h2 (fun l hl hl' => (h3 l hl hl').1) (fun l hl hl' => (h3 l hl hl').2.1) h4 n h5
  exact (h3 l h6 h7).2.2 h8

/-- **The last two vectors of the chain do not exist.** -/
theorem Chain.not_jump {P : List (List ℕ)} {c : ℕ → List ℕ} {l₂ l₀ : List ℕ} (h : Chain p i r P j x c l₂) (H : Hyp p i r j g x X D q z m₂) (hl : c 0 = l₀) (hg : 2 * q < x g)
    (hg₂ : (c (p - 2)).getD g 0 < l₂.getD g 0)
    (hchk : ∀ l ∈ P, l.getD j 0 = l₀.getD j 0 → l.getD g 0 = l₀.getD g 0 → (∀ s : Fin r, l₀.getD s 0 ≤ l.getD s 0) → (-12 ≤ valN D l ∧ valN D l ≤ 12) ∧ (valN D l = 0 → valN X l = -2 →
      ∀ l' ∈ P, l'.getD j 0 = l.getD j 0 → l.getD g 0 < l'.getD g 0 → (∀ s : Fin r, l.getD s 0 ≤ l'.getD s 0) → (-12 ≤ valN D l' ∧ valN D l' ≤ 12) ∧ (valN D l' = 0 → valN X l' ≠ 2 * (p - 1 : ℕ)))) :
    False := by
  subst hl
  have hq0 : 0 < q := by rw [H.hq]; exact_mod_cast pow_pos (Fact.out : p.Prime).pos i
  have hv : ∀ (l : List ℕ) (A : ℤ), valN x l = A * q → (-12 ≤ valN D l ∧ valN D l ≤ 12) → valN D l = 0 ∧ valN X l = A := fun l A h1 h2 => by
    rw [H.hx, valN_affine] at h1
    have h3 : valN D l = 0 := by
      rcases H.hz with h4 | h4
      · exact Finset.sum_eq_zero fun s _ => by rw [h4, mul_zero]
      · exact eq_zero_of_affine H.hp H.hq h4 (A := valN X l - A) h2.1 h2.2 (by linear_combination h1)
    rw [h3, zero_mul, add_zero] at h1
    exact ⟨h3, mul_right_cancel₀ hq0.ne' h1⟩
  have hp2 : ((p - 2 : ℕ) : ℤ) = p - 2 := by have := H.hp; rw [Nat.cast_sub (by omega)]; rfl
  have hp1 : ((p - 1 : ℕ) : ℤ) = p - 1 := by have := H.hp; rw [Nat.cast_sub (by omega)]; rfl
  have h1 : valN x (c (p - 2)) = -2 * q := by rw [h.value _ le_rfl, hp2, hp1, H.hq]; ring
  have h2 : valN x l₂ = (2 * (p - 1 : ℕ) : ℤ) * q := by rw [h.last.2.2, h1, hp1, H.hq]; ring
  obtain ⟨h3, h4⟩ := hchk _ (h.mem _ le_rfl) (h.lev _ le_rfl) (h.fix (by rw [← H.hq]; exact hg) _ le_rfl) (h.mono _ le_rfl)
  obtain ⟨h5, h6⟩ := hv _ _ h1 h3
  obtain ⟨h7, h8⟩ := h4 h5 h6 _ h.mem₂ h.last.1 hg₂ h.last.2.1
  obtain ⟨h9, h10⟩ := hv _ _ h2 h7
  exact h8 h9 h10

end Affine

end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
