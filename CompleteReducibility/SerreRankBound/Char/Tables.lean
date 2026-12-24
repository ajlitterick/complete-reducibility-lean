/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Analysis.Normed.Ring.Lemmas

/-!
# Tables of chains

Let `x` be the values of the simple roots and let `c 0, c 1, …` be a chain of vectors of coefficients with steps of value `2 q`. We follow what the steps say about `x`: a state consists of the known values of
simple roots (as multiples `0`, `1`, `2` of `q`; the digit `3` stands for an unknown value) and of the differences for which nothing else is known than the value `2 q`. A table contains all states for each number of
steps, and the kernel checks that it is closed (`chkS`).

* `nrm_sat`: the state after one more step;
* `walk`: every chain leads to a state in the table.
-/

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1

/-! ### States -/

/-- The value of a vector. -/
def valL : List ℕ → List ℤ → ℤ
  | a :: d, y :: X => a * y + valL d X
  | _, _ => 0

/-- The known values are correct. -/
def SatK (q : ℤ) : List ℕ → List ℤ → Prop
  | [], [] => True
  | k :: kn, y :: X => (k ≠ 3 → y = k * q) ∧ SatK q kn X
  | _, _ => False

/-- A vector of the right length, such that the simple roots which occur have values `≥ 0`. -/
def Good : List ℕ → List ℤ → Prop
  | [], [] => True
  | a :: d, y :: X => (a ≠ 0 → 0 ≤ y) ∧ Good d X
  | _, _ => False

/-- The known part of the value. -/
def valK : List ℕ → List ℕ → ℕ
  | k :: kn, a :: d => (if k = 3 then 0 else a * k) + valK kn d
  | _, _ => 0

/-- The unknown part of the value. -/
def rest : List ℕ → List ℕ → List ℤ → ℤ
  | k :: kn, a :: d, y :: X => (if k = 3 then a * y else 0) + rest kn d X
  | _, _, _ => 0

/-- The number of simple roots with an unknown value. -/
def cntU : List ℕ → List ℕ → ℕ
  | k :: kn, a :: d => (if k = 3 ∧ a ≠ 0 then 1 else 0) + cntU kn d
  | _, _ => 0

/-- The sum of the coefficients of the simple roots with an unknown value. -/
def coefU : List ℕ → List ℕ → ℕ
  | k :: kn, a :: d => (if k = 3 then a else 0) + coefU kn d
  | _, _ => 0

/-- New values for the simple roots with an unknown value. -/
def setU (b : ℕ) : List ℕ → List ℕ → List ℕ
  | k :: kn, a :: d => (if k = 3 ∧ a ≠ 0 then b else k) :: setU b kn d
  | kn, _ => kn

variable {q : ℤ}

theorem valL_eq : ∀ {kn d : List ℕ} {X : List ℤ}, SatK q kn X → Good d X → valL d X = valK kn d * q + rest kn d X
  | [], [], [], _, _ => by simp [valL, valK, rest]
  | k :: kn, a :: d, y :: X, h, h' => by
    have ih := valL_eq h.2 h'.2
    rw [valL, valK, rest, ih]
    split_ifs with hk
    · push_cast; ring
    · rw [h.1 hk]; push_cast; ring
  | [], _ :: _, [], _, h => h.elim
  | _ :: _, _, [], h, _ => h.elim
  | [], _, _ :: _, h, _ => h.elim
  | _ :: _, [], _ :: _, _, h => h.elim

theorem rest_nonneg : ∀ {kn d : List ℕ} {X : List ℤ}, SatK q kn X → Good d X → 0 ≤ rest kn d X
  | [], [], [], _, _ => le_rfl
  | k :: kn, a :: d, y :: X, h, h' => by
    have ih := rest_nonneg h.2 h'.2
    rw [rest]
    refine add_nonneg ?_ ih
    split_ifs
    · by_cases ha : a = 0
      · rw [ha]; simp
      · exact mul_nonneg (Int.natCast_nonneg _) (h'.1 ha)
    · exact le_rfl
  | [], _ :: _, [], _, h => h.elim
  | _ :: _, _, [], h, _ => h.elim
  | [], _, _ :: _, h, _ => h.elim
  | _ :: _, [], _ :: _, _, h => h.elim

theorem rest_eq_zero : ∀ {kn d : List ℕ} {X : List ℤ}, cntU kn d = 0 → rest kn d X = 0 ∧ coefU kn d = 0
  | k :: kn, a :: d, y :: X, h => by
    rw [cntU] at h
    obtain ⟨h1, h2⟩ := rest_eq_zero (kn := kn) (d := d) (X := X) (by omega)
    rw [rest, coefU, h1, h2]
    by_cases hk : k = 3
    · have ha : a = 0 := by by_contra ha; rw [ite_eq_left ⟨hk, ha⟩] at h; omega
      rw [ha]; simp
    · simp [hk]
  | k :: kn, a :: d, [], h => by
    rw [cntU] at h
    obtain ⟨-, h2⟩ := rest_eq_zero (kn := kn) (d := d) (X := []) (by omega)
    refine ⟨rfl, ?_⟩
    rw [coefU, h2]
    by_cases hk : k = 3
    · have ha : a = 0 := by by_contra ha; rw [ite_eq_left ⟨hk, ha⟩] at h; omega
      rw [ha]; simp
    · simp [hk]
  | [], _, _, _ => by simp [rest, coefU]
  | _ :: _, [], _, _ => by simp [rest, coefU]

theorem setU_zero : ∀ {kn d : List ℕ} {X : List ℤ}, SatK q kn X → Good d X → rest kn d X = 0 → SatK q (setU 0 kn d) X
  | [], [], [], _, _, _ => trivial
  | k :: kn, a :: d, y :: X, h, h', h0 => by
    have h1 := rest_nonneg h.2 h'.2
    rw [rest] at h0
    have h2 : 0 ≤ (if k = 3 then (a : ℤ) * y else 0) := by
      split_ifs
      · by_cases ha : a = 0
        · rw [ha]; simp
        · exact mul_nonneg (Int.natCast_nonneg _) (h'.1 ha)
      · exact le_rfl
    rw [setU]
    refine ⟨fun hk => ?_, setU_zero h.2 h'.2 (by omega)⟩
    split_ifs at hk ⊢ with h3
    · rw [ite_eq_left h3.1] at h0 h2
      have h4 : (a : ℤ) * y = 0 := by omega
      rw [(mul_eq_zero.1 h4).resolve_left (by exact_mod_cast h3.2)]; simp
    · exact h.1 hk
  | [], _ :: _, [], _, h, _ => h.elim
  | _ :: _, _, [], h, _, _ => h.elim
  | [], _, _ :: _, h, _, _ => h.elim
  | _ :: _, [], _ :: _, _, h, _ => h.elim

theorem setU_id : ∀ {kn d : List ℕ} {b : ℕ}, cntU kn d = 0 → setU b kn d = kn
  | k :: kn, a :: d, b, h => by
    rw [cntU] at h
    rw [setU, setU_id (by omega), ite_eq_right fun h1 => by rw [ite_eq_left h1] at h; omega]
  | [], _, _, _ => by simp [setU]
  | _ :: _, [], _, _ => by simp [setU]

theorem setU_one : ∀ {kn d : List ℕ} {X : List ℤ} {b : ℕ}, SatK q kn X → Good d X → cntU kn d = 1 → rest kn d X = coefU kn d * (b * q) → SatK q (setU b kn d) X
  | k :: kn, a :: d, y :: X, b, h, h', hc, h0 => by
    rw [cntU] at hc
    rw [setU]
    by_cases h3 : k = 3 ∧ a ≠ 0
    · rw [ite_eq_left h3] at hc
      obtain ⟨h4, h5⟩ := rest_eq_zero (kn := kn) (d := d) (X := X) (by omega)
      rw [rest, coefU, h4, h5, ite_eq_left h3.1, ite_eq_left h3.1, add_zero, add_zero] at h0
      rw [setU_id (by omega), ite_eq_left h3]
      exact ⟨fun _ => mul_left_cancel₀ (by exact_mod_cast h3.2) h0, h.2⟩
    · rw [ite_eq_right h3] at hc
      rw [ite_eq_right h3]
      refine ⟨h.1, setU_one h.2 h'.2 (by omega) ?_⟩
      rw [rest, coefU] at h0
      by_cases hk : k = 3
      · have ha : a = 0 := by by_contra ha; exact h3 ⟨hk, ha⟩
        rw [ha, hk] at h0; simpa using h0
      · simpa [hk] using h0
  | [], _, _, _, _, _, hc, _ => by simp [cntU] at hc
  | _ :: _, [], _, _, _, _, hc, _ => by simp [cntU] at hc
  | _ :: _, _, [], _, h, _, _, _ => h.elim

/-- The information in one difference: `none` is a contradiction, and `true` means that the difference has to be kept. -/
def one (kn d : List ℕ) : Option (List ℕ × Bool) :=
  if 2 < valK kn d then none
  else if cntU kn d = 0 then (if valK kn d = 2 then some (kn, false) else none)
  else if valK kn d = 2 then some (setU 0 kn d, false)
  else if cntU kn d = 1 ∧ (2 - valK kn d) % coefU kn d = 0 then some (setU ((2 - valK kn d) / coefU kn d) kn d, false)
  else some (kn, true)

theorem one_sat (hq : 0 < q) {kn d : List ℕ} {X : List ℤ} (h : SatK q kn X) (hd : Good d X) (hv : valL d X = 2 * q) : ∃ E, one kn d = some E ∧ SatK q E.1 X := by
  have h1 := valL_eq h hd
  have h2 := rest_nonneg h hd
  rw [hv] at h1
  have h3 : ¬ 2 < valK kn d := fun h3 => by
    have h4 : (3 : ℤ) ≤ valK kn d := by exact_mod_cast h3
    nlinarith
  rw [one, ite_eq_right h3]
  split_ifs with h4 h5 h5 h6
  · exact ⟨_, rfl, h⟩
  · exfalso
    rw [(rest_eq_zero (X := X) h4).1, add_zero] at h1
    exact h5 (by exact_mod_cast (mul_right_cancel₀ hq.ne' h1).symm)
  · refine ⟨_, rfl, setU_zero h hd ?_⟩
    rw [h5] at h1; push_cast at h1; linarith
  · refine ⟨_, rfl, setU_one h hd h6.1 ?_⟩
    have h7 := Nat.div_add_mod (2 - valK kn d) (coefU kn d)
    rw [h6.2, add_zero] at h7
    have h8 : ((coefU kn d * ((2 - valK kn d) / coefU kn d) : ℕ) : ℤ) = 2 - valK kn d := by rw [h7, Nat.cast_sub (by omega)]; rfl
    rw [← mul_assoc, ← Nat.cast_mul, h8]; linarith
  · exact ⟨_, rfl, h⟩

/-- One pass through the list of differences. -/
def pass : List ℕ → List (List ℕ) → Option (List ℕ × List (List ℕ))
  | kn, [] => some (kn, [])
  | kn, d :: res => match one kn d with
    | none => none
    | some (kn', keep) => match pass kn' res with
      | none => none
      | some (kn'', out) => some (kn'', if keep then d :: out else out)

/-- The state is correct. -/
def Sat (q : ℤ) (E : List ℕ × List (List ℕ)) (X : List ℤ) : Prop := SatK q E.1 X ∧ ∀ d ∈ E.2, Good d X ∧ valL d X = 2 * q

theorem pass_sat (hq : 0 < q) {X : List ℤ} : ∀ {res : List (List ℕ)} {kn : List ℕ}, SatK q kn X → (∀ d ∈ res, Good d X ∧ valL d X = 2 * q) → ∃ E, pass kn res = some E ∧ Sat q E X
  | [], kn, h, _ => ⟨_, rfl, h, by simp⟩
  | d :: res, kn, h, hr => by
    obtain ⟨⟨kn', keep⟩, h1, h2⟩ := one_sat hq h (hr d (by simp)).1 (hr d (by simp)).2
    obtain ⟨⟨kn'', out⟩, h3, h4, h5⟩ := pass_sat hq h2 fun u hu => hr u (List.mem_cons_of_mem _ hu)
    refine ⟨(kn'', if keep then d :: out else out), by rw [pass, h1]; simp only [h3], h4, fun u hu => ?_⟩
    change u ∈ (if keep = true then d :: out else out) at hu
    split_ifs at hu
    · rcases List.mem_cons.1 hu with rfl | hu
      · exact hr u (by simp)
      · exact h5 u hu
    · exact h5 u hu

/-- The code of a difference. -/
def codeD : List ℕ → ℕ
  | [] => 0
  | a :: d => a + 8 * codeD d

/-- Insertion of a difference. -/
def ins (d : List ℕ) : List (List ℕ) → List (List ℕ)
  | [] => [d]
  | e :: res => if codeD d = codeD e then e :: res else if codeD d < codeD e then d :: e :: res else e :: ins d res

theorem mem_ins {d u : List ℕ} : ∀ {res : List (List ℕ)}, u ∈ ins d res → u = d ∨ u ∈ res
  | [], h => by simpa [ins] using h
  | e :: res, h => by
    rw [ins] at h
    split_ifs at h
    · exact .inr h
    · simpa using h
    · rcases List.mem_cons.1 h with rfl | h
      · exact .inr (by simp)
      · exact (mem_ins h).imp id fun h => by simp [h]

/-- Several passes. -/
def passes : ℕ → List ℕ × List (List ℕ) → Option (List ℕ × List (List ℕ))
  | 0, E => some E
  | n + 1, E => match pass E.1 E.2 with
    | none => none
    | some E' => passes n E'

theorem passes_sat (hq : 0 < q) {X : List ℤ} (n : ℕ) : ∀ {E : List ℕ × List (List ℕ)}, Sat q E X → ∃ E', passes n E = some E' ∧ Sat q E' X := by
  induction n with
  | zero => exact fun {E} h => ⟨E, rfl, h⟩
  | succ n ih =>
    intro E h
    obtain ⟨E', h1, h2⟩ := pass_sat hq h.1 h.2
    obtain ⟨E'', h3, h4⟩ := ih h2
    exact ⟨E'', by rw [passes, h1]; exact h3, h4⟩

/-- The state after one more step. -/
def nrm (E : List ℕ × List (List ℕ)) (d : List ℕ) : Option (List ℕ × List (List ℕ)) := passes 4 (E.1, ins d E.2)

theorem nrm_sat (hq : 0 < q) {X : List ℤ} {E : List ℕ × List (List ℕ)} {d : List ℕ} (h : Sat q E X) (hd : Good d X) (hv : valL d X = 2 * q) : ∃ E', nrm E d = some E' ∧ Sat q E' X :=
  passes_sat hq 4 ⟨h.1, fun u hu => by
    rcases mem_ins hu with rfl | hu
    · exact ⟨hd, hv⟩
    · exact h.2 u hu⟩

/-! ### Codes -/

/-- The first `n` digits. -/
def digs (b : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, c => c % b :: digs b n (c / b)

/-- The code of the known values. -/
def codeK : List ℕ → ℕ
  | [] => 0
  | a :: d => a + 4 * codeK d

/-- The code of a list of differences of length `8`. -/
def codeR : List (List ℕ) → ℕ
  | [] => 0
  | d :: res => codeD d + 16777216 * codeR res

/-- The code of a state. -/
def enc (E : List ℕ × List (List ℕ)) : ℕ := codeK E.1 + 65536 * codeR E.2

/-- The list of differences with a given code. -/
def decR : ℕ → ℕ → List (List ℕ)
  | 0, _ => []
  | n + 1, c => if c = 0 then [] else digs 8 8 (c % 16777216) :: decR n (c / 16777216)

/-- The state with a given code. -/
def dec (c : ℕ) : List ℕ × List (List ℕ) := (digs 4 8 (c % 65536), decR 12 (c / 65536))

/-! ### Tables -/

/-- A layer of a table: the states for the first vector and the last vector of the chain. -/
abbrev Layer := List (List ℕ × List ℕ × List ℕ)

/-- The states for given vectors. -/
def look : Layer → List ℕ → List ℕ → List ℕ
  | [], _, _ => []
  | (a, b, cs) :: L, l₀, l => if a = l₀ ∧ b = l then cs else look L l₀ l

theorem mem_look : ∀ {L : Layer} {l₀ l : List ℕ} {e : ℕ}, e ∈ look L l₀ l → ∃ cs, (l₀, l, cs) ∈ L ∧ e ∈ cs
  | [], _, _, _, h => by simp [look] at h
  | (a, b, cs) :: L, l₀, l, e, h => by
    rw [look] at h
    split_ifs at h with h1
    · obtain ⟨rfl, rfl⟩ := h1; exact ⟨cs, by simp, h⟩
    · obtain ⟨cs', h2, h3⟩ := mem_look h
      exact ⟨cs', by simp [h2], h3⟩

/-- No coefficient decreases. -/
def leB : List ℕ → List ℕ → Bool
  | a :: l, b :: m => decide (a ≤ b) && leB l m
  | [], [] => true
  | _, _ => false

/-- The difference. -/
def sb : List ℕ → List ℕ → List ℕ
  | a :: l, b :: m => (b - a) :: sb l m
  | _, _ => []

/-- The table is closed under one step. Here `rem` is the number of the steps which are left after this one, and `M` is a bound for the height of the last vector. -/
def chkS (S : List (List ℕ)) (rem M : ℕ) (L L' : Layer) : Bool :=
  L.all fun t => S.all fun m => !(leB t.2.1 m && decide (t.2.1.sum < m.sum) && decide (m.sum + rem ≤ M)) ||
    t.2.2.all fun e => match nrm (dec e) (sb t.2.1 m) with
      | none => true
      | some E => (look L' t.1 m).contains (enc E) && decide (dec (enc E) = E)

theorem good_sb : ∀ {l m : List ℕ} {X : List ℤ}, leB l m = true → l.length = X.length → (∀ s : ℕ, l.getD s 0 ≠ m.getD s 0 → 0 ≤ X.getD s 0) → Good (sb l m) X ∧ valL (sb l m) X = valL m X - valL l X
  | [], [], [], _, _, _ => ⟨trivial, by simp [sb, valL]⟩
  | a :: l, b :: m, y :: X, h, hl, h0 => by
    rw [leB, Bool.and_eq_true, decide_eq_true_iff] at h
    obtain ⟨h1, h2⟩ := good_sb h.2 (by simpa using hl) fun s hs => by simpa using h0 (s + 1) (by simpa using hs)
    refine ⟨⟨fun ha => by simpa using h0 0 (by simp; omega), h1⟩, ?_⟩
    rw [sb, valL, valL, valL, h2, Nat.cast_sub h.1]; ring
  | [], _ :: _, _, h, _, _ => by simp [leB] at h
  | _ :: _, [], _, h, _, _ => by simp [leB] at h
  | [], [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, _ :: _, [], _, hl, _ => by simp at hl

theorem sum_lt : ∀ {l m : List ℕ}, leB l m = true → l ≠ m → l.sum < m.sum
  | [], [], _, h => absurd rfl h
  | a :: l, b :: m, h, hne => by
    rw [leB, Bool.and_eq_true, decide_eq_true_iff] at h
    rw [List.sum_cons, List.sum_cons]
    by_cases hlm : l = m
    · have : a ≠ b := fun hab => hne (by rw [hab, hlm])
      rw [hlm]; omega
    · have := sum_lt h.2 hlm; omega
  | [], _ :: _, h, _ => by simp [leB] at h
  | _ :: _, [], h, _ => by simp [leB] at h

/-- **Every chain leads to a state in the table.** -/
theorem walk (hq : 0 < q) {S : List (List ℕ)} {N M : ℕ} {tb : ℕ → Layer} {X : List ℤ} (hlen : ∀ l ∈ S, l.length = X.length) (h0 : ∀ l ∈ S, l.sum + N ≤ M → ∃ e ∈ look (tb 0) l l, Sat q (dec e) X)
    (hs : ∀ s < N, chkS S (N - 1 - s) M (tb s) (tb (s + 1)) = true) {c : ℕ → List ℕ} (hc : ∀ s ≤ N, c s ∈ S)
    (hst : ∀ s < N, leB (c s) (c (s + 1)) = true ∧ (∀ t : ℕ, (c s).getD t 0 ≠ (c (s + 1)).getD t 0 → 0 ≤ X.getD t 0) ∧ valL (c (s + 1)) X = valL (c s) X + 2 * q) (hM : (c N).sum ≤ M) :
    ∃ e ∈ look (tb N) (c 0) (c N), Sat q (dec e) X := by
  have hlt : ∀ s < N, (c s).sum < (c (s + 1)).sum := fun s h => sum_lt (hst s h).1 fun h1 => by
    have := (hst s h).2.2; rw [h1] at this; omega
  have hht : ∀ n s, s + n = N → (c s).sum + n ≤ (c N).sum := fun n => by
    induction n with
    | zero => rintro s rfl; exact le_rfl
    | succ n ih => intro s h; have := ih (s + 1) (by omega); have := hlt s (by omega); omega
  suffices h : ∀ s ≤ N, ∃ e ∈ look (tb s) (c 0) (c s), Sat q (dec e) X from h N le_rfl
  intro s
  induction s with
  | zero => intro _; exact h0 _ (hc 0 (Nat.zero_le _)) ((hht N 0 (by omega)).trans hM)
  | succ s ih =>
    intro hsN
    obtain ⟨e, he, hE⟩ := ih (by omega)
    obtain ⟨cs, h1, h2⟩ := mem_look he
    obtain ⟨h3, h4, h5⟩ := hst s hsN
    obtain ⟨h6, h7⟩ := good_sb h3 (hlen _ (hc s (by omega))) h4
    obtain ⟨E, h8, h9⟩ := nrm_sat hq hE h6 (by rw [h7, h5]; ring)
    have h10 := List.all_eq_true.1 (List.all_eq_true.1 (hs s hsN) _ h1) _ (hc (s + 1) hsN)
    have h11 := hht (N - 1 - s) (s + 1) (by omega)
    simp only [h3, decide_eq_true (hlt s hsN), decide_eq_true (h11.trans hM), Bool.and_self, Bool.not_true, Bool.false_or] at h10
    have h12 := List.all_eq_true.1 h10 e h2
    rw [h8] at h12
    simp only [Bool.and_eq_true, decide_eq_true_iff, List.contains_iff_mem] at h12
    exact ⟨enc E, h12.1, by rw [h12.2]; exact h9⟩

/-- The states at the end. -/
def chkF (L : Layer) (fin : List (List ℕ × ℕ)) : Bool := L.all fun t => t.2.2.all fun e => fin.contains (t.1, e)

theorem mem_fin {L : Layer} {fin : List (List ℕ × ℕ)} (h : chkF L fin = true) {l₀ l : List ℕ} {e : ℕ} (he : e ∈ look L l₀ l) : (l₀, e) ∈ fin := by
  obtain ⟨cs, h1, h2⟩ := mem_look he
  simpa using List.all_eq_true.1 (List.all_eq_true.1 h _ h1) e h2

end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
