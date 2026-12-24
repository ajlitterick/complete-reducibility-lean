/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.Char.Exclude
import CompleteReducibility.SerreRankBound.E8Eleven.CheckA
import CompleteReducibility.SerreRankBound.E8Eleven.CheckD

/-!
# The finite computation for `E₈` in characteristic `11`: the meaning of the tests

* `run_sound`: the test `run` covers all lists with entries in `{0, 1, 2}`.
* `exists_leaf`: a chain of roots gives a pair `(S, k)`, values `ts`, and a progression.
* `cert_false`: a correct certificate excludes the values.
-/

set_option linter.unusedSectionVars false

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1
namespace Eleven

/-! ### Lists -/

theorem fill_key_keep {α : Type*} : ∀ {S : List Bool} {l : List α}, S.length = l.length → fill S (key S l) (keep S l) = l
  | [], [], _ => rfl
  | true :: S, x :: l, h => by rw [key, keep, fill, fill_key_keep (by simpa using h)]
  | false :: S, x :: l, h => by rw [key, keep, fill, fill_key_keep (by simpa using h)]

theorem dotL_split : ∀ {S : List Bool} {l m : List ℤ}, S.length = l.length → l.length = m.length → dotL l m = dotL (key S l) (key S m) + dotL (keep S l) (keep S m)
  | [], [], [], _, _ => rfl
  | true :: S, x :: l, y :: m, h, h' => by rw [key, key, keep, keep, dotL, dotL, dotL_split (S := S) (by simpa using h) (by simpa using h'), add_assoc]
  | false :: S, x :: l, y :: m, h, h' => by rw [key, key, keep, keep, dotL, dotL, dotL_split (S := S) (by simpa using h) (by simpa using h')]; ring

theorem dotL_cast : ∀ l m : List ℕ, dotL (castL l) (castL m) = (dotN l m : ℕ)
  | [], _ => by simp [castL, dotL, dotN]
  | _ :: _, [] => by simp [castL, dotL, dotN]
  | x :: l, y :: m => by
    have := dotL_cast l m
    simp only [castL, List.map_cons, dotL, dotN] at this ⊢
    rw [this]; push_cast; rfl

theorem key_map {α β : Type*} (f : α → β) : ∀ (S : List Bool) (l : List α), key S (l.map f) = (key S l).map f
  | [], _ => by simp [key]
  | true :: S, [] => rfl
  | false :: S, [] => rfl
  | true :: S, x :: l => by simp only [List.map_cons, key, key_map f S l]
  | false :: S, x :: l => by simp only [List.map_cons, key, key_map f S l]

theorem keep_map {α β : Type*} (f : α → β) : ∀ (S : List Bool) (l : List α), keep S (l.map f) = (keep S l).map f
  | [], _ => by simp [keep]
  | true :: S, [] => rfl
  | false :: S, [] => rfl
  | true :: S, x :: l => by simp only [List.map_cons, keep, keep_map f S l]
  | false :: S, x :: l => by simp only [List.map_cons, keep, keep_map f S l]

theorem key_congr {α : Type*} (d : α) : ∀ {S : List Bool} {l l' : List α}, S.length = l.length → l.length = l'.length →
    (key S l = key S l' ↔ ∀ i : ℕ, S.getD i false = true → l.getD i d = l'.getD i d)
  | [], [], [], _, _ => by simp
  | true :: S, x :: l, y :: l', h, h' => by
    rw [key, key, List.cons.injEq, key_congr d (S := S) (by simpa using h) (by simpa using h')]
    constructor
    · rintro ⟨rfl, h1⟩ (_ | i) hi
      · rfl
      · simpa using h1 i (by simpa using hi)
    · exact fun h1 => ⟨by simpa using h1 0 rfl, fun i hi => by simpa using h1 (i + 1) (by simpa using hi)⟩
  | false :: S, x :: l, y :: l', h, h' => by
    rw [key, key, key_congr d (S := S) (by simpa using h) (by simpa using h')]
    constructor
    · rintro h1 (_ | i) hi
      · simp at hi
      · simpa using h1 i (by simpa using hi)
    · exact fun h1 i hi => by simpa using h1 (i + 1) (by simpa using hi)

theorem key_eq_pos {α : Type*} (d : α) (l : List α) : ∀ (S : List Bool) (n : ℕ), n + S.length = l.length → key S (l.drop n) = (pos n S).map (l.getD · d)
  | [], n, _ => by simp [key, pos]
  | s :: S, n, h => by
    have h1 : n < l.length := by rw [List.length_cons] at h; omega
    have h2 := key_eq_pos d l S (n + 1) (by rw [List.length_cons] at h; omega)
    rw [List.drop_eq_getElem_cons h1]
    cases s
    · rw [key, pos, h2]
    · rw [key, pos, h2, List.map_cons, List.getD_eq_getElem _ _ h1]

theorem eq_of_eqL : ∀ {l m : List ℕ}, eqL l m = true → l = m
  | [], [], _ => rfl
  | x :: l, y :: m, h => by
    rw [eqL, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, eq_of_eqL h.2]

/-- The state contains the number `v` with the label `l`. -/
def Rep (st : List (List ℕ × ℕ)) (l : List ℕ) (v : ℕ) : Prop := ∃ m, (l, m) ∈ st ∧ m.testBit v = true

theorem rep_ins {l l' : List ℕ} {m v : ℕ} : ∀ {s : List (List ℕ × ℕ)}, Rep ((l, m) :: s) l' v → Rep (ins l m s) l' v
  | [], h => h
  | (l₁, m₁) :: s, ⟨n, h, h'⟩ => by
    rw [ins]
    cases he : eqL l l₁
    · simp only [Bool.cond_false]
      rcases List.mem_cons.1 h with h1 | h1
      · obtain ⟨n', h2, h3⟩ := rep_ins (l := l) (m := m) (s := s) ⟨n, by rw [h1]; exact List.mem_cons_self, h'⟩
        exact ⟨n', List.mem_cons_of_mem _ h2, h3⟩
      · rcases List.mem_cons.1 h1 with h1 | h1
        · exact ⟨n, by rw [h1]; exact List.mem_cons_self, h'⟩
        · obtain ⟨n', h2, h3⟩ := rep_ins (l := l) (m := m) (s := s) ⟨n, List.mem_cons_of_mem _ h1, h'⟩
          exact ⟨n', List.mem_cons_of_mem _ h2, h3⟩
    · simp only [Bool.cond_true]
      have h0 := eq_of_eqL he
      rcases List.mem_cons.1 h with h1 | h1
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
        exact ⟨n ||| m₁, by rw [h0]; exact List.mem_cons_self, by rw [Nat.testBit_or, h', Bool.true_or]⟩
      · rcases List.mem_cons.1 h1 with h1 | h1
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
          exact ⟨m ||| n, List.mem_cons_self, by rw [Nat.testBit_or, h', Bool.or_true]⟩
        · exact ⟨n, List.mem_cons_of_mem _ h1, h'⟩

theorem rep_cons {st : List (List ℕ × ℕ)} {l : List ℕ} {v : ℕ} {l' : List ℕ} {m : ℕ} (h : Rep st l v) : Rep ((l', m) :: st) l v :=
  h.imp fun _ h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩

theorem rep_stp {t x v : ℕ} {l : List ℕ} : ∀ {st : List (List ℕ × ℕ)}, Rep st (x :: l) v → Rep (stp t st) l (v + x * t)
  | [], ⟨_, h, _⟩ => by simp at h
  | ([], m) :: s, ⟨n, h, h'⟩ => by
    rw [stp]
    exact rep_ins (rep_cons (rep_stp ⟨n, by simpa using h, h'⟩))
  | (y :: l₁, m) :: s, ⟨n, h, h'⟩ => by
    rw [stp]
    refine rep_ins ?_
    rcases List.mem_cons.1 h with h1 | h1
    · simp only [Prod.mk.injEq, List.cons.injEq] at h1
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h1
      exact ⟨_, List.mem_cons_self, by rw [Nat.testBit_shiftLeft]; simp [h']⟩
    · exact rep_cons (rep_stp ⟨n, h1, h'⟩)

theorem testBit_uni {l : List ℕ} {v : ℕ} : ∀ {st : List (List ℕ × ℕ)}, Rep st l v → (uni st).testBit v = true
  | [], ⟨_, h, _⟩ => by simp at h
  | (l₁, m) :: s, ⟨n, h, h'⟩ => by
    rw [uni, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.1 h with h1 | h1
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1; exact .inl h'
    · exact .inr (testBit_uni ⟨n, h1, h'⟩)

theorem rep_st0 {l : List ℕ} : ∀ {R : List (List ℕ)}, l ∈ R → Rep (st0 R) l 0
  | l₁ :: R, h => by
    rw [st0]
    refine rep_ins ?_
    rcases List.mem_cons.1 h with rfl | h1
    · exact ⟨1, List.mem_cons_self, rfl⟩
    · exact rep_cons (rep_st0 h1)

theorem run_sound : ∀ (n : ℕ) (st : List (List ℕ × ℕ)) (f : List ℕ → ℕ → Bool), run n st f = true → ∀ ts : List ℕ, ts.length = n → (∀ t ∈ ts, t ≤ 2) →
    ∃ m, f ts m = true ∧ ∀ l v, l.length = n → Rep st l v → m.testBit (v + dotN l ts) = true
  | 0, st, f, h, ts, hl, _ => by
    rw [List.length_eq_zero_iff.1 hl]
    exact ⟨_, h, fun l v hl hr => by rw [List.length_eq_zero_iff.1 hl, show dotN [] [] = 0 from rfl, add_zero]; exact testBit_uni hr⟩
  | n + 1, st, f, h, ts, hl, h2 => by
    obtain ⟨t, ts, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    rw [run, Bool.and_eq_true, Bool.and_eq_true] at h
    have key : ∀ t : ℕ, run n (stp t st) (fun ts m => f (t :: ts) m) = true → ∃ m, f (t :: ts) m = true ∧ ∀ l v, l.length = n + 1 → Rep st l v → m.testBit (v + dotN l (t :: ts)) = true := fun t ht => by
      obtain ⟨m, h3, h4⟩ := run_sound n _ _ ht ts (by simpa using hl) fun x hx => h2 x (List.mem_cons_of_mem _ hx)
      refine ⟨m, h3, fun l v hl hr => ?_⟩
      obtain ⟨x, l, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
      rw [dotN, ← add_assoc]
      exact h4 l _ (by simpa using hl) (rep_stp hr)
    have h3 := h2 t List.mem_cons_self
    interval_cases t
    · exact key 0 h.1
    · exact key 1 h.2.1
    · exact key 2 h.2.2

theorem prog_testBit {m b : ℕ} (h0 : ∀ t < 10, m.testBit (b + 2 * t) = true) : (prog m).testBit b = true := by
  simp only [prog, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · exact h0 0 (by norm_num)
  · have := h0 1 (by norm_num); rwa [show b + 2 * 1 = 2 + b by ring] at this
  · have := h0 2 (by norm_num); rwa [show b + 2 * 2 = 4 + b by ring] at this
  · have := h0 3 (by norm_num); rwa [show b + 2 * 3 = 2 + (4 + b) by ring] at this
  · have := h0 4 (by norm_num); rwa [show b + 2 * 4 = 8 + b by ring] at this
  · have := h0 5 (by norm_num); rwa [show b + 2 * 5 = 2 + (8 + b) by ring] at this
  · have := h0 6 (by norm_num); rwa [show b + 2 * 6 = 4 + (8 + b) by ring] at this
  · have := h0 7 (by norm_num); rwa [show b + 2 * 7 = 2 + (4 + (8 + b)) by ring] at this
  · have := h0 8 (by norm_num); rwa [show b + 2 * 8 = 16 + b by ring] at this
  · have := h0 9 (by norm_num); rwa [show b + 2 * 9 = 2 + (16 + b) by ring] at this

theorem length_keep {α : Type*} : ∀ {S : List Bool} {l : List α}, S.length = l.length → (keep S l).length = nk S
  | [], [], _ => rfl
  | true :: S, _ :: l, h => by rw [keep, length_keep (by simpa using h)]; simp [nk]
  | false :: S, _ :: l, h => by rw [keep, List.length_cons, length_keep (by simpa using h)]; simp [nk]

theorem sum_posE8 : ∀ l ∈ posE8, l.sum ≤ 29 ∧ l.length = 8 := by decide +kernel

/-- The meaning of the test. -/
theorem run_rows {S : List Bool} (hS : S.length = 8) {k : List ℕ} {f : List ℕ → ℕ → Bool} (h : run (nk S) (st0 (rowsOf S k)) f = true) {ts : List ℕ} (hl : ts.length = nk S) (h2 : ∀ t ∈ ts, t ≤ 2) {b : ℕ}
    (hb : ∀ t < 10, b + 2 * t ∈ (rowsOf S k).map fun l => dotN l ts) : ∃ m, f ts m = true ∧ Nat.beq (prog m) 0 = false := by
  obtain ⟨m, h3, h4⟩ := run_sound _ _ _ h ts hl h2
  refine ⟨m, h3, ?_⟩
  have h5 : (prog m).testBit b = true := prog_testBit fun t ht => by
    obtain ⟨l, h5, h6⟩ := List.mem_map.1 (hb t ht)
    rw [← h6, ← zero_add (dotN l ts)]
    refine h4 l 0 ?_ (rep_st0 h5)
    obtain ⟨m, h7, rfl⟩ := List.mem_map.1 h5
    exact length_keep (hS.trans (sum_posE8 m (List.mem_filter.1 h7).1).2.symm)
  rw [Bool.eq_false_iff]
  intro h6
  rw [Nat.eq_of_beq_eq_true h6, Nat.zero_testBit] at h5; cases h5

theorem full_sound {S : List Bool} (hS : S.length = 8) {k : List ℕ} {f : List ℕ → List ℕ → Bool} (h : full S k f = true) {ts : List ℕ} (hl : ts.length = nk S) (h2 : ∀ t ∈ ts, t ≤ 2) {b : ℕ}
    (hb : ∀ t < 10, b + 2 * t ∈ (rowsOf S k).map fun l => dotN l ts) : f ts ((rowsOf S k).map fun l => dotN l ts) = true := by
  obtain ⟨m, h3, h4⟩ := run_rows hS h hl h2 hb
  rwa [h4, Bool.false_or] at h3

theorem dotN_addL : ∀ a b ts : List ℕ, dotN (addL a b) ts = dotN a ts + dotN b ts
  | [], b, ts => by cases b <;> simp [addL, dotN]
  | x :: a, [], ts => by simp [addL, dotN]
  | x :: a, y :: b, [] => by simp [addL, dotN]
  | x :: a, y :: b, t :: ts => by rw [addL, dotN, dotN, dotN, dotN_addL a b ts]; ring

theorem dotN_cols (ts : List ℕ) : ∀ R : List (List ℕ), dotN (cols R) ts = (R.map fun l => dotN l ts).sum
  | [] => by simp [cols, dotN]
  | l :: R => by rw [cols, dotN_addL, dotN_cols ts R, List.map_cons, List.sum_cons]

theorem full'_sound {S : List Bool} (hS : S.length = 8) {k : List ℕ} {f : List ℕ → List ℕ → Bool} (h : full' S k f = true) {ts : List ℕ} (hl : ts.length = nk S) (h2 : ∀ t ∈ ts, t ≤ 2) {b : ℕ}
    (hb : ∀ t < 10, b + 2 * t ∈ (rowsOf S k).map fun l => dotN l ts) (hs : ((rowsOf S k).map fun l => dotN l ts).sum = ((rowsOf S k).map fun l => dotN l ts).length * (20 + b)) :
    f ts ((rowsOf S k).map fun l => dotN l ts) = true := by
  obtain ⟨m, h3, h4⟩ := run_rows hS h hl h2 hb
  rw [List.length_map] at hs
  have h5 : Nat.beq (dotN (cols (rowsOf S k)) ts % (rowsOf S k).length) 0 = true := by rw [dotN_cols, hs, Nat.mul_mod_right]; rfl
  rwa [h4, Bool.false_or, h5, Bool.not_true, Bool.false_or] at h3

theorem testBit_bits {v : ℕ} : ∀ {l : List ℕ}, v ∈ l → (bits l).testBit v = true
  | x :: l, h => by
    rw [bits, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.1 h with rfl | h
    · exact .inl (Nat.testBit_two_pow_self)
    · exact .inr (testBit_bits h)

theorem mem_progB {vs : List ℕ} {b : ℕ} (hb : b < 64) (h : ∀ t < 10, b + 2 * t ∈ vs) : b ∈ progB vs := by
  have h0 : ∀ t < 10, (bits vs).testBit (b + 2 * t) = true := fun t ht => testBit_bits (h t ht)
  exact List.mem_filter.2 ⟨List.mem_range.2 hb, prog_testBit h0⟩

theorem leL_of : ∀ {l m : List ℕ}, l.length = m.length → (∀ s : ℕ, l.getD s 0 ≤ m.getD s 0) → leL l m = true
  | [], [], _, _ => rfl
  | x :: l, y :: m, h, h' => by
    rw [leL, Bool.and_eq_true, decide_eq_true_iff]
    exact ⟨by simpa using h' 0, leL_of (by simpa using h) fun s => by simpa using h' (s + 1)⟩

theorem mem_subs : ∀ {S : List Bool} {l m : List ℕ}, S.length = l.length → l.length = m.length → (∀ i : ℕ, S.getD i false = true → l.getD i 0 = m.getD i 0) → S ∈ subs l m
  | [], [], [], _, _, _ => by simp [subs]
  | s :: S, x :: l, y :: m, h, h', h2 => by
    have h3 : S ∈ subs l m := mem_subs (by simpa using h) (by simpa using h') fun i hi => by simpa using h2 (i + 1) (by simpa using hi)
    rw [subs]
    split_ifs with hxy
    · rw [List.mem_flatMap]; exact ⟨S, h3, by cases s <;> simp⟩
    · rw [List.mem_map]
      refine ⟨S, h3, ?_⟩
      cases s
      · rfl
      · exact absurd (by simpa using h2 0 rfl) hxy

theorem dotN_le : ∀ {l ts : List ℕ}, (∀ t ∈ ts, t ≤ 2) → dotN l ts ≤ 2 * l.sum
  | [], _, _ => by simp [dotN]
  | _ :: _, [], _ => by simp [dotN]
  | x :: l, t :: ts, h => by
    have h1 := dotN_le (l := l) fun t ht => h t (List.mem_cons_of_mem _ ht)
    have h2 := h t List.mem_cons_self
    rw [dotN, List.sum_cons]
    nlinarith

theorem keep_sum_le : ∀ (S : List Bool) (l : List ℕ), (keep S l).sum ≤ l.sum
  | [], _ => by simp [keep]
  | true :: S, [] => by simp [keep]
  | false :: S, [] => by simp [keep]
  | true :: S, x :: l => by rw [keep, List.sum_cons]; exact (keep_sum_le S l).trans (Nat.le_add_left _ _)
  | false :: S, x :: l => by rw [keep, List.sum_cons, List.sum_cons]; exact Nat.add_le_add_left (keep_sum_le S l) _

theorem mem_keep {α : Type*} (d : α) : ∀ {S : List Bool} {l : List α} {x : α}, S.length = l.length → x ∈ keep S l → ∃ i < l.length, S.getD i false = false ∧ x = l.getD i d
  | [], _, _, _, h => by simp [keep] at h
  | true :: S, [], _, h, _ => by simp at h
  | false :: S, [], _, h, _ => by simp at h
  | true :: S, y :: l, x, h, hx => by
    obtain ⟨i, h0, h1, h2⟩ := mem_keep d (S := S) (l := l) (by simpa using h) hx
    exact ⟨i + 1, by simpa using h0, by simpa using h1, by simpa using h2⟩
  | false :: S, y :: l, x, h, hx => by
    rw [keep, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨0, by simp, rfl, rfl⟩
    · obtain ⟨i, h0, h1, h2⟩ := mem_keep d (S := S) (l := l) (by simpa using h) hx
      exact ⟨i + 1, by simpa using h0, by simpa using h1, by simpa using h2⟩

theorem getD_castL (l : List ℕ) (s : ℕ) : (castL l).getD s 0 = ((l.getD s 0 : ℕ) : ℤ) := by
  rw [castL, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[s]? <;> rfl

theorem mem_pos_of_nonneg : ∀ l ∈ Z8, (∀ s : Fin 8, 0 ≤ l.getD s 0) → ∃ m ∈ posE8, castL m = l := by decide +kernel

theorem Z8_eq : Z8 = posE8.map castL ++ posE8.map fun m => m.map fun n : ℕ => -(n : ℤ) := by decide +kernel

theorem castL_mem {m : List ℕ} (h : m ∈ posE8) : castL m ∈ Z8 := by rw [Z8_eq]; exact List.mem_append_left _ (List.mem_map.2 ⟨m, h, rfl⟩)

theorem castL_inj {l m : List ℕ} (h : castL l = castL m) : l = m := List.map_injective_iff.2 Nat.cast_injective h

/-! ### Chains -/

section Chain
variable {X e : Fin 8 → ℤ} {A : Finset (Fin 8)} (he : ∀ s, s ∉ A → 0 ≤ e s) (hX : ∀ s, s ∉ A → e s = 0 → 0 ≤ X s)

/-- The simple roots which do not occur in the steps. -/
def Out (X e : Fin 8 → ℤ) (A : Finset (Fin 8)) (s : Fin 8) : Prop := s ∈ A ∨ e s ≠ 0 ∨ 2 < X s

instance : DecidablePred (Out X e A) := fun _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _))

include he hX

theorem rstep_spec {l l' : List ℤ} (h : RStep X e A l l') : (∀ s : Fin 8, l.getD s 0 ≤ l'.getD s 0) ∧ (∀ s, Out X e A s → l'.getD s 0 = l.getD s 0) ∧ val X l' = val X l + 2 ∧
    1 ≤ ∑ s : Fin 8, (l'.getD s 0 - l.getD s 0) := by
  obtain ⟨r, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨h6, h7, h8⟩ := pos_of he hX h1 h2 h3 (by rw [h4]; norm_num)
  refine ⟨fun s => by rw [h5]; have := h6 s; omega, fun s hs => ?_, ?_, ?_⟩
  · rw [h5]
    have : r.getD s 0 = 0 := by
      rcases hs with hs | hs | hs
      · exact h2 s hs
      · exact h7 s hs
      · by_contra h9; have := h8 s h9; omega
    omega
  · rw [← h4, val, val, val, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by rw [h5]; ring
  · obtain ⟨s, hs⟩ := ne_zero_Z8 r h1
    have h9 := Finset.single_le_sum (fun t _ => h6 t) (Finset.mem_univ s)
    simp only [h5, add_sub_cancel_left]
    have := h6 s; omega

theorem reach_spec (n : ℕ) : ∀ {l l' : List ℤ}, l' ∈ Z8 → Reach (fun l l' => l ∈ Z8 ∧ RStep X e A l l') n l l' →
    (∀ s : Fin 8, l.getD s 0 ≤ l'.getD s 0) ∧ (∀ s, Out X e A s → l'.getD s 0 = l.getD s 0) ∧ (n : ℤ) ≤ ∑ s : Fin 8, (l'.getD s 0 - l.getD s 0) ∧
    ∀ t ≤ n, ∃ m ∈ Z8, (∀ s : Fin 8, l.getD s 0 ≤ m.getD s 0) ∧ (∀ s, Out X e A s → m.getD s 0 = l.getD s 0) ∧ val X m = val X l + 2 * t := by
  induction n with
  | zero =>
    rintro l _ hl rfl
    exact ⟨fun _ => le_rfl, fun _ _ => rfl, by simp, fun t ht => ⟨l, hl, fun _ => le_rfl, fun _ _ => rfl, by rw [Nat.le_zero.1 ht]; simp⟩⟩
  | succ n ih =>
    rintro l l' hl ⟨δ, h1, h2, h3⟩
    obtain ⟨g1, g2, g3, g4⟩ := ih h2 h1
    obtain ⟨k1, k2, k3, k4⟩ := rstep_spec he hX h3
    have k5 : ∀ s : Fin 8, l.getD s 0 ≤ l'.getD s 0 := fun s => (g1 s).trans (k1 s)
    have k6 : ∀ s, Out X e A s → l'.getD s 0 = l.getD s 0 := fun s hs => (k2 s hs).trans (g2 s hs)
    refine ⟨k5, k6, ?_, fun t ht => ?_⟩
    · have : ∑ s : Fin 8, (l'.getD s 0 - l.getD s 0) = ∑ s : Fin 8, (l'.getD s 0 - δ.getD s 0) + ∑ s : Fin 8, (δ.getD s 0 - l.getD s 0) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun s _ => by ring
      rw [this]; push_cast; linarith
    · rcases ht.eq_or_lt with rfl | ht
      · obtain ⟨m, _, _, _, h4⟩ := g4 n le_rfl
        have h5 : ∀ n {l l'}, Reach (fun l l' => l ∈ Z8 ∧ RStep X e A l l') n l l' → val X l' = val X l + 2 * n := fun n => by
          induction n with
          | zero => rintro l _ rfl; simp
          | succ n ih => rintro l l' ⟨δ, j1, _, j2⟩; rw [(rstep_spec he hX j2).2.2.1, ih j1]; push_cast; ring
        exact ⟨l', hl, k5, k6, h5 (n + 1) ⟨δ, h1, h2, h3⟩⟩
      · exact g4 t (Nat.lt_succ_iff.1 ht)

end Chain

/-- The set of the simple roots which do not occur in the steps. -/
def mO (X e : Fin 8 → ℤ) (A : Finset (Fin 8)) : List Bool := List.ofFn fun s => decide (Out X e A s)

theorem mO_getD {X e : Fin 8 → ℤ} {A : Finset (Fin 8)} (s : Fin 8) : (mO X e A).getD s false = true ↔ Out X e A s := by
  rw [mO, show (List.ofFn fun s => decide (Out X e A s)).getD s false = decide (Out X e A s) from by simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, s.2, dite_true, Option.getD_some], decide_eq_true_iff]

theorem forall_lt8 {p : ℕ → Prop} (h : ∀ i, 8 ≤ i → p i) (h' : ∀ s : Fin 8, p s) (i : ℕ) : p i := by
  by_cases hi : i < 8
  · exact h' ⟨i, hi⟩
  · exact h i (not_lt.1 hi)

theorem ofFn_getD {X : Fin 8 → ℤ} (s : Fin 8) : (List.ofFn X).getD s 0 = X s := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, s.2, dite_true, Option.getD_some]

theorem val_eq_dotL {X : Fin 8 → ℤ} {l : List ℤ} (hl : l.length = 8) : val X l = dotL l (List.ofFn X) := by
  rw [dotL_eq hl List.length_ofFn, val]
  exact Finset.sum_congr rfl fun s _ => by rw [ofFn_getD]

/-- The data which are given by a chain. -/
structure Leaf (X e : Fin 8 → ℤ) (A : Finset (Fin 8)) (S : List Bool) (m₀ m₁ : List ℕ) (ts : List ℕ) (b : ℕ) : Prop where
  hS : S.length = 8
  hSo : ∀ s : Fin 8, S.getD s false = true ↔ Out X e A s
  h₀ : m₀ ∈ posE8
  h₁ : m₁ ∈ posE8
  le : ∀ s : Fin 8, m₀.getD s 0 ≤ m₁.getD s 0
  eq : ∀ s, Out X e A s → m₁.getD s 0 = m₀.getD s 0
  ht : m₀.sum + 9 ≤ m₁.sum
  k0 : (key S m₀).sum ≠ 0
  len : ts.length = nk S
  two : ∀ t ∈ ts, t ≤ 2
  ke : keep S (List.ofFn X) = castL ts
  ap : ∀ t < 10, b + 2 * t ∈ (rowsOf S (key S m₀)).map fun l => dotN l ts
  pr : b ∈ progB ((rowsOf S (key S m₀)).map fun l => dotN l ts)
  off : dotL (castL (key S m₀)) (key S (List.ofFn X)) = -20 - b

theorem sum_castL (m : List ℕ) (hm : m.length = 8) : ∑ s : Fin 8, (castL m).getD s 0 = (m.sum : ℕ) := by
  rw [sum_eq_sum hm]; push_cast; exact Finset.sum_congr rfl fun s _ => getD_castL _ _

theorem exists_leaf {X e : Fin 8 → ℤ} {A : Finset (Fin 8)} (he : ∀ s, s ∉ A → 0 ≤ e s) (hX : ∀ s, s ∉ A → e s = 0 → 0 ≤ X s) {l₀ l₁ : List ℤ} (hl₀ : l₀ ∈ Z8) (hl₁ : l₁ ∈ Z8) (hU : UA A l₀)
    (h0 : 0 < val e l₀) (h20 : val X l₀ = -20) (hr : Reach (fun l l' => l ∈ Z8 ∧ RStep X e A l l') 9 l₀ l₁) :
    ∃ m₀ m₁ ts b, castL m₀ = l₀ ∧ castL m₁ = l₁ ∧ Leaf X e A (mO X e A) m₀ m₁ ts b := by
  obtain ⟨g1, g2, g3, g4⟩ := reach_spec he hX 9 hl₁ hr
  obtain ⟨j, hjA, hj, hj'⟩ : ∃ j, j ∉ A ∧ 0 < e j ∧ 0 < l₀.getD j 0 := by
    by_contra! hcon
    refine absurd h0 (not_lt.2 (Finset.sum_nonpos fun j _ => ?_))
    by_cases hjA : j ∈ A
    · rw [hU j hjA, zero_mul]
    · rcases (he j hjA).eq_or_lt with h8 | h8
      · rw [← h8, mul_zero]
      · exact mul_nonpos_of_nonpos_of_nonneg (hcon j hjA h8) h8.le
  have hl0 : ∀ s : Fin 8, 0 ≤ l₀.getD s 0 := by
    rcases sign_Z8 _ hl₀ with h8 | h8
    · exact h8
    · have := h8 j; omega
  obtain ⟨m₀, hm₀, rfl⟩ := mem_pos_of_nonneg _ hl₀ hl0
  obtain ⟨m₁, hm₁, rfl⟩ := mem_pos_of_nonneg _ hl₁ fun s => (hl0 s).trans (g1 s)
  set S := mO X e A with hSdef
  have hS : S.length = 8 := List.length_ofFn
  have hx8 : (List.ofFn X).length = 8 := List.length_ofFn
  have hm8 := fun m hm => (sum_posE8 m hm).2
  let ts : List ℕ := (keep S (List.ofFn X)).map Int.toNat
  have hin : ∀ y ∈ keep S (List.ofFn X), 0 ≤ y ∧ y ≤ 2 := fun y hy => by
    obtain ⟨i, h1, h2, rfl⟩ := mem_keep 0 (hS.trans hx8.symm) hy
    rw [hx8] at h1
    have h3 : ¬ Out X e A ⟨i, h1⟩ := fun h => by have := (mO_getD (X := X) (e := e) (A := A) ⟨i, h1⟩).2 h; rw [← hSdef] at this; exact absurd (this.symm.trans h2) (by decide)
    rw [show (List.ofFn X).getD i 0 = X ⟨i, h1⟩ from ofFn_getD ⟨i, h1⟩]
    rw [Out, not_or, not_or, not_not, not_lt] at h3
    exact ⟨hX _ h3.1 h3.2.1, h3.2.2⟩
  have hke : keep S (List.ofFn X) = castL ts := by
    rw [castL, List.map_map]
    conv_lhs => rw [← List.map_id (keep S (List.ofFn X))]
    exact List.map_congr_left fun y hy => (Int.toNat_of_nonneg (hin y hy).1).symm
  have htwo : ∀ t ∈ ts, t ≤ 2 := fun t ht => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ht
    have := hin y hy; omega
  have hlen : ts.length = nk S := by rw [List.length_map]; exact length_keep (hS.trans hx8.symm)
  -- values
  have hval : ∀ m ∈ posE8, val X (castL m) = dotL (castL (key S m)) (key S (List.ofFn X)) + (dotN (keep S m) ts : ℕ) := fun m hm => by
    have h1 : (castL m).length = 8 := (List.length_map _).trans (hm8 m hm)
    rw [val_eq_dotL h1, dotL_split (S := S) (hS.trans h1.symm) (h1.trans hx8.symm), hke, ← dotL_cast]
    congr 2
    · exact key_map _ _ _
    · exact keep_map _ _ _
  have hkey : ∀ m ∈ posE8, (∀ s, Out X e A s → (castL m).getD s 0 = (castL m₀).getD s 0) → key S m = key S m₀ := fun m hm h1 => by
    refine (key_congr 0 (hS.trans (hm8 m hm).symm) ((hm8 m hm).trans (hm8 _ hm₀).symm)).2 (forall_lt8 (fun i hi _ => ?_) fun s hs => ?_)
    · rw [List.getD_eq_default _ _ (by rw [hm8 m hm]; exact hi), List.getD_eq_default _ _ (by rw [hm8 _ hm₀]; exact hi)]
    · have := h1 s ((mO_getD s).1 hs)
      rw [getD_castL, getD_castL] at this
      exact_mod_cast this
  have hap : ∀ t < 10, dotN (keep S m₀) ts + 2 * t ∈ (rowsOf S (key S m₀)).map fun l => dotN l ts := fun t ht => by
    obtain ⟨m, hm, h1, h2, h3⟩ := g4 t (Nat.lt_succ_iff.1 ht)
    obtain ⟨m, hm', rfl⟩ := mem_pos_of_nonneg _ hm fun s => (hl0 s).trans (h1 s)
    have h4 := hkey m hm' h2
    rw [hval m hm', hval m₀ hm₀, h4] at h3
    rw [rowsOf, List.map_map]
    refine List.mem_map.2 ⟨m, List.mem_filter.2 ⟨hm', by rw [beq_iff_eq]; exact h4⟩, ?_⟩
    simp only [Function.comp]
    have : ((dotN (keep S m) ts : ℕ) : ℤ) = (dotN (keep S m₀) ts : ℕ) + 2 * t := by linarith
    exact_mod_cast this
  refine ⟨m₀, m₁, ts, dotN (keep S m₀) ts, rfl, rfl, hS, mO_getD, hm₀, hm₁, fun s => ?_, fun s hs => ?_, ?_, ?_, hlen, htwo, hke, hap, ?_, ?_⟩
  · have := g1 s; rw [getD_castL, getD_castL] at this; exact_mod_cast this
  · have := g2 s hs; rw [getD_castL, getD_castL] at this; exact_mod_cast this
  · rw [Finset.sum_sub_distrib, sum_castL _ (hm8 _ hm₁), sum_castL _ (hm8 _ hm₀)] at g3
    omega
  · intro h1
    have h2 := (key_eq_pos 0 m₀ S 0 (by rw [zero_add, hS, hm8 _ hm₀]))
    rw [List.drop_zero] at h2
    have h3 : m₀.getD j 0 ∈ key S m₀ := by
      have h4 : ∀ {T : List Bool} {l : List ℕ} (i : ℕ), T.length = l.length → T.getD i false = true → l.getD i 0 ∈ key T l := fun {T} => by
        induction T with
        | nil => intro l i _ hi; simp at hi
        | cons t T ih =>
          intro l i hl hi
          obtain ⟨x, l, rfl⟩ := List.exists_cons_of_length_eq_add_one hl.symm
          rcases i with _ | i
          · simp only [List.getD_cons_zero] at hi; subst hi; simp [key]
          · have := ih (l := l) i (by simpa using hl) (by simpa using hi)
            cases t
            · simpa [key] using this
            · simp only [key, List.getD_cons_succ]; exact List.mem_cons_of_mem _ this
      exact h4 j (hS.trans (hm8 _ hm₀).symm) ((mO_getD j).2 (.inr (.inl hj.ne')))
    have h5 := List.single_le_sum (fun x _ => Nat.zero_le x) _ h3
    rw [getD_castL] at hj'
    have : 0 < m₀.getD j 0 := by exact_mod_cast hj'
    omega
  · refine mem_progB ?_ hap
    have h1 := dotN_le (l := keep S m₀) htwo
    have h2 := keep_sum_le S m₀
    have h3 := (sum_posE8 _ hm₀).1
    omega
  · have := hval m₀ hm₀
    rw [h20] at this; linarith

/-- The values of the simple roots. -/
theorem Leaf.fill {X e : Fin 8 → ℤ} {A : Finset (Fin 8)} {S : List Bool} {m₀ m₁ ts : List ℕ} {b : ℕ} (L : Leaf X e A S m₀ m₁ ts b) : Eleven.fill S (key S (List.ofFn X)) (castL ts) = List.ofFn X := by
  rw [← L.ke]; exact fill_key_keep (L.hS.trans List.length_ofFn.symm)

theorem Leaf.mem_tabs {X e : Fin 8 → ℤ} {A : Finset (Fin 8)} {S : List Bool} {m₀ m₁ ts : List ℕ} {b : ℕ} (L : Leaf X e A S m₀ m₁ ts b) : (S, key S m₀) ∈ tabs := by
  have h0 := (sum_posE8 _ L.h₀).2
  have h1 := (sum_posE8 _ L.h₁).2
  refine cand_check _ L.h₀ _ L.h₁ (leL_of (h0.trans h1.symm) (forall_lt8 (fun i hi => ?_) L.le)) L.ht S (mem_subs (L.hS.trans h0.symm) (h0.trans h1.symm) (forall_lt8 (fun i hi hi' => ?_) fun s hs => ?_)) L.k0
  · rw [List.getD_eq_default _ _ (by rw [h0]; exact hi)]; exact Nat.zero_le _
  · rw [List.getD_eq_default _ _ (by rw [L.hS]; exact hi)] at hi'; cases hi'
  · exact (L.eq s ((L.hSo s).1 hs)).symm

theorem sum_castN : ∀ l : List ℕ, (castL l).sum = (l.sum : ℕ)
  | [] => rfl
  | x :: l => by rw [castL, List.map_cons, List.sum_cons, List.sum_cons, ← castL, sum_castN l]; push_cast; rfl

/-- The values of a fibre. -/
theorem Leaf.vals {X e : Fin 8 → ℤ} {A : Finset (Fin 8)} {S : List Bool} {m₀ m₁ ts : List ℕ} {b : ℕ} (L : Leaf X e A S m₀ m₁ ts b) :
    (Z8.filter fun l => key S l = castL (key S m₀)).map (val X) = vals3 S (key S m₀) ts b := by
  have h1 : (Z8.filter fun l => key S l = castL (key S m₀)) = (posE8.filter fun m => key S m == key S m₀).map castL := by
    rw [Z8_eq, List.filter_append, List.filter_map, List.filter_map]
    rw [show (posE8.filter ((fun l => decide (key S l = castL (key S m₀))) ∘ fun m : List ℕ => m.map fun n : ℕ => -(n : ℤ))) = [] from ?_, List.map_nil, List.append_nil]
    · refine congrArg _ (List.filter_congr fun m _ => ?_)
      rw [Function.comp, show key S (castL m) = castL (key S m) from key_map _ _ _, Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq]
      exact ⟨castL_inj, fun h => by rw [h]⟩
    · refine List.filter_eq_nil_iff.2 fun m _ h2 => L.k0 ?_
      rw [Function.comp, decide_eq_true_iff, key_map] at h2
      have h3 := congrArg List.sum h2
      have h4 : (castL (key S m₀)).sum = ((key S m₀).sum : ℕ) := sum_castN _
      have h5 : (List.map (fun n : ℕ => -(n : ℤ)) (key S m)).sum = -((key S m).sum : ℕ) := by
        generalize key S m = l
        induction l with
        | nil => rfl
        | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; push_cast; ring
      rw [h4, h5] at h3; omega
  have h2 : ∀ m ∈ posE8.filter fun m => key S m == key S m₀, val X (castL m) = -20 - b + (dotN (keep S m) ts : ℕ) := fun m hm => by
    obtain ⟨hm, h3⟩ := List.mem_filter.1 hm
    rw [beq_iff_eq] at h3
    have h1 : (castL m).length = 8 := (List.length_map _).trans (sum_posE8 m hm).2
    rw [val_eq_dotL h1, dotL_split (S := S) (L.hS.trans h1.symm) (h1.trans List.length_ofFn.symm), L.ke, ← dotL_cast, ← L.off, ← h3]
    congr 2
    · exact key_map _ _ _
    · exact keep_map _ _ _
  rw [h1, List.map_map, List.map_congr_left (f := val X ∘ castL) (g := fun m => -20 - (b : ℤ) + (dotN (keep S m) ts : ℕ)) h2, vals3, rowsOf, List.map_map]
  rfl

/-- The sum of the values of a fibre. -/
theorem Leaf.sum {X e : Fin 8 → ℤ} {A : Finset (Fin 8)} {S : List Bool} {m₀ m₁ ts : List ℕ} {b : ℕ} (L : Leaf X e A S m₀ m₁ ts b)
    (h : ((Z8.filter fun l => key S l = castL (key S m₀)).map (val X)).sum = 0) :
    ((rowsOf S (key S m₀)).map fun l => dotN l ts).sum = ((rowsOf S (key S m₀)).map fun l => dotN l ts).length * (20 + b) := by
  rw [L.vals, vals3] at h
  rw [List.length_map]
  generalize rowsOf S (key S m₀) = F at h ⊢
  have h3 : ∀ F : List (List ℕ), (F.map fun m => -20 - (b : ℤ) + (dotN m ts : ℕ)).sum = (F.map fun m => dotN m ts).sum - F.length * (20 + b) := fun F => by
    induction F with
    | nil => simp
    | cons x F ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; push_cast; ring
  rw [h3] at h
  have h4 : (((F.map fun m => dotN m ts).sum : ℕ) : ℤ) = ((F.length * (20 + b) : ℕ) : ℤ) := by push_cast at h ⊢; linarith
  exact_mod_cast h4

/-! ### Certificates -/

theorem mk_getD (c : ℕ) (C : Cert) : ∀ s : Fin 8, (mk c C).getD s false = (((s : ℕ) == c) || (C.big && decide (2 < C.X.getD s 0))) := fun s => by
  rw [mk, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range s.2]; rfl

theorem length_mk (c : ℕ) (C : Cert) : (mk c C).length = 8 := by simp [mk]

theorem length_zer : (zer 8).length = 8 := by decide

theorem fib_eq {X : Fin 8 → ℤ} (M : List Bool) (k : List ℤ) : (Z8.filter fun l => key M l = k).map (val X) = fibV M k (List.ofFn X) := by
  rw [fibV, List.map_congr_left (f := val X) (g := fun l => dotL l (List.ofFn X)) fun l hl => val_eq_dotL (length_Z8 l (List.mem_filter.1 hl).1)]
  refine congrArg _ (List.filter_congr fun l _ => ?_)
  by_cases h : key M l = k <;> simp [h]

/-- Fibres are closed under steps. -/
theorem clo_key {X e : Fin 8 → ℤ} (he : ∀ s, 0 ≤ e s) (hX : ∀ s, e s = 0 → 0 ≤ X s) {M : List Bool} (hM : M.length = 8) (h : ∀ s : Fin 8, M.getD s false = true → e s ≠ 0 ∨ 2 < X s) (k : List ℤ) :
    Model.Clo (fun _ => True) (RStep X e ∅) fun l => key M l = k := by
  refine ⟨fun _ _ => trivial, fun l l' hl hl' hs => ?_⟩
  have hlen : ∀ {l}, (l ∈ Z8 ∨ l = zer 8) → l.length = 8 := fun h => by
    rcases h with h | rfl
    · exact length_Z8 _ h
    · exact length_zer
  have h1 : key M l = key M l' := (key_congr 0 (hM.trans (hlen hl).symm) ((hlen hl).trans (hlen hl').symm)).2 (forall_lt8 (fun i hi hi' => by
    rw [List.getD_eq_default _ _ (by rw [hM]; exact hi)] at hi'; cases hi') fun s hs' => ((rstep_spec (A := ∅) (fun s _ => he s) (fun s _ => hX s) hs).2.1 s (.inr (h s hs'))).symm)
  show key M l = k ↔ key M l' = k
  rw [h1]

/-- **A correct reason excludes the values of a closed set.** -/
theorem kill_false {X : Fin 8 → ℤ} {U : List ℤ → Prop} {R : List ℤ → List ℤ → Prop} (H : Facts X U R) {C : List ℤ → Prop} [DecidablePred C] (hclo : Model.Clo U R C) {z : Bool} (hz : C (zer 8) → z = true)
    {kd : Option (Bool × ℤ × ℕ)} (hC : okK z ((Z8.filter C).map (val X)) kd = true) : False := by
  have hcnt : ∀ v : ℤ, (Z8.filter fun l => C l ∧ val X l = v).length = ((Z8.filter C).map (val X)).count v := fun v => by
    rw [List.count, List.countP_map, List.countP_eq_length_filter, List.filter_filter]
    congr 1
    refine List.filter_congr fun l _ => ?_
    by_cases h2 : C l <;> by_cases h3 : val X l = v <;> simp [h2, h3]
  have hmem : ∀ {l}, l ∈ Z8 → C l → val X l ∈ (Z8.filter C).map (val X) := fun hl h => List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hl, by simpa using h⟩, rfl⟩
  rcases kd with _ | ⟨sg, m, n⟩
  · simp only [okK, Bool.not_eq_true', decide_eq_false_iff_not] at hC
    exact hC (H.tr _ hclo)
  · simp only [okK, bad, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hC
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hC
    have h2' : C (zer 8) → m ≠ 2 := fun h => h2.resolve_left fun h7 => by rw [hz h] at h7; cases h7
    have h6' : C (zer 8) → m + 2 * n ≠ 0 := fun h => h6.resolve_left fun h7 => by rw [hz h] at h7; cases h7
    cases sg
    · simp only [Bool.false_eq_true, ite_false] at h3 h5
      have h7 : ∀ v : ℤ, (((Z8.filter C).map (val X)).map fun v => -v).count v = ((Z8.filter C).map (val X)).count (-v) := fun v => by
        rw [← List.count_map_of_injective _ (fun v : ℤ => -v) neg_injective (-v), neg_neg]
      rw [h7, h7] at h3
      obtain ⟨l, hl, hl', h8⟩ := H.down _ hclo m h1 h2' (by rw [hcnt, hcnt]; exact h3) n h4
      rcases hl with hl | rfl
      · refine absurd h5 ?_
        rw [Bool.not_eq_false, List.contains_iff_mem]
        exact List.mem_map.2 ⟨_, hmem hl hl', by rw [h8, neg_neg]⟩
      · rw [val_zer] at h8; exact h6' hl' (by omega)
    · simp only [ite_true] at h3 h5
      obtain ⟨l, hl, hl', h8⟩ := H.up _ hclo m h1 h2' (by rw [hcnt, hcnt]; exact h3) n h4
      rcases hl with hl | rfl
      · refine absurd h5 ?_
        rw [Bool.not_eq_false, List.contains_iff_mem, ← h8]
        exact hmem hl hl'
      · rw [val_zer] at h8; exact h6' hl' h8.symm

/-- **A correct certificate excludes the values.** -/
theorem cert_false {X e : Fin 8 → ℤ} (H : CaseI X e) {c : ℕ} {C : Cert} (hC : okC c C = true) (hX : C.X = List.ofFn X) (hc : ∀ s : Fin 8, (s : ℕ) = c → e s ≠ 0) : False := by
  have hclo := clo_key H.he H.hX (length_mk c C) (fun s hs => by
    rw [mk_getD, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_iff, hX, ofFn_getD] at hs
    exact hs.imp (hc s) And.right) C.k
  refine kill_false H.facts hclo (z := C.k == key (mk c C) (zer 8)) (fun h => by rw [beq_iff_eq]; exact h.symm) (kd := C.kind) ?_
  rw [fib_eq, ← hX]
  rwa [show okC c C = okK (C.k == key (mk c C) (zer 8)) (fibV (mk c C) C.k C.X) C.kind from by rcases C with ⟨_, _, _, _ | ⟨_, _, _⟩⟩ <;> rfl] at hC

end Eleven
end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
