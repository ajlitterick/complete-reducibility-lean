/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.E8Eleven.CheckB
import CompleteReducibility.SerreRankBound.E8Eleven.CheckC
import CompleteReducibility.SerreRankBound.E8Eleven.Sound

/-!
# Images of `SL₂` in `E₈`, characteristic `11`: the first case

* `caseI_false`: there are no data as in `CaseI`, where all values of the roots are divisible by `q`.
-/

set_option linter.unusedSectionVars false

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1
namespace Eleven

/-! ### Lists -/

theorem leL_key : ∀ {S : List Bool} {l m : List ℕ}, leL l m = true → leL (key S l) (key S m) = true
  | [], _, _, _ => by simp [key, leL]
  | s :: S, [], _, _ => by cases s <;> simp [key, leL]
  | s :: S, _ :: _, [], _ => by cases s <;> simp [key, leL]
  | s :: S, x :: l, y :: m, h => by
    rw [leL, Bool.and_eq_true] at h
    cases s
    · exact leL_key (S := S) (l := l) (m := m) h.2
    · rw [key, key, leL, h.1, leL_key (S := S) (l := l) (m := m) h.2]; rfl

theorem leL_keep : ∀ {S : List Bool} {l m : List ℕ}, leL l m = true → leL (keep S l) (keep S m) = true
  | [], _, _, _ => by simp [keep, leL]
  | s :: S, [], _, _ => by cases s <;> simp [keep, leL]
  | s :: S, _ :: _, [], _ => by cases s <;> simp [keep, leL]
  | s :: S, x :: l, y :: m, h => by
    rw [leL, Bool.and_eq_true] at h
    cases s
    · rw [keep, keep, leL, h.1, leL_keep (S := S) (l := l) (m := m) h.2]; rfl
    · exact leL_keep (S := S) (l := l) (m := m) h.2

theorem dotN_mono : ∀ {l m ts : List ℕ}, l.length = m.length → l.length = ts.length → leL l m = true → (∀ t ∈ ts, t ≤ 2) → dotN l ts ≤ dotN m ts ∧ dotN m ts + 2 * l.sum ≤ dotN l ts + 2 * m.sum
  | [], [], [], _, _, _, _ => by simp
  | x :: l, y :: m, t :: ts, h, h', h1, h2 => by
    rw [leL, Bool.and_eq_true, decide_eq_true_iff] at h1
    obtain ⟨h3, h4⟩ := dotN_mono (l := l) (m := m) (ts := ts) (by simpa using h) (by simpa using h') h1.2 fun t ht => h2 t (List.mem_cons_of_mem _ ht)
    have h5 := h2 t List.mem_cons_self
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1.1
    simp only [dotN, List.sum_cons]
    constructor <;> nlinarith

theorem sum_key_keep : ∀ {S : List Bool} {l : List ℕ}, S.length = l.length → l.sum = (key S l).sum + (keep S l).sum
  | [], [], _ => rfl
  | true :: S, x :: l, h => by rw [key, keep, List.sum_cons, List.sum_cons, sum_key_keep (S := S) (by simpa using h), add_assoc]
  | false :: S, x :: l, h => by rw [key, keep, List.sum_cons, List.sum_cons, sum_key_keep (S := S) (by simpa using h)]; ring

theorem key_fill {α : Type*} : ∀ {S C : List Bool} {l : List α} {n : ℕ}, S.length = l.length → n = nk S → C.length + n = S.length → key (fill S C (List.replicate n false)) l = key C (key S l)
  | [], [], [], _, _, h, _ => by subst h; rfl
  | [], _ :: _, [], _, _, h, h' => by simp at h'
  | true :: S, [], x :: l, n, _, h, h' => by
    have h1 : nk (true :: S) ≤ S.length := by simp only [nk, Bool.not_true, List.filter_cons_of_neg, Bool.false_eq_true, not_false_eq_true]; exact List.length_filter_le _ _
    simp only [List.length_nil, List.length_cons] at h'; omega
  | true :: S, c :: C, x :: l, n, h0, h, h' => by
    have ih := key_fill (S := S) (C := C) (l := l) (n := n) (by simpa using h0) (by rw [h]; simp [nk]) (by simp only [List.length_cons] at h'; omega)
    cases c
    · simp only [fill, key, ih]
    · simp only [fill, key, ih]
  | false :: S, C, x :: l, n, h0, h, h' => by
    have h1 : n = nk S + 1 := by rw [h]; simp [nk]
    subst h1
    have ih := key_fill (S := S) (C := C) (l := l) (n := nk S) (by simpa using h0) rfl (by simp only [List.length_cons] at h'; omega)
    rw [List.replicate_succ, fill, key, key, ih]

theorem ext8 {l m : List ℤ} (hl : l.length = 8) (hm : m.length = 8) (h : ∀ s : Fin 8, l.getD s 0 = m.getD s 0) : l = m := by
  refine List.ext_getElem (hl.trans hm.symm) fun i h1 h2 => ?_
  have := h ⟨i, by omega⟩
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

theorem zipWith_getD (f : ℤ → ℤ → ℤ) {l m : List ℤ} (hl : l.length = 8) (hm : m.length = 8) (s : Fin 8) : (List.zipWith f l m).getD s 0 = f (l.getD s 0) (m.getD s 0) := by
  have h1 : (s : ℕ) < l.length := by rw [hl]; exact s.2
  have h2 : (s : ℕ) < m.length := by rw [hm]; exact s.2
  rw [List.getD_eq_getElem _ _ (by simp [h1, h2]), List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2, List.getElem_zipWith]

section
variable {X e : Fin 8 → ℤ}

/-! ### The last step of the chain -/

theorem CaseI.exists_leaf (H : CaseI X e) : ∃ m₀ m₁ ts b, Leaf X e ∅ (mO X e ∅) m₀ m₁ ts b ∧ (∃ c, e c ≠ 0 ∧ m₀.getD c 0 ≠ 0) ∧ ∃ m₂ ∈ posE8, leL m₀ m₂ = true ∧
    (∀ s, e s ≠ 0 → m₂.getD s 0 = m₀.getD s 0) ∧
    dotL (castL (key (mO X e ∅) m₂)) (key (mO X e ∅) (List.ofFn X)) - dotL (castL (key (mO X e ∅) m₀)) (key (mO X e ∅) (List.ofFn X)) ≤ 22 ∧
    (key (mO X e ∅) m₂ = key (mO X e ∅) m₀ → m₀.sum + 20 ≤ m₂.sum) := by
  obtain ⟨l₀, hl₀, l₁, hl₁, l₂, hl₂, h0, h1, h2, h3, h4, h5⟩ := H.chain
  obtain ⟨m₀, m₁, ts, b, rfl, rfl, L⟩ := Eleven.exists_leaf (A := ∅) (fun s _ => H.he s) (fun s _ => H.hX s) hl₀ hl₁ (fun s hs => absurd hs (Finset.notMem_empty s)) h0 h1 h2
  have hl : ∀ m ∈ posE8, m.length = 8 := fun m hm => (sum_posE8 m hm).2
  obtain ⟨m₂, hm₂, rfl⟩ := mem_pos_of_nonneg _ hl₂ fun s => le_trans (by rw [getD_castL]; positivity) (h3 s)
  have h3' : ∀ s : Fin 8, m₁.getD s 0 ≤ m₂.getD s 0 := fun s => by have := h3 s; rw [getD_castL, getD_castL] at this; exact_mod_cast this
  have hE : ∀ s, e s ≠ 0 → m₂.getD s 0 = m₁.getD s 0 := fun s hs => by
    have h6 : ∑ s : Fin 8, ((castL m₂).getD s 0 - (castL m₁).getD s 0) * e s = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib]; exact sub_eq_zero.2 h4
    have h7 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => mul_nonneg (sub_nonneg.2 (h3 s)) (H.he s)).1 h6 s (Finset.mem_univ s)
    have h8 := (mul_eq_zero.1 h7).resolve_right hs
    rw [getD_castL, getD_castL] at h8; omega
  have hle : ∀ {m m'}, m ∈ posE8 → m' ∈ posE8 → (∀ s : Fin 8, m.getD s 0 ≤ m'.getD s 0) → leL m m' = true := fun hm hm' h =>
    leL_of ((hl _ hm).trans (hl _ hm').symm) (forall_lt8 (fun i hi => by rw [List.getD_eq_default _ _ (by rw [hl _ hm]; exact hi)]; exact Nat.zero_le _) h)
  have hk : key (mO X e ∅) m₁ = key (mO X e ∅) m₀ := (key_congr 0 (L.hS.trans (hl _ L.h₁).symm) ((hl _ L.h₁).trans (hl _ L.h₀).symm)).2
    (forall_lt8 (fun i hi hi' => by rw [List.getD_eq_default _ _ (by rw [L.hS]; exact hi)] at hi'; cases hi') fun s hs => L.eq s ((L.hSo s).1 hs))
  have hv : ∀ m ∈ posE8, val X (castL m) = dotL (castL (key (mO X e ∅) m)) (key (mO X e ∅) (List.ofFn X)) + (dotN (keep (mO X e ∅) m) ts : ℕ) := fun m hm => by
    have h1 : (castL m).length = 8 := (List.length_map _).trans (hl m hm)
    rw [val_eq_dotL h1, dotL_split (S := mO X e ∅) (L.hS.trans h1.symm) (h1.trans List.length_ofFn.symm), L.ke, ← dotL_cast]
    congr 2
    · exact key_map _ _ _
    · exact keep_map _ _ _
  have hkl : ∀ m ∈ posE8, (keep (mO X e ∅) m).length = nk (mO X e ∅) := fun m hm => length_keep (L.hS.trans (hl m hm).symm)
  obtain ⟨h8, h9⟩ := dotN_mono ((hkl _ L.h₁).trans (hkl _ hm₂).symm) ((hkl _ L.h₁).trans L.len.symm) (leL_keep (S := mO X e ∅) (hle L.h₁ hm₂ h3')) L.two
  rw [hv _ hm₂, hv _ L.h₁, hk] at h5
  refine ⟨m₀, m₁, ts, b, L, ?_, m₂, hm₂, hle L.h₀ hm₂ fun s => (L.le s).trans (h3' s), fun s hs => (hE s hs).trans (L.eq s (.inr (.inl hs))), ?_, fun h6 => ?_⟩
  · by_contra! hcon
    refine absurd h0 (not_lt.2 (Finset.sum_nonpos fun c _ => ?_))
    by_cases hc : e c = 0
    · rw [hc, mul_zero]
    · rw [getD_castL, hcon c hc, Nat.cast_zero, zero_mul]
  · have : ((dotN (keep (mO X e ∅) m₁) ts : ℕ) : ℤ) ≤ (dotN (keep (mO X e ∅) m₂) ts : ℕ) := by exact_mod_cast h8
    linarith
  · rw [h6] at h5
    have h10 := sum_key_keep (L.hS.trans (hl _ hm₂).symm)
    have h11 := sum_key_keep (L.hS.trans (hl _ L.h₁).symm)
    rw [h6] at h10; rw [hk] at h11
    have := L.ht
    omega

/-! ### Points -/

/-- A point with a closed set of roots whose trace is not zero. -/
theorem comp_false (H : CaseI X e) {y : ℕ × List ℤ × List (List ℤ)} (hy : y ∈ comp4) (hX : y.2.1 = List.ofFn X) (hc : ∀ s : Fin 8, (s : ℕ) = y.1 → e s ≠ 0) (hc' : y.1 < 8) : False := by
  obtain ⟨h1, h2⟩ := comp4_check y hy
  have h8 : ∀ {l}, (l ∈ Z8 ∨ l = zer 8) → l.length = 8 := fun h => by
    rcases h with h | rfl
    · exact length_Z8 _ h
    · exact length_zer
  have key : Model.Clo (fun _ => True) (RStep X e ∅) fun l => l ∈ y.2.2 := by
    refine ⟨fun _ _ => trivial, fun l l' hl hl' hs => ?_⟩
    obtain ⟨r, g1, g2, g3, g4, g5⟩ := hs
    have g6 : r.getD y.1 0 = 0 := (pos_of (A := ∅) (fun s _ => H.he s) (fun s _ => H.hX s) g1 g2 g3 (by rw [g4]; norm_num)).2.1 ⟨y.1, hc'⟩ (hc ⟨y.1, hc'⟩ rfl)
    have g7 : dotL r y.2.1 = 2 := by rw [hX, ← val_eq_dotL (length_Z8 r g1)]; exact g4
    have e1 : List.zipWith (· + ·) l r = l' := ext8 (by simp [h8 hl, length_Z8 r g1]) (h8 hl') fun s => by rw [zipWith_getD _ (h8 hl) (length_Z8 r g1), g5]
    have e2 : List.zipWith (· - ·) l' r = l := ext8 (by simp [h8 hl', length_Z8 r g1]) (h8 hl) fun s => by rw [zipWith_getD _ (h8 hl') (length_Z8 r g1), g5]; ring
    constructor
    · intro h; have := (h1 l h r g1 g6 g7).1; rw [e1] at this; exact stay_mem this hl'
    · intro h; have := (h1 l' h r g1 g6 g7).2; rw [e2] at this; exact stay_mem this hl
  refine h2 ?_
  have h3 := H.facts.tr _ key
  rwa [List.map_congr_left (f := val X) (g := fun l => dotL l y.2.1) fun l hl => by rw [hX]; exact val_eq_dotL (length_Z8 l (List.mem_filter.1 hl).1)] at h3

/-- A point which is excluded by the level `2`. -/
theorem twice_false (H : CaseI X e) {y : List ℤ × ℕ} (hy : y ∈ twice4) (hX : y.1 = List.ofFn X) (h0 : e 0 ≠ 0) (hc : ∀ s, s ≠ 0 → e s = 0) : False := by
  obtain ⟨i, hi⟩ := H.lis
  obtain ⟨⟨l, h1, h2, h3⟩, h4, h5, h6⟩ := twice4_check y hy
  have hv : ∀ l ∈ Z8, dotL l y.1 = val X l := fun l hl => by rw [hX]; exact (val_eq_dotL (length_Z8 l hl)).symm
  have hf : ∀ v : ℤ, (Z8.filter fun l => l.getD 0 0 = 2 ∧ dotL l y.1 = v) = Z8.filter fun l => l.getD 0 0 = 2 ∧ val X l = v := fun v => List.filter_congr fun l hl => by rw [hv l hl]
  refine (hi 0 (lt_of_le_of_ne (H.he 0) (Ne.symm h0)) hc).not_twice (X := X) rfl 2 y.2 ⟨two_ne_zero, ⟨l, h1, h2, by rw [← hv l h1, h3]; rfl⟩, fun l hl hl' => ?_, ?_, h6⟩
  · rw [← hv l hl]; exact h4 l hl hl'
  · rw [hf, hf] at h5; exact h5

theorem comp4_lt : ∀ y ∈ comp4, y.1 < 8 := by decide

theorem last_false (H : CaseI X e) (hX : List.ofFn X = [-26, 2, 2, 2, 2, 2, 2, 12]) (h0 : e 0 ≠ 0) (hc : ∀ s, s ≠ 0 → e s = 0) : False :=
  H.last (lt_of_le_of_ne (H.he 0) (Ne.symm h0)) hc (List.ofFn_injective (hX.trans (by simp [List.ofFn_succ])))

/-- The points of the lists do not occur. -/
theorem okP_false (H : CaseI X e) {c : Fin 8} {L : List Cert} (hL : L.all (okC c) = true) (h : okP c L (List.ofFn X) = true) (h0 : e c ≠ 0) (hc : ∀ s, s ≠ c → e s = 0) : False := by
  rw [okP, Bool.or_eq_true, List.any_eq_true, List.any_eq_true] at h
  rcases h with ⟨C, h1, h2⟩ | ⟨y, h1, h2⟩
  · exact cert_false H (List.all_eq_true.1 hL C h1) (beq_iff_eq.1 h2) fun s hs => by rwa [Fin.ext hs]
  · rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h2
    rcases fin8_check y h1 with ⟨z, h3, h4, h5⟩ | ⟨h3, h4⟩
    · exact comp_false H h3 (h5.trans h2.2) (fun s hs => by rwa [Fin.ext (hs.trans (h4.trans h2.1))]) (comp4_lt z h3)
    · obtain rfl : c = 0 := Fin.ext (h2.1.symm.trans h3)
      rcases h4 with ⟨z, h5, h6⟩ | h4
      · exact twice_false H h5 (h6.trans h2.2) h0 hc
      · exact last_false H (h2.2.symm.trans h4) h0 hc

/-! ### The sum of a level -/

/-- The sum of a level is zero. -/
theorem sum_level (H : CaseI X e) {m : List ℕ} (h : ∃ c, e c ≠ 0 ∧ m.getD c 0 ≠ 0) {P : List ℤ → Prop} [DecidablePred P] (hP : ∀ l ∈ Z8, P l ↔ ∀ s, e s ≠ 0 → l.getD s 0 = (m.getD s 0 : ℕ)) :
    ((Z8.filter P).map (val X)).sum = 0 := by
  have h1 := H.sum (fun s => (m.getD s 0 : ℕ)) (h.imp fun c h => ⟨h.1, by exact_mod_cast h.2⟩)
  rwa [List.filter_congr fun l hl => decide_eq_decide.2 (hP l hl)]

theorem sum_level' (H : CaseI X e) {m : List ℕ} (h : ∃ c, e c ≠ 0 ∧ m.getD c 0 ≠ 0) {P : List ℤ → Prop} [DecidablePred P] (hP : ∀ l ∈ Z8, P l ↔ ∀ s, e s ≠ 0 → l.getD s 0 = (m.getD s 0 : ℕ))
    {v : List ℤ} (hv : v.length = 8) (hv' : ∀ s : Fin 8, v.getD s 0 = ((Z8.filter P).map (·.getD s 0)).sum) : dotL v (List.ofFn X) = 0 := by
  rw [← sum_level H h hP, sum_map_val, ← val_eq_dotL hv, val, val]
  exact Finset.sum_congr rfl fun s _ => by rw [hv' s, ofFn_getD]

theorem key_iff {S : List Bool} (hS : S.length = 8) {l : List ℤ} (hl : l.length = 8) {m : List ℕ} (hm : m.length = 8) : key S l = castL (key S m) ↔ ∀ s : Fin 8, S.getD s false = true → l.getD s 0 = (m.getD s 0 : ℕ) := by
  have h1 : castL (key S m) = key S (castL m) := (key_map _ _ _).symm
  have h2 : (castL m).length = 8 := (List.length_map _).trans hm
  rw [h1, key_congr 0 (hS.trans hl.symm) (hl.trans h2.symm)]
  refine ⟨fun h s hs => by rw [← getD_castL]; exact h s hs, fun h => forall_lt8 (fun i hi hi' => ?_) fun s hs => by rw [getD_castL]; exact h s hs⟩
  rw [List.getD_eq_default _ _ (by rw [hS]; exact hi)] at hi'; cases hi'

/-! ### The three lists -/

theorem case0 {m₀ m₁ ts m₂ : List ℕ} {b : ℕ} (L : Leaf X e ∅ (mO X e ∅) m₀ m₁ ts b) (hc : ∃ c, e c ≠ 0 ∧ m₀.getD c 0 ≠ 0) (hm₂ : m₂ ∈ posE8) (hle : leL m₀ m₂ = true)
    (hE : ∀ s, e s ≠ 0 → m₂.getD s 0 = m₀.getD s 0) (h20 : key (mO X e ∅) m₂ = key (mO X e ∅) m₀ → m₀.sum + 20 ≤ m₂.sum) (h : (mO X e ∅, key (mO X e ∅) m₀) ∈ tab0) : False := by
  obtain ⟨c, h1⟩ := pos0 _ h
  obtain ⟨c', h2, h3⟩ := hc
  obtain rfl := (h1 c').1 ((L.hSo c').2 (.inr (.inl h2)))
  have h4 : key (mO X e ∅) m₂ = key (mO X e ∅) m₀ := (key_congr 0 (L.hS.trans (sum_posE8 _ hm₂).2.symm) ((sum_posE8 _ hm₂).2.trans (sum_posE8 _ L.h₀).2.symm)).2
    (forall_lt8 (fun i hi hi' => by rw [List.getD_eq_default _ _ (by rw [L.hS]; exact hi)] at hi'; cases hi') fun s hs => by rw [(h1 s).1 hs]; exact hE _ h2)
  have := tab0_check _ h m₀ L.h₀ rfl m₂ hm₂ h4 hle
  have := h20 h4
  omega

theorem full_sum (H : CaseI X e) {m₀ m₁ ts : List ℕ} {b : ℕ} (L : Leaf X e ∅ (mO X e ∅) m₀ m₁ ts b) (hc : ∃ c, e c ≠ 0 ∧ m₀.getD c 0 ≠ 0) (h : ∀ s : Fin 8, (mO X e ∅).getD s false = true → e s ≠ 0) :
    ((Z8.filter fun l => key (mO X e ∅) l = castL (key (mO X e ∅) m₀)).map (val X)).sum = 0 :=
  sum_level H hc fun l hl => (key_iff L.hS (length_Z8 l hl) (sum_posE8 _ L.h₀).2).trans ⟨fun h1 s hs => h1 s ((L.hSo s).2 (.inr (.inl hs))), fun h1 s hs => h1 s (h s hs)⟩

theorem case1 (H : CaseI X e) {m₀ m₁ ts : List ℕ} {b : ℕ} (L : Leaf X e ∅ (mO X e ∅) m₀ m₁ ts b) (hc : ∃ c, e c ≠ 0 ∧ m₀.getD c 0 ≠ 0) {E : Ent1} (hE : E ∈ tab1) (hES : E.S = mO X e ∅)
    (hEk : [E.k] = key (mO X e ∅) m₀) : False := by
  obtain ⟨h1, h2, h3, h4⟩ := pos1 E hE
  rw [hES] at h3 h4
  obtain ⟨c, h5, h6⟩ := hc
  have h7 : (c : ℕ) = E.c := (h4 c).1 ((L.hSo c).2 (.inr (.inl h5)))
  have h8 := L.sum (full_sum H L ⟨c, h5, h6⟩ fun s hs => by rwa [Fin.ext (((h4 s).1 hs).trans h7.symm)])
  have h9 := full'_sound (by rw [hES]; exact L.hS) (List.all_eq_true.1 check1 E hE) (by rw [hES]; exact L.len) L.two (b := b) (by rw [hES, hEk]; exact L.ap) (by rw [hES, hEk]; exact h8)
  rw [hES, hEk, leaf1] at h9
  have h10 := List.all_eq_true.1 h9 b L.pr
  rw [h8, beq_self_eq_true, Bool.not_true, Bool.false_or, h1, Nat.div_one, hES] at h10
  have h11 : key (mO X e ∅) (List.ofFn X) = [X c] := by
    have := key_eq_pos 0 (List.ofFn X) (mO X e ∅) 0 (by rw [zero_add, L.hS, List.length_ofFn])
    rw [List.drop_zero, h3, ← h7] at this
    rw [this, List.map_singleton, ofFn_getD]
  have h12 := L.off
  rw [← hEk, h1, h11] at h12
  have h13 : X c = -((20 + b : ℕ) : ℤ) := by
    simp only [castL, List.map_cons, List.map_nil, dotL] at h12; push_cast at h12 ⊢; linarith
  rw [← h13, ← h11, L.fill, ← h7] at h10
  exact okP_false H (by rw [h7]; exact List.all_eq_true.1 cert_check1 E hE) h10 h5 fun s hs => by
    by_contra h14; exact hs (Fin.ext (((h4 s).1 ((L.hSo s).2 (.inr (.inl h14)))).trans h7.symm))

/-- One simple root outside the Levi subgroup, and one with a large value. -/
theorem side_false (H : CaseI X e) {m₀ m₁ ts m₂ : List ℕ} {b : ℕ} (L : Leaf X e ∅ (mO X e ∅) m₀ m₁ ts b) (hc : ∃ c, e c ≠ 0 ∧ m₀.getD c 0 ≠ 0) (hm₂ : m₂ ∈ posE8) (hle : leL m₀ m₂ = true)
    (hE : ∀ s, e s ≠ 0 → m₂.getD s 0 = m₀.getD s 0) (h20 : key (mO X e ∅) m₂ = key (mO X e ∅) m₀ → m₀.sum + 20 ≤ m₂.sum) {c g : Fin 8} (hcg : c ≠ g)
    (hS : ∀ s : Fin 8, (mO X e ∅).getD s false = true ↔ s = c ∨ s = g) (hg : e g = 0) (sw : Bool)
    (h22 : ((m₂.getD g 0 : ℕ) : ℤ) * X g - (m₀.getD g 0 : ℕ) * X g ≤ 22) (hoff : ((m₀.getD c 0 : ℕ) : ℤ) * X c + (m₀.getD g 0 : ℕ) * X g = -20 - b)
    (hkey : key (mO X e ∅) (List.ofFn X) = if sw then [X g, X c] else [X c, X g]) {v : List ℤ} {Ls : List Cert} (hLs : Ls.all (okC c) = true)
    (hv : m₀.getD c 0 ≠ 0 → v.length = 8 ∧ ∀ s : Fin 8, v.getD s 0 = ((Z8.filter fun l : List ℤ => l.getD c 0 = (m₀.getD c 0 : ℕ)).map (·.getD s 0)).sum)
    (h : side (mO X e ∅) sw c (m₀.getD c 0) (m₀.getD g 0) v Ls ts b = true) : False := by
  obtain ⟨c', h1, h2⟩ := hc
  obtain rfl : c' = c := ((hS c').1 ((L.hSo c').2 (.inr (.inl h1)))).resolve_right fun h => h1 (by rw [h, hg])
  have hoth : ∀ s, s ≠ c' → e s = 0 := fun s hs => by
    by_contra h3
    exact ((hS s).1 ((L.hSo s).2 (.inr (.inl h3)))).elim hs fun h => h3 (by rw [h, hg])
  have hXg : 2 < X g := (((L.hSo g).1 ((hS g).2 (.inr rfl))).resolve_left (Finset.notMem_empty g)).resolve_left fun h => h hg
  have hlt : ∀ s : Fin 8, m₀.getD s 0 ≤ m₂.getD s 0 := by
    have : ∀ {l m : List ℕ}, l.length = m.length → leL l m = true → ∀ s : ℕ, l.getD s 0 ≤ m.getD s 0 := fun {l} => by
      induction l with
      | nil => intro m _ _ s; simp
      | cons x l ih =>
        intro m hl h s
        obtain ⟨y, m, rfl⟩ := List.exists_cons_of_length_eq_add_one hl.symm
        rw [leL, Bool.and_eq_true, decide_eq_true_iff] at h
        rcases s with _ | s
        · simpa using h.1
        · simpa using ih (by simpa using hl) h.2 s
    exact fun s => this ((sum_posE8 _ L.h₀).2.trans (sum_posE8 _ hm₂).2.symm) hle s
  have hne : m₀.getD g 0 < m₂.getD g 0 := by
    refine lt_of_le_of_ne (hlt g) fun h3 => ?_
    have h4 : key (mO X e ∅) m₂ = key (mO X e ∅) m₀ := (key_congr 0 (L.hS.trans (sum_posE8 _ hm₂).2.symm) ((sum_posE8 _ hm₂).2.trans (sum_posE8 _ L.h₀).2.symm)).2
      (forall_lt8 (fun i hi hi' => by rw [List.getD_eq_default _ _ (by rw [L.hS]; exact hi)] at hi'; cases hi') fun s hs => by
        rcases (hS s).1 hs with rfl | rfl
        · exact hE _ h1
        · exact h3.symm)
    exact far_check m₀ L.h₀ m₂ hm₂ hle (h20 h4) c' g (hE _ h1).symm h2 hcg.symm h3
  have hX22 : X g ≤ 22 := by
    have h3 : ((m₀.getD g 0 : ℕ) : ℤ) + 1 ≤ (m₂.getD g 0 : ℕ) := by exact_mod_cast hne
    nlinarith
  obtain ⟨t, ht⟩ : ∃ t : ℕ, X g = ((t + 3 : ℕ) : ℤ) := ⟨(X g - 3).toNat, by push_cast; omega⟩
  obtain ⟨h5, h6⟩ := hv h2
  have hsum : dotL v (List.ofFn X) = 0 := sum_level' H (m := m₀) ⟨c', h1, h2⟩ (P := fun l => l.getD c' 0 = (m₀.getD c' 0 : ℕ)) (fun l hl => ⟨fun h s hs => by
    by_cases h7 : s = c'
    · rw [h7]; exact h
    · exact absurd (hoth s h7) hs, fun h => h c' h1⟩) h5 h6
  rw [side, Bool.or_eq_true, beq_iff_eq] at h
  have h7 := List.all_eq_true.1 (h.resolve_left h2) t (List.mem_range.2 (by push_cast at ht; omega))
  have h8 : ((20 + b + m₀.getD g 0 * (t + 3) : ℕ) : ℤ) = (m₀.getD c' 0 : ℕ) * (-X c') := by
    rw [ht] at hoff; push_cast at hoff ⊢; linarith
  have h9 : (0 : ℤ) < (m₀.getD c' 0 : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero h2
  have h10 : 0 ≤ -X c' := by
    by_contra h11
    have : ((m₀.getD c' 0 : ℕ) : ℤ) * (-X c') < 0 := mul_neg_of_pos_of_neg h9 (not_le.1 h11)
    rw [← h8] at this; exact absurd this (not_lt.2 (Int.natCast_nonneg _))
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le h10
  have h11 : 20 + b + m₀.getD g 0 * (t + 3) = m₀.getD c' 0 * d := by rw [hd] at h8; exact_mod_cast h8
  have h12 : -(d : ℤ) = X c' := by rw [← hd, neg_neg]
  simp only [h11, Nat.mul_mod_right, beq_self_eq_true, Bool.not_true, Bool.false_or, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero h2), h12, ← ht, ← hkey, L.fill, hsum] at h7
  exact okP_false H hLs h7 h1 hoth

theorem case2 (H : CaseI X e) {m₀ m₁ ts m₂ : List ℕ} {b : ℕ} (L : Leaf X e ∅ (mO X e ∅) m₀ m₁ ts b) (hc : ∃ c, e c ≠ 0 ∧ m₀.getD c 0 ≠ 0) (hm₂ : m₂ ∈ posE8) (hle : leL m₀ m₂ = true)
    (hE : ∀ s, e s ≠ 0 → m₂.getD s 0 = m₀.getD s 0) (h22 : dotL (castL (key (mO X e ∅) m₂)) (key (mO X e ∅) (List.ofFn X)) - dotL (castL (key (mO X e ∅) m₀)) (key (mO X e ∅) (List.ofFn X)) ≤ 22)
    (h20 : key (mO X e ∅) m₂ = key (mO X e ∅) m₀ → m₀.sum + 20 ≤ m₂.sum) {E : Ent2} (hT : E ∈ tab2) (hES : E.S = mO X e ∅)
    (hEk : [E.k₀, E.k₁] = key (mO X e ∅) m₀) : False := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := pos2 E hT
  obtain ⟨c, hc0⟩ : ∃ c : Fin 8, (c : ℕ) = E.c₀ := ⟨⟨_, h1⟩, rfl⟩
  obtain ⟨g, hg0⟩ : ∃ g : Fin 8, (g : ℕ) = E.c₁ := ⟨⟨_, h2⟩, rfl⟩
  rw [hES, ← hc0, ← hg0] at h4
  rw [hES, ← hc0, ← hg0] at h5
  have h5' : ∀ s : Fin 8, (mO X e ∅).getD s false = true ↔ s = c ∨ s = g := fun s => (h5 s).trans (by rw [Fin.ext_iff, Fin.ext_iff])
  have hcg : c ≠ g := fun h => h3 (by rw [← hc0, ← hg0, h])
  have hkX : ∀ {α : Type} (d : α) (l : List α), l.length = 8 → key (mO X e ∅) l = [l.getD c d, l.getD g d] := fun d l hl => by
    have := key_eq_pos d l (mO X e ∅) 0 (by rw [zero_add, L.hS, hl])
    rwa [List.drop_zero, h4] at this
  have hkm := hkX 0 m₀ (sum_posE8 _ L.h₀).2
  have hkm₂ := hkX 0 m₂ (sum_posE8 _ hm₂).2
  have hkx := hkX 0 (List.ofFn X) List.length_ofFn
  rw [ofFn_getD, ofFn_getD] at hkx
  rw [hkm, List.cons.injEq, List.cons.injEq] at hEk
  obtain ⟨hk0, hk1, -⟩ := hEk
  have h9 := full_sound (by rw [hES]; exact L.hS) (List.all_eq_true.1 check2 E hT) (by rw [hES]; exact L.len) L.two (b := b) (by rw [hES, hk0, hk1, ← hkm]; exact L.ap)
  rw [hES, hk0, hk1, ← hkm, leaf2] at h9
  have h10 := List.all_eq_true.1 h9 b L.pr
  rw [Bool.and_eq_true, Bool.and_eq_true] at h10
  obtain ⟨g1, g2, g3⟩ := h10
  have hoff := L.off
  rw [hkm, hkx] at hoff
  rw [hkm₂, hkm, hkx] at h22
  simp only [castL, List.map_cons, List.map_nil, dotL, add_zero] at hoff h22
  have hlev := level_check E hT
  have hcert := List.all_eq_true.1 cert_check2 E hT
  rw [Bool.and_eq_true] at hcert
  rw [hES] at g2 g3
  by_cases hec : e c = 0
  · refine side_false H L hc hm₂ hle hE h20 (c := g) (g := c) hcg.symm (fun s => (h5' s).trans or_comm) hec true ?_ ?_ hkx (v := E.s₁) (by rw [hg0]; exact hcert.2) ?_ (by rw [← hk0, ← hk1, hg0]; exact g3)
    · by_cases heg : e g = 0
      · obtain ⟨c', h1, h2⟩ := hc
        exact absurd (((h5' c').1 ((L.hSo c').2 (.inr (.inl h1)))).elim (fun h => by rw [h, hec]) fun h => by rw [h, heg]) h1
      · have := hE g heg; rw [this] at h22; linarith
    · linarith
    · rw [← hk1, hg0]; exact fun h => ⟨h7 h, hlev.2 h⟩
  · by_cases heg : e g = 0
    · refine side_false H L hc hm₂ hle hE h20 (c := c) (g := g) hcg h5' heg false ?_ hoff hkx (v := E.s₀) (by rw [hc0]; exact hcert.1) ?_ (by rw [← hk0, ← hk1, hc0]; exact g2)
      · have := hE c hec; rw [this] at h22; linarith
      · rw [← hk0, hc0]; exact fun h => ⟨h6 h, hlev.1 h⟩
    · have h11 := L.sum (full_sum H L hc fun s hs => ((h5' s).1 hs).elim (fun h => by rwa [h]) fun h => by rwa [h])
      rw [h11] at g1; simp at g1

/-- The meaning of the test `opn`. -/
theorem opn_sound {S : List Bool} {k ts : List ℕ} {b : ℕ} {c₀ c₁ c₂ : Bool} (h : opn (S, k, ts, b) [c₀, c₁, c₂] = true) {a₀ a₁ a₂ : ℤ} {k₀ k₁ k₂ : ℕ}
    (ha : key S (lsum (fill S [c₀, c₁, c₂] (List.replicate 5 false)) (castL (key [c₀, c₁, c₂] k))) = [a₀, a₁, a₂]) (hk : k = [k₀, k₁, k₂]) {y₀ y₁ y₂ : ℤ}
    (h1 : (k₀ : ℤ) * y₀ + (k₁ * y₁ + k₂ * y₂) = -20 - b) (h2 : a₀ * y₀ + (a₁ * y₁ + a₂ * y₂) + dotL (keep S (lsum (fill S [c₀, c₁, c₂] (List.replicate 5 false)) (castL (key [c₀, c₁, c₂] k)))) (castL ts) = 0)
    {t : ℕ} (ht : t < 20) (hi : (c₀ = false ∧ y₀ = t + 3) ∨ (c₁ = false ∧ y₁ = t + 3) ∨ (c₂ = false ∧ y₂ = t + 3)) : pt S [c₀, c₁, c₂] (fill S [c₀, c₁, c₂] (List.replicate 5 false)) k ts [y₀, y₁, y₂] = true := by
  have h3 := List.all_eq_true.1 h t (List.mem_range.2 ht)
  rw [Bool.and_eq_true, Bool.and_eq_true] at h3
  obtain ⟨g0, g1, g2⟩ := h3
  simp only [ha] at g0 g1 g2
  have hk0 : k.getD 0 0 = k₀ := by rw [hk]; rfl
  have hk1 : k.getD 1 0 = k₁ := by rw [hk]; rfl
  have hk2 : k.getD 2 0 = k₂ := by rw [hk]; rfl
  simp only [hk0, hk1, hk2] at g0 g1 g2
  rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have g := (Bool.or_eq_true_iff.1 g0).resolve_left Bool.false_ne_true
    simp only [List.getD_cons_zero, List.getD_cons_succ] at g
    refine two_sound g ?_ ?_ <;> linarith
  · have g := (Bool.or_eq_true_iff.1 g1).resolve_left Bool.false_ne_true
    simp only [List.getD_cons_zero, List.getD_cons_succ] at g
    refine two_sound g ?_ ?_ <;> linarith
  · have g := (Bool.or_eq_true_iff.1 g2).resolve_left Bool.false_ne_true
    simp only [List.getD_cons_zero, List.getD_cons_succ] at g
    refine two_sound g ?_ ?_ <;> linarith

theorem case3 (H : CaseI X e) {m₀ m₁ ts m₂ : List ℕ} {b : ℕ} (L : Leaf X e ∅ (mO X e ∅) m₀ m₁ ts b) (hc : ∃ c, e c ≠ 0 ∧ m₀.getD c 0 ≠ 0) (hm₂ : m₂ ∈ posE8) (hle : leL m₀ m₂ = true)
    (hE : ∀ s, e s ≠ 0 → m₂.getD s 0 = m₀.getD s 0) (h22 : dotL (castL (key (mO X e ∅) m₂)) (key (mO X e ∅) (List.ofFn X)) - dotL (castL (key (mO X e ∅) m₀)) (key (mO X e ∅) (List.ofFn X)) ≤ 22)
    (h20 : key (mO X e ∅) m₂ = key (mO X e ∅) m₀ → m₀.sum + 20 ≤ m₂.sum) (hT : (mO X e ∅, key (mO X e ∅) m₀) ∈ tab3) : False := by
  have h9 := full_sound L.hS (List.all_eq_true.1 check3 _ hT) L.len L.two L.ap
  have h10 := List.all_eq_true.1 h9 b L.pr
  rw [List.any_eq_true] at h10
  obtain ⟨⟨S, k, xs, b'⟩, hy, h11⟩ := h10
  simp only [Bool.and_eq_true, beq_iff_eq] at h11
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h11
  have hm8 := (sum_posE8 _ L.h₀).2
  rcases split3_check _ hy with ho | ⟨z, hz, hz'⟩
  swap
  · have h12 := kill3_check z hz
    rw [hz'] at h12
    refine kill_false H.facts (clo_key H.he H.hX L.hS (fun s hs => ((L.hSo s).1 hs).resolve_left (Finset.notMem_empty s)) (castL (key (mO X e ∅) m₀))) (z := false) (fun h => absurd ?_ L.k0) (kd := z.2) (by rw [L.vals]; exact h12)
    have h13 : key (mO X e ∅) (List.replicate 8 0) = key (mO X e ∅) m₀ := castL_inj ((key_map _ _ _).symm.trans h)
    have h14 := sum_key_keep (S := mO X e ∅) (l := List.replicate 8 0) L.hS
    rw [h13, List.sum_replicate, smul_zero] at h14
    omega
  obtain ⟨o₀, o₁, o₂, n1, n2, n3, n4, n5, n6⟩ := pos3 _ hT
  have hkX : ∀ {α : Type} (d : α) (l : List α), l.length = 8 → key (mO X e ∅) l = [l.getD o₀ d, l.getD o₁ d, l.getD o₂ d] := fun d l hl => by
    have := key_eq_pos d l (mO X e ∅) 0 (by rw [zero_add, L.hS, hl])
    rwa [List.drop_zero, n5] at this
  have hkm := hkX 0 m₀ hm8
  have hkm₂ := hkX 0 m₂ (sum_posE8 _ hm₂).2
  have hkx := hkX 0 (List.ofFn X) List.length_ofFn
  rw [ofFn_getD, ofFn_getD, ofFn_getD] at hkx
  set C : List Bool := [decide (e o₀ ≠ 0), decide (e o₁ ≠ 0), decide (e o₂ ≠ 0)] with hC
  set M := fill (mO X e ∅) C (List.replicate 5 false) with hMdef
  have hMo : M = List.ofFn fun s => decide (e s ≠ 0) := by
    have hg : ∀ s : Fin 8, (List.ofFn fun s => decide (e s ≠ 0)).getD s false = decide (e s ≠ 0) := fun s => by simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, s.2, dite_true, Option.getD_some]
    have h1 := hkX false (List.ofFn fun s => decide (e s ≠ 0)) List.length_ofFn
    rw [hg, hg, hg, ← hC] at h1
    have h2 : keep (mO X e ∅) (List.ofFn fun s => decide (e s ≠ 0)) = List.replicate 5 false := by
      refine List.eq_replicate_iff.2 ⟨(length_keep (L.hS.trans List.length_ofFn.symm)).trans n4, fun x hx => ?_⟩
      obtain ⟨i, h3, h4, rfl⟩ := mem_keep false (L.hS.trans List.length_ofFn.symm) hx
      rw [List.length_ofFn] at h3
      rw [hg ⟨i, h3⟩, decide_eq_false_iff_not]
      exact fun h5 => by have := (L.hSo ⟨i, h3⟩).2 (.inr (.inl h5)); rw [this] at h4; cases h4
    rw [hMdef, ← h1, ← h2]
    exact fill_key_keep (L.hS.trans List.length_ofFn.symm)
  have hM : ∀ s : Fin 8, M.getD s false = true ↔ e s ≠ 0 := fun s => by
    rw [hMo]; simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, s.2, dite_true, Option.getD_some, decide_eq_true_iff]
  have hM8 : M.length = 8 := by rw [hMo]; exact List.length_ofFn
  have hkM : key M m₀ = key C (key (mO X e ∅) m₀) := key_fill (L.hS.trans hm8.symm) n4.symm (by rw [L.hS]; rfl)
  have hsum : dotL (lsum M (castL (key C (key (mO X e ∅) m₀)))) (List.ofFn X) = 0 := by
    refine sum_level' H (m := m₀) hc (P := fun l => key M l = castL (key C (key (mO X e ∅) m₀))) (fun l hl => ?_) List.length_ofFn fun s => ofFn_getD s
    rw [← hkM, key_iff hM8 (length_Z8 l hl) hm8]
    exact forall_congr' fun s => by rw [hM]
  set v := lsum M (castL (key C (key (mO X e ∅) m₀))) with hv
  have hv8 : v.length = 8 := List.length_ofFn
  rw [dotL_split (S := mO X e ∅) (L.hS.trans hv8.symm) (hv8.trans List.length_ofFn.symm), L.ke, hkx, hkX 0 v hv8] at hsum
  have hoff := L.off
  rw [hkm, hkx] at hoff
  have hlt : ∀ s : Fin 8, m₀.getD s 0 ≤ m₂.getD s 0 := by
    have : ∀ {l m : List ℕ}, l.length = m.length → leL l m = true → ∀ s : ℕ, l.getD s 0 ≤ m.getD s 0 := fun {l} => by
      induction l with
      | nil => intro m _ _ s; simp
      | cons x l ih =>
        intro m hl h s
        obtain ⟨y, m, rfl⟩ := List.exists_cons_of_length_eq_add_one hl.symm
        rw [leL, Bool.and_eq_true, decide_eq_true_iff] at h
        rcases s with _ | s
        · simpa using h.1
        · simpa using ih (by simpa using hl) h.2 s
    exact fun s => this (hm8.trans (sum_posE8 _ hm₂).2.symm) hle s
  have hbig : ∀ s : Fin 8, s = o₀ ∨ s = o₁ ∨ s = o₂ → e s = 0 → 2 < X s := fun s hs h0 => (((L.hSo s).1 ((n6 s).2 hs)).resolve_left (Finset.notMem_empty s)).resolve_left fun h => h h0
  have hne : key (mO X e ∅) m₂ ≠ key (mO X e ∅) m₀ := fun h => by
    obtain ⟨c, h1, h2⟩ := hc
    have h3 := (n6 c).1 ((L.hSo c).2 (.inr (.inl h1)))
    have h4 : ∀ t : Fin 8, t = o₀ ∨ t = o₁ ∨ t = o₂ → m₀.getD t 0 = m₂.getD t 0 := by
      rw [hkm, hkm₂] at h
      simp only [List.cons.injEq, and_true] at h
      rintro t (rfl | rfl | rfl)
      exacts [h.1.symm, h.2.1.symm, h.2.2.symm]
    have h5 := far_check m₀ L.h₀ m₂ hm₂ hle (h20 h) c
    rcases h3 with rfl | rfl | rfl
    · exact h5 o₁ (h4 _ (.inl rfl)) h2 n1.symm (h4 _ (.inr (.inl rfl)))
    · exact h5 o₀ (h4 _ (.inr (.inl rfl))) h2 n1 (h4 _ (.inl rfl))
    · exact h5 o₀ (h4 _ (.inr (.inr rfl))) h2 n2 (h4 _ (.inl rfl))
  -- the point
  have hpt : pt (mO X e ∅) C M (key (mO X e ∅) m₀) xs [X o₀, X o₁, X o₂] = true → False := fun h => by
    rw [pt, Bool.or_eq_true, Bool.or_eq_true, ← hkx, L.fill] at h
    rcases h with h | h | h
    · rw [Bool.not_eq_true', hkx, hC] at h
      have h1 : ∀ s : Fin 8, s = o₀ ∨ s = o₁ ∨ s = o₂ → (decide (e s ≠ 0) || decide (2 < X s)) = true := fun s hs => by
        by_cases h0 : e s = 0
        · rw [decide_eq_true (hbig s hs h0), Bool.or_true]
        · rw [decide_eq_true h0, Bool.true_or]
      simp only [List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, h1 o₀ (.inl rfl), h1 o₁ (.inr (.inl rfl)), h1 o₂ (.inr (.inr rfl)), Bool.and_true] at h
      cases h
    · have h1 : jmp (mO X e ∅) C (key (mO X e ∅) m₀) (key (mO X e ∅) (List.ofFn X)) = true := by
        refine List.any_eq_true.2 ⟨m₂, hm₂, ?_⟩
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq, decide_eq_true_iff]
        refine ⟨hne, leL_key hle, ?_, h22⟩
        have hk2 : key M m₂ = key C (key (mO X e ∅) m₂) := key_fill (L.hS.trans (sum_posE8 _ hm₂).2.symm) n4.symm (by rw [L.hS]; rfl)
        rw [← hk2, ← hkM]
        exact (key_congr 0 (hM8.trans (sum_posE8 _ hm₂).2.symm) ((sum_posE8 _ hm₂).2.trans hm8.symm)).2
          (forall_lt8 (fun i hi hi' => by rw [List.getD_eq_default _ _ (by rw [hM8]; exact hi)] at hi'; cases hi') fun s hs => hE s ((hM s).1 hs))
      rw [h1] at h; cases h
    · rw [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, List.any_eq_true] at h
      rcases h with ⟨z, h1, h2⟩ | ⟨h1, z, h2, h3⟩
      · rw [Bool.and_eq_true, beq_iff_eq] at h2
        exact cert_false H (List.all_eq_true.1 cert3_check z h1) h2.2 fun s hs => (hM s).1 (by rw [hs]; exact h2.1)
      · rw [beq_iff_eq] at h1 h3
        rw [h1] at hM
        refine twice_false H h2 h3 ((hM 0).1 rfl) fun s hs => ?_
        by_contra h4
        have h5 := (hM s).2 h4
        revert hs h5
        clear * -
        revert s; decide
  have hks : (key C (key (mO X e ∅) m₀)).sum ≠ 0 := by
    obtain ⟨c, h1, h2⟩ := hc
    have h3 := (n6 c).1 ((L.hSo c).2 (.inr (.inl h1)))
    have h4 : ∀ (a b c : Bool) (x y z : ℕ), (a = true ∧ x ≠ 0) ∨ (b = true ∧ y ≠ 0) ∨ (c = true ∧ z ≠ 0) → (key [a, b, c] [x, y, z]).sum ≠ 0 := by
      intro a b c x y z h
      cases a <;> cases b <;> cases c <;> simp [key] at h ⊢ <;> omega
    rw [hkm, hC]
    refine h4 _ _ _ _ _ _ ?_
    rcases h3 with rfl | rfl | rfl
    · exact .inl ⟨decide_eq_true h1, h2⟩
    · exact .inr (.inl ⟨decide_eq_true h1, h2⟩)
    · exact .inr (.inr ⟨decide_eq_true h1, h2⟩)
  have ho1 := open3_check _ ho _ _ _ hks
  -- the difference
  have hD : ∀ s : Fin 8, s = o₀ ∨ s = o₁ ∨ s = o₂ → 0 ≤ ((m₂.getD s 0 : ℕ) - (m₀.getD s 0 : ℕ) : ℤ) * X s ∧ (m₂.getD s 0 ≠ m₀.getD s 0 → e s = 0 ∧ X s ≤ ((m₂.getD s 0 : ℕ) - (m₀.getD s 0 : ℕ) : ℤ) * X s) := fun s hs => by
    by_cases h0 : e s = 0
    · have h1 := hbig s hs h0
      have h2 : ((m₀.getD s 0 : ℕ) : ℤ) ≤ (m₂.getD s 0 : ℕ) := by exact_mod_cast hlt s
      refine ⟨mul_nonneg (by omega) (by omega), fun h3 => ⟨h0, ?_⟩⟩
      have h4 : (1 : ℤ) ≤ (m₂.getD s 0 : ℕ) - (m₀.getD s 0 : ℕ) := by have := hlt s; omega
      nlinarith
    · rw [hE s h0]; exact ⟨by simp, fun h => absurd rfl h⟩
  rw [hkm₂, hkm, hkx] at h22
  simp only [castL, List.map_cons, List.map_nil, dotL, add_zero] at hoff h22 hsum
  have d0 := hD o₀ (.inl rfl)
  have d1 := hD o₁ (.inr (.inl rfl))
  have d2 := hD o₂ (.inr (.inr rfl))
  have hf : ∀ {s : Fin 8}, e s = 0 → decide (e s ≠ 0) = false := fun h => decide_eq_false fun h' => h' h
  have hall : ∀ s : Fin 8, s = o₀ ∨ s = o₁ ∨ s = o₂ → e s = 0 → X s ≤ 22 → ∃ t : ℕ, t < 20 ∧ (t : ℤ) + 3 = X s := fun s hs h0 h1 => ⟨(X s - 3).toNat, by have := hbig s hs h0; omega, by have := hbig s hs h0; omega⟩
  have hex : m₂.getD o₀ 0 ≠ m₀.getD o₀ 0 ∨ m₂.getD o₁ 0 ≠ m₀.getD o₁ 0 ∨ m₂.getD o₂ 0 ≠ m₀.getD o₂ 0 := by
    by_contra! h
    exact hne (by rw [hkm, hkm₂, h.1, h.2.1, h.2.2])
  have hdone : (∃ t : ℕ, t < 20 ∧ ((decide (e o₀ ≠ 0) = false ∧ X o₀ = t + 3) ∨ (decide (e o₁ ≠ 0) = false ∧ X o₁ = t + 3) ∨ (decide (e o₂ ≠ 0) = false ∧ X o₂ = t + 3))) → False := fun ⟨t, ht, h⟩ =>
    hpt (opn_sound ho1 (hkX 0 v hv8) hkm hoff hsum ht h)
  rcases hex with h | h | h
  · obtain ⟨h0, h1⟩ := d0.2 h
    obtain ⟨t, h2, h3⟩ := hall o₀ (.inl rfl) h0 (by linarith [d1.1, d2.1])
    exact hdone ⟨t, h2, .inl ⟨hf h0, h3.symm⟩⟩
  · obtain ⟨h0, h1⟩ := d1.2 h
    obtain ⟨t, h2, h3⟩ := hall o₁ (.inr (.inl rfl)) h0 (by linarith [d0.1, d2.1])
    exact hdone ⟨t, h2, .inr (.inl ⟨hf h0, h3.symm⟩)⟩
  · obtain ⟨h0, h1⟩ := d2.2 h
    obtain ⟨t, h2, h3⟩ := hall o₂ (.inr (.inr rfl)) h0 (by linarith [d0.1, d1.1])
    exact hdone ⟨t, h2, .inr (.inr ⟨hf h0, h3.symm⟩)⟩

/-- **The first case does not occur.** -/
theorem caseI_false (H : CaseI X e) : False := by
  obtain ⟨m₀, m₁, ts, b, L, hc, m₂, hm₂, hle, hE, h22, h20⟩ := H.exists_leaf
  have h := L.mem_tabs
  rw [tabs, List.mem_append, List.mem_append, List.mem_append, List.mem_map, List.mem_map] at h
  rcases h with h | ⟨E, h, h'⟩ | ⟨E, h, h'⟩ | h
  · exact case0 L hc hm₂ hle hE h20 h
  · exact case1 H L hc h (Prod.mk.inj h').1 (Prod.mk.inj h').2
  · exact case2 H L hc hm₂ hle hE h22 h20 h (Prod.mk.inj h').1 (Prod.mk.inj h').2
  · exact case3 H L hc hm₂ hle hE h22 h20 h

end

end Eleven
end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
