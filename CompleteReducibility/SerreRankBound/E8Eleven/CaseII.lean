/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.E8Eleven.CaseI
import CompleteReducibility.SerreRankBound.E8Eleven.CheckE

/-!
# Images of `SL₂` in `E₈`, characteristic `11`: the second case

* `caseII_false`: there are no data as in `CaseII`, where some values of the roots are not divisible by `q`.
-/

set_option linter.unusedSectionVars false

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1
namespace Eleven

/-! ### Lists -/

theorem zer8_getD : ∀ s : Fin 8, (zer 8).getD s 0 = 0 := by decide

theorem fill0_length : ∀ {S : List Bool} {l : List ℤ}, S.length = l.length → (fill0 S (keep S l)).length = S.length
  | [], [], _ => rfl
  | true :: S, x :: l, h => by rw [keep, fill0, List.length_cons, fill0_length (S := S) (l := l) (by simpa using h), List.length_cons]
  | false :: S, x :: l, h => by rw [keep, fill0, List.length_cons, fill0_length (S := S) (l := l) (by simpa using h), List.length_cons]

theorem fill0_getD : ∀ {S : List Bool} {l : List ℤ}, S.length = l.length → ∀ s : ℕ, (fill0 S (keep S l)).getD s 0 = if S.getD s false = true then 0 else l.getD s 0
  | [], [], _, s => by simp [fill0]
  | true :: S, x :: l, h, 0 => by simp [fill0, keep]
  | false :: S, x :: l, h, 0 => by simp [fill0, keep]
  | true :: S, x :: l, h, s + 1 => by rw [keep, fill0, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ]; exact fill0_getD (by simpa using h) s
  | false :: S, x :: l, h, s + 1 => by rw [keep, fill0, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ]; exact fill0_getD (by simpa using h) s

theorem dotL_fill0 : ∀ {S : List Bool} {l l' : List ℤ}, S.length = l.length → S.length = l'.length → dotL l' (fill0 S (keep S l)) = dotL (keep S l') (keep S l)
  | [], [], [], _, _ => rfl
  | true :: S, x :: l, y :: l', h, h' => by rw [keep, keep, fill0, dotL, mul_zero, zero_add]; exact dotL_fill0 (by simpa using h) (by simpa using h')
  | false :: S, x :: l, y :: l', h, h' => by rw [keep, keep, fill0, dotL, dotL, dotL_fill0 (S := S) (by simpa using h) (by simpa using h')]

theorem fill_key_getD : ∀ {S : List Bool} {l T : List ℕ} {s : ℕ}, S.length = l.length → nk S ≤ T.length → S.getD s false = true → (fill S (key S l) T).getD s 0 = l.getD s 0
  | [], [], _, _, _, _, h => by simp at h
  | true :: S, x :: l, T, 0, _, _, _ => by simp [key, fill]
  | true :: S, x :: l, T, s + 1, h, h', h2 => by
    rw [key, fill, List.getD_cons_succ, List.getD_cons_succ]
    exact fill_key_getD (S := S) (by simpa using h) (by simpa [nk] using h') (by simpa using h2)
  | false :: S, x :: l, [], s, h, h', _ => by simp [nk] at h'
  | false :: S, x :: l, t :: T, 0, _, _, h => by simp at h
  | false :: S, x :: l, t :: T, s + 1, h, h', h2 => by
    rw [key, fill, List.getD_cons_succ, List.getD_cons_succ]
    exact fill_key_getD (S := S) (by simpa using h) (by simpa [nk] using h') (by simpa using h2)

theorem kf_eq {S : List Bool} (hS : S.length = 8) {m : List ℕ} (hm : m.length = 8) {s : Fin 8} (hs : S.getD s false = true) : kf S (key S m) s = m.getD s 0 :=
  fill_key_getD (hS.trans hm.symm) (by rw [List.length_replicate, ← hS]; exact List.length_filter_le _ _) hs

section
variable {X e : Fin 8 → ℤ} {A : Finset (Fin 8)}

theorem count_eq (P : List ℤ → Prop) [DecidablePred P] (v : ℤ) : (Z8.filter fun l => P l ∧ val X l = v).length = ((Z8.filter P).map (val X)).count v := by
  rw [List.count, List.countP_map, List.countP_eq_length_filter, List.filter_filter]
  congr 1
  refine List.filter_congr fun l _ => ?_
  by_cases h2 : P l <;> by_cases h3 : val X l = v <;> simp [h2, h3]

/-- The sum of a level is zero. -/
theorem sum_levelII (H : CaseII X e A) {n : ℤ} (hn : n ≠ 0) {P : List ℤ → Prop} [DecidablePred P] (hP : ∀ l ∈ Z8, P l ↔ UA A l ∧ val e l = n) : ((Z8.filter P).map (val X)).sum = 0 := by
  rw [List.filter_congr fun l hl => decide_eq_decide.2 (hP l hl)]
  exact Model.sum_zero fun v => H.sym n hn v

/-- The level is one fibre, if there is only one simple root in `S` outside `A`. -/
theorem sum_full (H : CaseII X e A) {m₀ m₁ ts : List ℕ} {b : ℕ} (L : Leaf X e A (mO X e A) m₀ m₁ ts b) (hU : UA A (castL m₀)) (hn : 0 < val e (castL m₀)) {c : Fin 8} (hc : 0 < e c) (hcA : c ∉ A)
    (hS : ∀ s : Fin 8, (mO X e A).getD s false = true → s ∈ A ∨ s = c) : ((Z8.filter fun l => key (mO X e A) l = castL (key (mO X e A) m₀)).map (val X)).sum = 0 := by
  have h8 := (sum_posE8 _ L.h₀).2
  have hv : ∀ l, UA A l → val e l = l.getD c 0 * e c := fun l hl => Finset.sum_eq_single c (fun s _ hs => by
    by_cases h : s ∈ A
    · rw [hl s h, zero_mul]
    · rw [show e s = 0 from by by_contra h1; exact (hS s ((L.hSo s).2 (.inr (.inl h1)))).elim h hs, mul_zero]) fun h => absurd (Finset.mem_univ c) h
  refine sum_levelII H hn.ne' fun l hl => (key_iff L.hS (length_Z8 l hl) h8).trans ⟨fun h => ?_, fun ⟨h1, h2⟩ s hs => ?_⟩
  · have h1 : UA A l := fun s hs => by rw [h s ((L.hSo s).2 (.inl hs)), ← getD_castL]; exact hU s hs
    refine ⟨h1, ?_⟩
    rw [hv l h1, hv _ hU, h c ((L.hSo c).2 (.inr (.inl hc.ne'))), getD_castL]
  · rcases hS s hs with h | rfl
    · rw [h1 s h, ← getD_castL]; exact (hU s h).symm
    · rw [hv l h1, hv _ hU] at h2
      rw [← getD_castL]; exact mul_right_cancel₀ hc.ne' h2

/-- The final contradiction for given weights. -/
theorem certA_false (H : CaseII X e A) {a p q : Fin 8} (hA : ∀ s, s ∈ A ↔ s = a) (hpq : p ≠ q) (h0 : ∀ s, s ≠ a → s ≠ p → s ≠ q → e s = 0) {w₁ w₂ u v : ℤ} (hu : 0 < u) (hv : 0 < v)
    (h1 : u * w₁ = v * e p) (h2 : u * w₂ = v * e q) (hX : ((certA.any fun z => z.1 == ((a : ℕ), (p : ℕ), (q : ℕ)) && (z.2.1 == (w₁, w₂) && z.2.2.1 == List.ofFn X)) ||
      (((a : ℕ), (p : ℕ), (q : ℕ)) == (7, 0, 6) && ((w₁, w₂) == (1, 0) && List.ofFn X == eigX))) = true) : False := by
  have hval : ∀ l, UA A l → u * (w₁ * l.getD p 0 + w₂ * l.getD q 0) = v * val e l := fun l hl => by
    have h3 : val e l = l.getD p 0 * e p + l.getD q 0 * e q := Finset.sum_eq_add p q hpq (fun s _ hs => by
      by_cases h : s = a
      · rw [hl s ((hA s).2 h), zero_mul]
      · rw [h0 s h hs.1 hs.2, mul_zero]) (fun h => absurd (Finset.mem_univ p) h) fun h => absurd (Finset.mem_univ q) h
    rw [h3]; linear_combination l.getD (p : ℕ) 0 * h1 + l.getD (q : ℕ) 0 * h2
  have hUA : ∀ l, UA A l ↔ l.getD a 0 = 0 := fun l => ⟨fun h => h a ((hA a).2 rfl), fun h s hs => by rw [(hA s).1 hs]; exact h⟩
  have hclo : ∀ m : ℤ, Model.Clo (UA A) (LStep e A) fun l => l.getD a 0 = 0 ∧ w₁ * l.getD p 0 + w₂ * l.getD q 0 = m := fun m => by
    refine ⟨fun l h => (hUA l).2 h.1, fun l l' _ _ ⟨g1, g2, g3⟩ => ?_⟩
    have g4 : w₁ * l.getD p 0 + w₂ * l.getD q 0 = w₁ * l'.getD p 0 + w₂ * l'.getD q 0 := mul_left_cancel₀ hu.ne' (by rw [hval l g1, hval l' g2, g3])
    show (_ ∧ _) ↔ (_ ∧ _)
    rw [g4]; exact and_congr_left fun _ => ⟨fun _ => (hUA l').1 g2, fun _ => (hUA l).1 g1⟩
  have hmap : ∀ m, (lv a p q w₁ w₂ m).map (val X) = (lv a p q w₁ w₂ m).map fun l => dotL l (List.ofFn X) := fun m => List.map_congr_left fun l hl => val_eq_dotL (length_Z8 l (List.mem_filter.1 hl).1)
  have hzer : ∀ m : ℤ, ((zer 8).getD a 0 = 0 ∧ w₁ * (zer 8).getD p 0 + w₂ * (zer 8).getD q 0 = m) → m = 0 := fun m h => by
    rw [← h.2, zer8_getD, zer8_getD, mul_zero, mul_zero, add_zero]
  rw [Bool.or_eq_true, List.any_eq_true] at hX
  rcases hX with ⟨⟨⟨a', p', q'⟩, ⟨w₁', w₂'⟩, X', m, r⟩, h3, h4⟩ | h3
  · simp only [Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq] at h4
    obtain ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩ := h4
    have h5 := certA_check _ h3
    rcases r with t | kd
    · simp only [okA, ← hmap, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h5
      refine h5.2 ?_
      rw [lv, ← count_eq, ← count_eq]
      by_cases h6 : ∃ l ∈ Z8, l.getD a 0 = 0 ∧ w₁' * l.getD p 0 + w₂' * l.getD q 0 = m
      · obtain ⟨l₁, h7, h8, h9⟩ := h6
        have h10 : ∀ l ∈ Z8, (l.getD a 0 = 0 ∧ w₁' * l.getD p 0 + w₂' * l.getD q 0 = m) ↔ UA A l ∧ val e l = val e l₁ := fun l hl => by
          rw [hUA]
          refine and_congr_right fun h11 => ?_
          have g1 := hval l ((hUA l).2 h11)
          have g2 := hval l₁ ((hUA l₁).2 h8)
          rw [h9] at g2
          exact ⟨fun h => mul_left_cancel₀ hv.ne' (by rw [← g1, h, g2]), fun h => mul_left_cancel₀ hu.ne' (by rw [g1, h, g2])⟩
        have h11 : val e l₁ ≠ 0 := fun h => by
          have g2 := hval l₁ ((hUA l₁).2 h8)
          rw [h9, h, mul_zero] at g2
          exact h5.1 ((mul_eq_zero.1 g2).resolve_left hu.ne')
        have h12 := H.sym _ h11 t
        rwa [List.filter_congr fun l hl => decide_eq_decide.2 (and_congr_left' (h10 l hl)), List.filter_congr fun l hl => decide_eq_decide.2 (and_congr_left' (h10 l hl))]
      · push Not at h6
        rw [List.filter_eq_nil_iff.2 fun l hl => by rw [decide_eq_true_iff]; exact fun h => h6 l hl h.1.1 h.1.2, List.filter_eq_nil_iff.2 fun l hl => by rw [decide_eq_true_iff]; exact fun h => h6 l hl h.1.1 h.1.2]
    · simp only [okA, ← hmap] at h5
      exact kill_false H.facts (hclo m) (z := m == 0) (fun h => beq_iff_eq.2 (hzer m h)) h5
  · simp only [Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq] at h3
    obtain ⟨⟨h4, h5, h6⟩, ⟨rfl, rfl⟩, h7⟩ := h3
    obtain ⟨g1, g2, g3⟩ := eigX_check
    have hc := hclo 0
    have hcnt : ∀ v : ℤ, (Z8.filter fun l => (l.getD a 0 = 0 ∧ 1 * l.getD p 0 + 0 * l.getD q 0 = 0) ∧ val X l = v).length = ((lv 7 0 6 1 0 0).map fun l => dotL l eigX).count v := fun v => by
      rw [count_eq, ← h7, ← h4, ← h5, ← h6, ← hmap]; rfl
    have h8 := H.facts.eig _ hc 16 [2, 6] (fun _ => by norm_num) (fun k hk => by rw [hcnt, hcnt]; exact g1 k hk) g2
    rw [hcnt] at h8
    exact absurd g3 (not_lt.2 h8)

/-- Three simple roots which are not small, one of them with a zero coordinate. -/
theorem case3A (H : CaseII X e A) {m₀ m₁ ts : List ℕ} {b : ℕ} (L : Leaf X e A (mO X e A) m₀ m₁ ts b) (hU : UA A (castL m₀)) (hn : 0 < val e (castL m₀)) (hy : (mO X e A, key (mO X e A) m₀, ts, b) ∈ list3)
    {a p q : Fin 8} (hA : ∀ s, s ∈ A ↔ s = a) (hpq : p < q) (hap : a ≠ p) (haq : a ≠ q) (hS : ∀ s : Fin 8, (mO X e A).getD s false = true ↔ s = a ∨ s = p ∨ s = q) : False := by
  have hm8 := (sum_posE8 _ L.h₀).2
  have hX8 : (List.ofFn X).length = 8 := List.length_ofFn
  have hSa := (hS a).2 (.inl rfl)
  have hSp := (hS p).2 (.inr (.inl rfl))
  have hSq := (hS q).2 (.inr (.inr rfl))
  have hpA : p ∉ A := fun h => hap ((hA p).1 h).symm
  have hqA : q ∉ A := fun h => haq ((hA q).1 h).symm
  have hma : m₀.getD a 0 = 0 := by have := hU a ((hA a).2 rfl); rw [getD_castL] at this; exact_mod_cast this
  have ka : kf (mO X e A) (key (mO X e A) m₀) a = 0 := (kf_eq L.hS hm8 hSa).trans hma
  have kp : kf (mO X e A) (key (mO X e A) m₀) p = m₀.getD p 0 := kf_eq L.hS hm8 hSp
  have kq : kf (mO X e A) (key (mO X e A) m₀) q = m₀.getD q 0 := kf_eq L.hS hm8 hSq
  have h0 : ∀ s, s ≠ a → s ≠ p → s ≠ q → e s = 0 := fun s h1 h2 h3 => by
    by_contra h4; exact ((hS s).1 ((L.hSo s).2 (.inr (.inl h4)))).elim h1 fun h => h.elim h2 h3
  have hXa : X a = 0 := H.hA a ((hA a).2 rfl)
  have hval : ∀ l, l.getD a 0 = 0 → val e l = l.getD p 0 * e p + l.getD q 0 * e q := fun l hl => Finset.sum_eq_add p q hpq.ne (fun s _ hs => by
    by_cases h : s = a
    · rw [h, hl, zero_mul]
    · rw [h0 s h hs.1 hs.2, mul_zero]) (fun h => absurd (Finset.mem_univ p) h) fun h => absurd (Finset.mem_univ q) h
  have hUA : ∀ l, UA A l ↔ l.getD a 0 = 0 := fun l => ⟨fun h => h a ((hA a).2 rfl), fun h s hs => by rw [(hA s).1 hs]; exact h⟩
  have hn' := hval _ ((hUA _).1 hU)
  rw [getD_castL, getD_castL] at hn'
  have hrol : rol (mO X e A) (key (mO X e A) m₀) a p q = true := by
    simp only [rol, Bool.and_eq_true, decide_eq_true_iff, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq]
    exact ⟨hpq, hap, haq, hSa, hSp, hSq, ka⟩
  set base := fill0 (mO X e A) (keep (mO X e A) (List.ofFn X)) with hbase
  have hbl : base.length = 8 := (fill0_length (L.hS.trans hX8.symm)).trans L.hS
  have hbg : ∀ s : Fin 8, base.getD s 0 = if (mO X e A).getD s false = true then 0 else X s := fun s => by rw [hbase, fill0_getD (L.hS.trans hX8.symm), ofFn_getD]
  have hdiff : ∀ v : List ℤ, v.length = 8 → dotL v (List.ofFn X) = dotL v base + (v.getD p 0 * X p + v.getD q 0 * X q) := fun v hv => by
    rw [dotL_eq hv hX8, dotL_eq hv hbl, ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
    have g : ∀ s : Fin 8, s = a ∨ s = p ∨ s = q → v.getD s 0 * (List.ofFn X).getD s 0 - v.getD s 0 * base.getD s 0 = v.getD s 0 * X s := fun s hs => by
      rw [ofFn_getD, hbg, ite_eq_left ((hS s).2 hs), mul_zero, sub_zero]
    rw [Finset.sum_eq_add p q hpq.ne (fun s _ hs => ?_) (fun h => absurd (Finset.mem_univ p) h) fun h => absurd (Finset.mem_univ q) h, g p (.inr (.inl rfl)), g q (.inr (.inr rfl))]
    by_cases h : s = a
    · rw [g s (.inl h), h, hXa, mul_zero]
    · rw [ofFn_getD, hbg, ite_eq_right fun h1 => ((hS s).1 h1).elim h fun h2 => h2.elim hs.1 hs.2, sub_self]
  have hc8 : (castL m₀).length = 8 := (List.length_map _).trans hm8
  have heq1 : (m₀.getD p 0 : ℤ) * X p + (m₀.getD q 0 : ℤ) * X q = -20 - b := by
    have g1 := hdiff _ hc8
    rw [dotL_split (S := mO X e A) (L.hS.trans hc8.symm) (hc8.trans hX8.symm), dotL_fill0 (L.hS.trans hX8.symm) (L.hS.trans hc8.symm), getD_castL, getD_castL] at g1
    have g2 : key (mO X e A) (castL m₀) = castL (key (mO X e A) m₀) := key_map _ _ _
    rw [g2, L.off] at g1
    linarith
  -- the weights
  have hw : ∀ w ∈ ratios, ∀ u v : ℤ, 0 < u → 0 < v → u * w.1 = v * e p → u * w.2 = v * e q → (w.2 = 0 → 2 < X q) → (w.1 = 0 → 2 < X p) → False := by
    rintro ⟨w₁, w₂⟩ hw u v hu hv h1 h2 h3 h4
    simp only at h1 h2 h3 h4
    have hm : u * (w₁ * (m₀.getD p 0 : ℤ) + w₂ * (m₀.getD q 0 : ℤ)) = v * val e (castL m₀) := by
      rw [hn']; linear_combination (m₀.getD (p : ℕ) 0 : ℤ) * h1 + (m₀.getD (q : ℕ) 0 : ℤ) * h2
    have hm0 : w₁ * (m₀.getD p 0 : ℤ) + w₂ * (m₀.getD q 0 : ℤ) ≠ 0 := fun h => by
      rw [h, mul_zero] at hm; exact (mul_pos hv hn).ne hm
    have h5 := tA_check _ hy a p q hrol _ hw (by rw [kp, kq]; exact hm0)
    simp only [kp, kq, tA] at h5
    rw [← L.ke, ← hbase] at h5
    have hlev : ((lv a p q w₁ w₂ (w₁ * (m₀.getD p 0 : ℤ) + w₂ * (m₀.getD q 0 : ℤ))).map (val X)).sum = 0 := by
      refine sum_levelII H hn.ne' fun l hl => ?_
      rw [hUA]
      refine and_congr_right fun h6 => ?_
      have g1 : u * (w₁ * l.getD p 0 + w₂ * l.getD q 0) = v * val e l := by
        rw [hval l h6]; linear_combination l.getD (p : ℕ) 0 * h1 + l.getD (q : ℕ) 0 * h2
      exact ⟨fun h => mul_left_cancel₀ hv.ne' (by rw [← g1, h, hm]), fun h => mul_left_cancel₀ hu.ne' (by rw [g1, h, hm])⟩
    rw [sum_map_val, val_eq_dotL List.length_ofFn, hdiff _ List.length_ofFn] at hlev
    have h6 := two_sound h5 (y := X p) (z := X q) heq1 (by linarith)
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, decide_eq_true_iff, decide_eq_true_iff] at h6
    rcases h6 with h6 | h6 | h6
    · exact absurd (h3 h6.1) (not_lt.2 h6.2)
    · exact absurd (h4 h6.1) (not_lt.2 h6.2)
    · refine certA_false H hA hpq.ne h0 hu hv h1 h2 ?_
      have h7 : (List.ofFn fun s : Fin 8 => if s = p then X p else if s = q then X q else base.getD s 0) = List.ofFn X := by
        refine congrArg List.ofFn (funext fun s => ?_)
        by_cases g1 : s = p
        · rw [ite_eq_left g1, g1]
        · by_cases g2 : s = q
          · rw [ite_eq_right g1, ite_eq_left g2, g2]
          · rw [ite_eq_right g1, ite_eq_right g2, hbg]
            by_cases g3 : s = a
            · rw [ite_eq_left ((hS s).2 (.inl g3)), g3, hXa]
            · rw [ite_eq_right fun h1 => ((hS s).1 h1).elim g3 fun h2 => h2.elim g1 g2]
      simp only [h7] at h6
      exact h6
  have hbig : ∀ s : Fin 8, s ∉ A → (mO X e A).getD s false = true → e s = 0 → 2 < X s := fun s hs h1 h2 => (((L.hSo s).1 h1).resolve_left hs).resolve_left fun h => h h2
  rcases (H.he p hpA).eq_or_lt with hp0 | hp0
  · rcases (H.he q hqA).eq_or_lt with hq0 | hq0
    · rw [hn', ← hp0, ← hq0] at hn; simp at hn
    · exact hw (0, 1) ratios_check.2 (e q) 1 hq0 one_pos (by rw [← hp0]; simp) (by ring) (fun h => absurd h one_ne_zero) fun _ => hbig p hpA hSp hp0.symm
  · rcases (H.he q hqA).eq_or_lt with hq0 | hq0
    · exact hw (1, 0) ratios_check.1 (e p) 1 hp0 one_pos (by ring) (by rw [← hq0]; simp) (fun _ => hbig q hqA hSq hq0.symm) fun h => absurd h one_ne_zero
    · by_cases hall : ∀ l ∈ Z8, l.getD a 0 = 0 → val e l = val e (castL m₀) → l.getD p 0 = m₀.getD p 0 ∧ l.getD q 0 = m₀.getD q 0
      · have h1 : ((Z8.filter fun l => key (mO X e A) l = castL (key (mO X e A) m₀)).map (val X)).sum = 0 := by
          refine sum_levelII H hn.ne' fun l hl => (key_iff L.hS (length_Z8 l hl) hm8).trans ?_
          rw [hUA]
          refine ⟨fun h => ?_, fun h s hs => ?_⟩
          · have g1 : l.getD a 0 = 0 := by rw [h a hSa, hma]; rfl
            exact ⟨g1, by rw [hval l g1, hn', h p hSp, h q hSq]⟩
          · obtain ⟨g1, g2⟩ := hall l hl h.1 h.2
            rcases (hS s).1 hs with rfl | rfl | rfl
            · rw [h.1, hma]; rfl
            · exact g1
            · exact g2
        rw [L.vals] at h1
        exact sumA_check _ hy ⟨a, hSa, ka⟩ h1
      · push Not at hall
        obtain ⟨l, g1, g2, g3, g4⟩ := hall
        rw [hval l g2, hn'] at g3
        have g5 : (l.getD p 0 - (m₀.getD p 0 : ℤ)) * e p + (l.getD q 0 - (m₀.getD q 0 : ℤ)) * e q = 0 := by linarith
        have g6 : (l.getD p 0 - (m₀.getD p 0 : ℤ)) * (l.getD q 0 - (m₀.getD q 0 : ℤ)) < 0 := by
          generalize hd : l.getD p 0 - (m₀.getD p 0 : ℤ) = d at g5
          generalize hd' : l.getD q 0 - (m₀.getD q 0 : ℤ) = d' at g5
          have g7 : d ≠ 0 := fun h => by
            rw [h, zero_mul, zero_add] at g5
            have := (mul_eq_zero.1 g5).resolve_right hq0.ne'
            exact g4 (by linarith) (by linarith)
          have g8 : (d * d') * e q = -(d * d * e p) := by linear_combination d * g5
          have g9 : 0 < d * d * e p := mul_pos (mul_self_pos.2 g7) hp0
          by_contra g10
          have := mul_nonneg (not_lt.1 g10) hq0.le
          linarith
        have g7 := ratio_check _ hy a p q hrol l g1 g2 (by simp only [kp, kq]; exact g6)
        simp only [kp, kq] at g7
        obtain ⟨⟨w₁, w₂⟩, k1, k2, k3, k4⟩ := g7
        simp only at k2 k3 k4
        have g8 : l.getD q 0 - (m₀.getD q 0 : ℤ) ≠ 0 := fun h => by rw [h, mul_zero] at g6; exact lt_irrefl _ g6
        have g9 : e p * w₂ = w₁ * e q := mul_right_cancel₀ g8 (by linear_combination e p * k4 - w₁ * g5)
        exact hw (w₁, w₂) k1 (e p) w₁ hp0 k2 (mul_comm _ _) g9 (fun h => absurd h k3.ne') fun h => absurd h k2.ne'

/-- **The second case does not occur.** -/
theorem caseII_false (H : CaseII X e A) : False := by
  obtain ⟨l₀, hl₀, l₁, hl₁, hU, hn, h20, hr⟩ := H.chain
  obtain ⟨m₀, m₁, ts, b, rfl, rfl, L⟩ := exists_leaf H.he H.hX hl₀ hl₁ hU hn h20 hr
  have hm8 := (sum_posE8 _ L.h₀).2
  obtain ⟨a, ha⟩ := H.ne
  obtain ⟨c, hcA, hc⟩ : ∃ c, c ∉ A ∧ 0 < e c := by
    by_contra! hcon
    refine absurd hn (not_lt.2 (Finset.sum_nonpos fun c _ => ?_))
    by_cases h : c ∈ A
    · rw [hU c h, zero_mul]
    · rw [le_antisymm (hcon c h) (H.he c h), mul_zero]
  have hac : a ≠ c := fun h => hcA (h ▸ ha)
  have hSa := (L.hSo a).2 (.inl ha)
  have hSc := (L.hSo c).2 (.inr (.inl hc.ne'))
  have h := L.mem_tabs
  rw [tabs, List.mem_append, List.mem_append, List.mem_append, List.mem_map, List.mem_map] at h
  rcases h with h | ⟨E, h, h'⟩ | ⟨E, h, h'⟩ | h
  · obtain ⟨s, h1⟩ := pos0 _ h
    exact hac (((h1 a).1 hSa).trans ((h1 c).1 hSc).symm)
  · obtain ⟨-, -, -, h1⟩ := pos1 E h
    rw [(Prod.mk.inj h').1] at h1
    exact hac (Fin.ext (((h1 a).1 hSa).trans ((h1 c).1 hSc).symm))
  · obtain ⟨p, q, hpq, h1⟩ := pos2' E h
    obtain ⟨hES, hEk⟩ := Prod.mk.inj h'
    rw [hES] at h1
    have h2 : ∀ s : Fin 8, (mO X e A).getD s false = true → s ∈ A ∨ s = c := fun s hs => by
      by_cases h3 : s = c
      · exact .inr h3
      · refine .inl ?_
        have : s = a := by
          rcases (h1 s).1 hs with rfl | rfl <;> rcases (h1 a).1 hSa with rfl | rfl <;> rcases (h1 c).1 hSc with rfl | rfl <;> first | rfl | exact absurd rfl h3 | exact absurd rfl hac
        rwa [this]
    have h3 := L.sum (sum_full H L hU hn hc hcA h2)
    have h9 := full_sound (by rw [hES]; exact L.hS) (List.all_eq_true.1 check2 E h) (by rw [hES]; exact L.len) L.two (b := b) (by rw [hES, hEk]; exact L.ap)
    rw [hES, hEk, leaf2] at h9
    have h10 := List.all_eq_true.1 h9 b L.pr
    rw [Bool.and_eq_true, h3] at h10
    simp at h10
  · have h9 := full_sound L.hS (List.all_eq_true.1 check3 _ h) L.len L.two L.ap
    have h10 := List.all_eq_true.1 h9 b L.pr
    rw [List.any_eq_true] at h10
    obtain ⟨⟨S, k, xs, b'⟩, hy, h11⟩ := h10
    simp only [Bool.and_eq_true, beq_iff_eq] at h11
    obtain ⟨h12, h13, h14, h15⟩ := h11
    rw [h12, h13, h14, h15] at hy
    clear h12 h13 h14 h15
    by_cases h2 : ∀ s : Fin 8, (mO X e A).getD s false = true → s ∈ A ∨ s = c
    · have h3 := sum_full H L hU hn hc hcA h2
      rw [L.vals] at h3
      refine sumA_check _ hy ⟨a, hSa, ?_⟩ h3
      simp only [kf_eq L.hS hm8 hSa]
      have := hU a ha; rw [getD_castL] at this; exact_mod_cast this
    · push Not at h2
      obtain ⟨g, hSg, hgA, hgc⟩ := h2
      obtain ⟨o₀, o₁, o₂, n1, n2, n3, -, -, n6⟩ := pos3 _ h
      simp only at n6
      have hag : a ≠ g := fun h => hgA (h ▸ ha)
      have h3 : ∀ s : Fin 8, (mO X e A).getD s false = true ↔ s = a ∨ s = c ∨ s = g := fun s => by
        have g1 := (n6 a).1 hSa
        have g2 := (n6 c).1 hSc
        have g3 := (n6 g).1 hSg
        rw [n6]
        clear * - g1 g2 g3 hag hac hgc n1 n2 n3
        omega
      have hA : ∀ s, s ∈ A ↔ s = a := fun s => ⟨fun hs => by
        rcases (h3 s).1 ((L.hSo s).2 (.inl hs)) with h4 | rfl | rfl
        · exact h4
        · exact absurd hs hcA
        · exact absurd hs hgA, fun hs => by rwa [hs]⟩
      rcases lt_or_gt_of_ne hgc with h4 | h4
      · exact case3A H L hU hn hy hA h4 hag hac fun s => (h3 s).trans (or_congr_right or_comm)
      · exact case3A H L hU hn hy hA h4 hac hag h3

end

end Eleven
end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
