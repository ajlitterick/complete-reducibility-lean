/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.SL2.Main

/-!
# Weights, and the relations at all levels

`Wt q F` says that `F` is graded by weights modulo `q`, and that on a vector `v` of weight `μ` we have the commutation formula
`X_a Y_b v = ∑ₑ C(μ + a - b, e) Y_{b-e} X_{a-e} v`. This is what a module for the Frobenius kernel of height `s` satisfies, for `q = p ^ s`.

* `Wt.lev`: these conditions imply the relations `Lev`;
* `Wt.shift`: they pass from `F` to the family `F.shift p c`, with `q / p` in place of `q`, by Lucas's theorem;
* `Wt.good`: therefore `Good p s F` holds.
-/

namespace SL2Family

universe v

variable {k : Type*} [Field k]

/-- A grading by weights modulo `q`, with the commutation formula for `X_a` and `Y_b`. -/
structure Wt (q : ℕ) {V : Type*} [AddCommGroup V] [Module k V] (F : OperatorFamily k V) where
  dv : DividedPowerRelations F
  zero : ∀ n, q ≤ n → F.X n = 0 ∧ F.Y n = 0
  /-- The projection to a weight space. -/
  pr : ℤ → V →ₗ[k] V
  pr_congr : ∀ a b, a ≡ b [ZMOD q] → pr a = pr b
  pr_same : ∀ a v, pr a (pr a v) = pr a v
  pr_ne : ∀ a b, ¬ a ≡ b [ZMOD q] → ∀ v, pr a (pr b v) = 0
  pr_sum : ∀ v, ∑ i ∈ Finset.range q, pr i v = v
  X_pr : ∀ n a v, F.X n (pr a v) = pr (a + 2 * n) (F.X n v)
  Y_pr : ∀ n a v, F.Y n (pr a v) = pr (a - 2 * n) (F.Y n v)
  comm : ∀ a < q, ∀ b < q, ∀ (μ : ℤ) (N : ℕ), (N : ℤ) ≡ μ + a - b [ZMOD q] → ∀ v,
    F.X a (F.Y b (pr μ v)) = ∑ e ∈ Finset.range (min a b + 1), (N.choose e : k) • F.Y (b - e) (F.X (a - e) (pr μ v))

theorem exists_nat_modEq {q : ℕ} (hq : 0 < q) (m : ℤ) : ∃ N : ℕ, (N : ℤ) ≡ m [ZMOD q] :=
  ⟨(m % q).toNat, by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]; exact Int.mod_modEq _ _⟩

theorem cast_of_modEq {p q : ℕ} [CharP k p] (h : p ∣ q) {N m : ℤ} (hN : N ≡ m [ZMOD q]) : (N : k) = m :=
  (CharP.intCast_eq_intCast k p).2 (hN.of_dvd (Int.natCast_dvd_natCast.2 h))

namespace Wt
variable {V : Type v} [AddCommGroup V] [Module k V]

theorem ind {q : ℕ} {F : OperatorFamily k V} (hF : Wt q F) {P : V → Prop} (ha : ∀ v w, P v → P w → P (v + w)) (h : ∀ μ v, P (hF.pr μ v)) (v : V) :
    P v := by
  rw [← hF.pr_sum v]
  exact Finset.sum_induction _ P ha (by simpa using h 0 0) fun i _ => h _ _

variable {p : ℕ} [CharP k p]

theorem h_pr {q : ℕ} {F : OperatorFamily k V} (hF : Wt q F) (hp : p.Prime) (hpq : p ∣ q) (hq : 0 < q) (μ : ℤ) (v : V) :
    F.h (hF.pr μ v) = (μ : k) • hF.pr μ v := by
  have h1 : 1 < q := lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd hq hpq)
  obtain ⟨N, hN⟩ := exists_nat_modEq hq μ
  have h := hF.comm 1 h1 1 h1 μ N (by simpa using hN) v
  have hc := cast_of_modEq (k := k) hpq hN
  rw [Int.cast_natCast] at hc
  rw [OperatorFamily.h_apply, h, min_self, Finset.sum_range_succ, Finset.sum_range_one, Nat.choose_zero_right, Nat.choose_one_right, hc]
  simp [hF.dv.X_zero, hF.dv.Y_zero]

theorem lev {q : ℕ} {F : OperatorFamily k V} (hF : Wt q F) (hp : p.Prime) (hpq : p ∣ q) (hq : 0 < q) : Lev p q F := by
  have h1 : 1 < q := lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd hq hpq)
  have hh := hF.h_pr hp hpq hq
  have := Fact.mk hp
  refine ⟨hF.dv.X_zero, hF.dv.Y_zero, hF.dv.X_mul, hF.dv.Y_mul, Nat.le_of_dvd hq hpq, fun n v => ?_, fun n v => ?_, fun n hn v => ?_,
    fun n hn v => ?_, fun v => ?_⟩
  · induction v using hF.ind with
    | ha v w hv hw => simp only [map_add, hv, hw, smul_add]; abel
    | h μ v => rw [hh, map_smul, hF.X_pr, hh]; push_cast; module
  · induction v using hF.ind with
    | ha v w hv hw => simp only [map_add, hv, hw, smul_add]; abel
    | h μ v => rw [hh, map_smul, hF.Y_pr, hh]; push_cast; module
  · induction v using hF.ind with
    | ha v w hv hw => simp only [map_add, hv, hw, smul_add]; abel
    | h μ v =>
      obtain ⟨N, hN⟩ := exists_nat_modEq hq (μ + (n + 1 : ℕ) - (1 : ℕ))
      have hc := cast_of_modEq (k := k) hpq hN
      rw [Int.cast_natCast] at hc
      rw [hF.comm (n + 1) hn 1 h1 μ N hN, min_eq_right (by omega), Finset.sum_range_succ, Finset.sum_range_one, Nat.choose_zero_right,
        Nat.choose_one_right, hc, Nat.sub_zero, Nat.sub_zero, Nat.sub_self, hF.dv.Y_zero, Nat.add_sub_cancel, hF.X_pr n, hh]
      push_cast; module
  · induction v using hF.ind with
    | ha v w hv hw => simp only [map_add, hv, hw, smul_add]; abel
    | h μ v =>
      obtain ⟨N, hN⟩ := exists_nat_modEq hq (μ + (1 : ℕ) - (n + 1 : ℕ))
      have hc := cast_of_modEq (k := k) hpq hN
      rw [Int.cast_natCast] at hc
      rw [hF.comm 1 h1 (n + 1) hn μ N hN, min_eq_left (by omega), Finset.sum_range_succ, Finset.sum_range_one, Nat.choose_zero_right,
        Nat.choose_one_right, hc, Nat.sub_zero, Nat.sub_zero, Nat.sub_self, hF.dv.X_zero, Nat.add_sub_cancel, hh, map_smul]
      push_cast; module
  · induction v using hF.ind with
    | ha v w hv hw => simp only [map_add, hv, hw]
    | h μ v =>
      have h2 : ∀ n : ℕ, (F.h ^ n) (hF.pr μ v) = ((μ : k) ^ n) • hF.pr μ v := fun n => by
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hh, smul_smul, pow_succ]
      rw [h2, hh]
      congr 1
      have h3 := congrArg (ZMod.castHom dvd_rfl k) (ZMod.pow_card (μ : ZMod p))
      rwa [map_pow, map_intCast] at h3

omit [CharP k p] in
theorem pr_mem_hw {q : ℕ} {F : OperatorFamily k V} (hF : Wt q F) {c : ℕ} (μ : ℤ) {v : V} (hv : v ∈ F.hw p c) : hF.pr μ v ∈ F.hw p c := by
  refine ⟨by rw [hF.X_pr, hv.1, map_zero], ?_, fun i hi hi' => by rw [hF.Y_pr, hv.2.2 i hi hi', map_zero]⟩
  have : F.h (hF.pr μ v) = hF.pr μ (F.h v) := by
    rw [OperatorFamily.h_apply, OperatorFamily.h_apply, map_sub, hF.Y_pr, hF.X_pr, hF.X_pr, hF.Y_pr]
    congr 2 <;> congr 1 <;> push_cast <;> ring
  rw [this, hv.2.1, map_smul]

theorem pr_hw {q : ℕ} {F : OperatorFamily k V} (hF : Wt q F) (hp : p.Prime) (hpq : p ∣ q) (hq : 0 < q) {c : ℕ} {μ : ℤ} (h : ¬ μ ≡ c [ZMOD p]) {v : V}
    (hv : v ∈ F.hw p c) : hF.pr μ v = 0 := by
  have h1 := (hF.pr_mem_hw μ hv).2.1
  rw [hF.h_pr hp hpq hq, ← sub_eq_zero, ← sub_smul] at h1
  refine (smul_eq_zero.1 h1).resolve_left fun h2 => h ?_
  rw [sub_eq_zero] at h2
  exact (CharP.intCast_eq_intCast k p).1 (by simpa using h2)

/-- The conditions pass to the family on the highest weight vectors. -/
noncomputable def shift (hp : p.Prime) {q : ℕ} (hq : 0 < q) {F : OperatorFamily k V} (hF : Wt (p * q) F) {c : ℕ} (hc : c < p) : Wt q (F.shift p c) := by
  have hpos := hp.pos
  have hL := hF.lev hp (dvd_mul_right p q) (Nat.mul_pos hpos hq)
  have hx : ∀ n (v : F.hw p c), ((F.shift p c).X n v : V) = F.X (p * n) v := fun n v => by
    rcases lt_or_ge n q with h | h
    · exact hL.coe_shift_X hp c h v
    · refine coe_rest (fun w _ => ?_) v
      rw [(hF.zero _ (Nat.mul_le_mul_left p h)).1]; exact zero_mem _
  have hy : ∀ n (v : F.hw p c), ((F.shift p c).Y n v : V) = F.Y (p * n) v := fun n v => by
    rcases lt_or_ge n q with h | h
    · exact hL.coe_shift_Y hp hc h v
    · refine coe_rest (fun w _ => ?_) v
      rw [(hF.zero _ (Nat.mul_le_mul_left p h)).2]; exact zero_mem _
  have hmod : ∀ {a b : ℤ}, a ≡ b [ZMOD q] ↔ (c + p * a : ℤ) ≡ c + p * b [ZMOD (p * q : ℕ)] := fun {a b} => by
    rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd, show (c + p * b : ℤ) - (c + p * a) = p * (b - a) by ring, Nat.cast_mul]
    exact (mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero)).symm
  refine
    { dv := hL.dv_shift hp hF.zero hc
      zero := fun n hn => ⟨?_, ?_⟩
      pr := fun a => (hF.pr (c + p * a)).restrict fun v hv => hF.pr_mem_hw _ hv
      pr_congr := fun a b h => ?_
      pr_same := fun a v => Subtype.ext (hF.pr_same _ _)
      pr_ne := fun a b h v => Subtype.ext (hF.pr_ne _ _ (fun h' => h (hmod.2 h')) _)
      pr_sum := fun v => Subtype.ext ?_
      X_pr := fun n a v => Subtype.ext ?_
      Y_pr := fun n a v => Subtype.ext ?_
      comm := fun a ha b hb μ N hN v => Subtype.ext ?_ }
  · ext v; rw [hx, (hF.zero _ (Nat.mul_le_mul_left p hn)).1]; rfl
  · ext v; rw [hy, (hF.zero _ (Nat.mul_le_mul_left p hn)).2]; rfl
  · ext v; exact congrArg (fun f => f v.1) (hF.pr_congr _ _ (hmod.1 h))
  · rw [AddSubmonoidClass.coe_finsetSum]
    change ∑ i ∈ Finset.range q, hF.pr (c + p * (i : ℕ)) v.1 = v.1
    conv_rhs => rw [← hF.pr_sum v.1]
    refine Finset.sum_of_injOn (fun i => c + p * i) ?_ ?_ ?_ (fun i _ => by push_cast; rfl)
    · intro i _ j _ h
      exact Nat.eq_of_mul_eq_mul_left hpos (Nat.add_left_cancel h)
    · intro i hi
      simp only [Finset.coe_range, Set.mem_Iio] at hi ⊢
      have := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hi)
      rw [Nat.succ_eq_add_one, mul_add] at this; omega
    · intro j hj hj'
      refine hF.pr_hw hp (dvd_mul_right p q) (Nat.mul_pos hpos hq) (fun h => hj' ?_) v.2
      have h2 : j % p = c := by
        have := Int.natCast_modEq_iff.1 h
        rw [Nat.ModEq, Nat.mod_eq_of_lt hc] at this; exact this
      refine ⟨j / p, ?_, by dsimp only; rw [← h2]; exact Nat.mod_add_div j p⟩
      rw [Finset.mem_range] at hj
      simp only [Finset.coe_range, Set.mem_Iio]
      exact Nat.div_lt_of_lt_mul hj
  · rw [hx]
    change F.X (p * n) (hF.pr _ v.1) = hF.pr _ ((F.shift p c).X n v).1
    rw [hx, hF.X_pr]; congr 2; push_cast; ring
  · rw [hy]
    change F.Y (p * n) (hF.pr _ v.1) = hF.pr _ ((F.shift p c).Y n v).1
    rw [hy, hF.Y_pr]; congr 2; push_cast; ring
  · set w : F.hw p c := (hF.pr (c + p * μ)).restrict (fun v hv => hF.pr_mem_hw _ hv) v with hw
    have hw' : (w : V) = hF.pr (c + p * μ) v.1 := rfl
    rw [hx, hy, AddSubmonoidClass.coe_finsetSum, hw', hF.comm (p * a) (Nat.mul_lt_mul_of_pos_left ha hpos) (p * b)
      (Nat.mul_lt_mul_of_pos_left hb hpos) (c + p * μ) (c + p * N) (by
        have := hmod.1 hN
        push_cast at this ⊢
        convert this using 1; ring), ← hw']
    symm
    refine Finset.sum_of_injOn (fun e => p * e) ?_ ?_ ?_ ?_
    · intro i _ j _ h; exact Nat.eq_of_mul_eq_mul_left hpos h
    · intro e he
      simp only [Finset.coe_range, Set.mem_Iio] at he ⊢
      rw [Nat.mul_min_mul_left]
      have := Nat.mul_le_mul_left p (Nat.le_of_lt_succ he); omega
    · intro e he he'
      rw [Finset.mem_range, Nat.mul_min_mul_left] at he
      have hnd : ¬ p ∣ e := by
        rintro ⟨e, rfl⟩
        refine he' ⟨e, ?_, rfl⟩
        simp only [Finset.coe_range, Set.mem_Iio]
        exact Nat.lt_succ_of_le (Nat.le_of_mul_le_mul_left (Nat.le_of_lt_succ he) hpos)
      have hle : e ≤ p * a := (Nat.le_of_lt_succ he).trans (Nat.mul_le_mul_left p (min_le_left a b))
      have h0 : F.X (p * a - e) w = 0 := by
        have h1 : ¬ p ∣ p * a - e := fun h => hnd ((Nat.dvd_sub_iff_right hle (dvd_mul_right p a)).1 h)
        have h2 : p * ((p * a - e) / p) < p * q :=
          lt_of_le_of_lt (Nat.mul_div_le _ _) (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mul_lt_mul_of_pos_left ha hpos))
        rw [← Nat.div_add_mod (p * a - e) p, hL.X_split hp _ _ (Nat.mod_lt _ hpos)]
        exact hL.X_eq_zero (fun h' => h1 (Nat.dvd_of_mod_eq_zero h')) (Nat.mod_lt _ hpos) (hL.X_mem_hw hp h2 w.2).1
      rw [h0, map_zero, smul_zero]
    · intro e he
      have := Fact.mk hp
      have hC : ((c + p * N).choose (p * e) : k) = (N.choose e : k) := by
        have h1 := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := c + p * N) (k := p * e)
        rw [Nat.add_mul_mod_self_left, Nat.mul_mod_right, Nat.choose_zero_right, one_mul, Nat.add_mul_div_left _ _ hpos,
          Nat.div_eq_of_lt hc, zero_add, Nat.mul_div_cancel_left _ hpos] at h1
        exact (CharP.natCast_eq_natCast k p).2 h1
      rw [Submodule.coe_smul, hy, hx, hC, Nat.mul_sub, Nat.mul_sub]

/-- The relations hold at all levels. -/
theorem good (hp : p.Prime) : ∀ (s : ℕ) {V : Type v} [AddCommGroup V] [Module k V] {F : OperatorFamily k V}, Wt (p ^ s) F → Good p s V F
  | 0, _, _, _, _, h => h.dv
  | s + 1, _, _, _, _, h => by
    rw [pow_succ'] at h
    exact ⟨h.lev hp (dvd_mul_right _ _) (Nat.mul_pos hp.pos (pow_pos hp.pos s)),
      fun c hc => good hp s (h.shift hp (pow_pos hp.pos s) hc)⟩

end Wt

end SL2Family
