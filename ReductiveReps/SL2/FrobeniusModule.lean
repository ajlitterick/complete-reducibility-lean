/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.SL2.Operators

/-!
# Modules for the Frobenius kernels of `SL₂` in terms of operators

* `SL2Frob.fam ρ`: the operators `Xₙ`, `Yₙ` of a comodule `ρ` for the coordinate algebra of the Frobenius kernel of height `s`;
* `SL2Frob.comm_rel`: the commutation formula for `X_a` and `Y_b` on a weight space;
* `SL2Frob.wt`: the family `SL2Frob.fam ρ` satisfies the conditions `Wt q`, where `q = p ^ s`;
* `SL2Frob.coact_mem_of_stab`: a subspace which is stable under the operators is a subcomodule;
* `SL2Frob.isCompletelyReducible_iff`: the comodule is completely reducible iff the family of operators is semisimple.
-/

open TensorProduct SL2Family

universe u

namespace AlgebraicGeometry

namespace GroupScheme

/-! The auxiliary results are in the namespace `SL2Frob`. -/

namespace SL2Frob

open SL2

open Comodule

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {s : ℕ}

/-- The element `t` of `k[t, u] ⧸ (t ^ q, u ^ q)`. -/
noncomputable def tt : T0 k p s ⊗[k] T0 k p s := AdjoinRoot.root _ ⊗ₜ 1
/-- The element `u` of `k[t, u] ⧸ (t ^ q, u ^ q)`. -/
noncomputable def uu : T0 k p s ⊗[k] T0 k p s := 1 ⊗ₜ AdjoinRoot.root _
/-- The element `1 + t u` of `k[t, u] ⧸ (t ^ q, u ^ q)`. -/
noncomputable def ww : T0 k p s ⊗[k] T0 k p s := 1 + tt * uu

omit [Fact p.Prime] [CharP k p] in
theorem tt_q : (tt : T0 k p s ⊗[k] T0 k p s) ^ p ^ s = 0 := by rw [tt, inl_pow, root0, zero_tmul]
omit [Fact p.Prime] [CharP k p] in
theorem uu_q : (uu : T0 k p s ⊗[k] T0 k p s) ^ p ^ s = 0 := by rw [uu, inr_pow, root0, tmul_zero]
theorem ww_q : (ww : T0 k p s ⊗[k] T0 k p s) ^ p ^ s = 1 := by
  rw [ww, add_pow_q (k := k) p s, mul_pow, tt_q, zero_mul, one_pow, add_zero]
omit [Fact (Nat.Prime p)] [CharP k p] in
theorem uw_q : (uu * ww ^ (p ^ s - 1) : T0 k p s ⊗[k] T0 k p s) ^ p ^ s = 0 := by rw [mul_pow, uu_q, zero_mul]
omit [Fact (Nat.Prime p)] [CharP k p] in
theorem tw_q : (tt * ww : T0 k p s ⊗[k] T0 k p s) ^ p ^ s = 0 := by rw [mul_pow, tt_q, zero_mul]

omit [CharP k p] in
omit [Fact (Nat.Prime p)] in
theorem dd_tu {a b : ℕ} (ha : a < p ^ s) (hb : b < p ^ s) (i j : ℕ) :
    dd (c0 k p s a) (c0 k p s b) (tt ^ i * uu ^ j) = if a = i ∧ b = j then 1 else 0 := by
  rw [tt, uu, inl_pow, inr_pow, dd_mul, c0_pow ha, c0_pow hb]
  split_ifs <;> simp_all

omit [Fact p.Prime] [CharP k p] in
theorem ww_pow (M : ℕ) : (ww : T0 k p s ⊗[k] T0 k p s) ^ M = ∑ e ∈ Finset.range (M + 1), M.choose e • (tt ^ e * uu ^ e) := by
  rw [ww, add_comm, add_pow]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [one_pow, mul_one, mul_pow, nsmul_eq_mul']

theorem coef {a b i j l N : ℕ} (ha : a < p ^ s) (hb : b < p ^ s) (hN : (N : ℤ) ≡ l + a - b [ZMOD (p ^ s : ℕ)]) :
    dd (c0 k p s a) (c0 k p s b) ((uu * ww ^ (p ^ s - 1)) ^ i * (tt * ww) ^ j * ww ^ l) =
      ∑ e ∈ Finset.range (min a b + 1), if j + e = a ∧ i + e = b then (N.choose e : k) else 0 := by
  set M := (p ^ s - 1) * i + j + l with hM
  have h1 : (uu * ww ^ (p ^ s - 1)) ^ i * (tt * ww) ^ j * ww ^ l = (tt ^ j * uu ^ i * ww ^ M : T0 k p s ⊗[k] T0 k p s) := by
    rw [mul_pow, mul_pow, ← pow_mul, hM, pow_add, pow_add]; ring
  have h2 : ∀ e, dd (c0 k p s a) (c0 k p s b) (tt ^ j * uu ^ i * M.choose e • (tt ^ e * uu ^ e)) =
      if j + e = a ∧ i + e = b then (M.choose e : k) else 0 := fun e => by
    rw [mul_smul_comm, map_nsmul, show tt ^ j * uu ^ i * (tt ^ e * uu ^ e) = (tt ^ (j + e) * uu ^ (i + e) : T0 k p s ⊗[k] T0 k p s) by
      rw [pow_add, pow_add]; ring, dd_tu ha hb, nsmul_eq_mul]
    by_cases h : j + e = a ∧ i + e = b
    · rw [ite_eq_left h, ite_eq_left ⟨h.1.symm, h.2.symm⟩, mul_one]
    · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h'.1.symm, h'.2.symm⟩, mul_zero]
  rw [h1, ww_pow, Finset.mul_sum, map_sum, Finset.sum_congr rfl fun e _ => h2 e]
  by_cases he : ∃ e, j + e = a ∧ i + e = b
  · obtain ⟨e, he⟩ := he
    have hMN : (M : ℤ) ≡ N [ZMOD (p ^ s : ℕ)] := by
      refine Int.ModEq.trans ?_ hN.symm
      refine (Int.modEq_iff_dvd.2 ⟨i, ?_⟩).symm
      rw [hM, ← he.1, ← he.2]
      push_cast [Nat.cast_sub (q_pos p s)]; ring
    rw [Finset.sum_eq_single (a := e) (s := Finset.range (min a b + 1)), ite_eq_left he, ← choose_congr Fact.out (by omega) hMN]
    · rcases lt_or_ge M e with hlt | hge
      · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
        refine Finset.sum_eq_zero fun e' he' => ite_eq_right fun h => ?_
        rw [Finset.mem_range] at he'; omega
      · rw [Finset.sum_eq_single e, ite_eq_left he]
        · intro e' _ hne; exact ite_eq_right fun h => hne (by omega)
        · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
    · intro e' _ hne; exact ite_eq_right fun h => hne (by omega)
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · rw [Finset.sum_eq_zero fun e _ => ite_eq_right fun h => he ⟨e, h⟩, Finset.sum_eq_zero fun e _ => ite_eq_right fun h => he ⟨e, h⟩]

variable {V : Type*} [AddCommGroup V] [Module k V] (ρ : Comodule k (FrobHopf k p s) V)

/-- The operators `Xₙ` and `Yₙ` of a module for the Frobenius kernel. -/
noncomputable def fam : OperatorFamily k V where
  X n := ρ.ac (xf k p s n)
  Y n := ρ.ac (yf k p s n)

omit [CharP k p] in
theorem pf_congr {a b : ℤ} (h : a ≡ b [ZMOD (p ^ s : ℕ)]) : pf k p s a = pf k p s b := by rw [pf, pf, c1_congr h]

theorem comm_rel {a b : ℕ} (ha : a < p ^ s) (hb : b < p ^ s) (μ : ℤ) (N : ℕ) (hN : (N : ℤ) ≡ μ + a - b [ZMOD (p ^ s : ℕ)]) (v : V) :
    (fam ρ).X a ((fam ρ).Y b (ρ.ac (pf k p s μ) v)) =
      ∑ e ∈ Finset.range (min a b + 1), (N.choose e : k) • (fam ρ).Y (b - e) ((fam ρ).X (a - e) (ρ.ac (pf k p s μ) v)) := by
  set w := ρ.ac (pf k p s μ) v with hw
  have h := congrArg (fun g => ρ.acR (dd (c0 k p s a) (c0 k p s b)) (lp g)) (xp_yp (k := k) (p := p) (s := s) (R := T0 k p s ⊗[k] T0 k p s) tt uu ww rfl tt_q uu_q ww_q uw_q tw_q)
  rw [lp_mul, lp_mul, lp_mul, xp_eq_sum, xp_eq_sum, yp_eq_sum, yp_eq_sum, hp_eq_sum, acR_sum₃] at h
  have h1 : ρ.acR (dd (c0 k p s a) (c0 k p s b)) ((∑ n ∈ Finset.range (p ^ s), sm (xf k p s n) (tt ^ n)) *
      ∑ n ∈ Finset.range (p ^ s), sm (yf k p s n) (uu ^ n)) = ρ.ac (xf k p s a) * ρ.ac (yf k p s b) := by
    rw [tt, uu, acR_dd, sum_c0 ρ ha, sum_c0 ρ hb]
  rw [h1] at h
  have h2 := LinearMap.congr_fun h w
  change (fam ρ).X a ((fam ρ).Y b w) = _ at h2
  rw [h2]
  obtain ⟨l, hl⟩ := exists_nat_modEq (q_pos p s) μ
  obtain ⟨l, hlq, hl⟩ : ∃ l < p ^ s, (l : ℤ) ≡ μ [ZMOD (p ^ s : ℕ)] :=
    ⟨l % p ^ s, Nat.mod_lt _ (q_pos p s), (Int.natCast_modEq_iff.2 (Nat.mod_modEq _ _)).trans hl⟩
  have h3 : ∀ m < p ^ s, ρ.ac (pf k p s m) w = if m = l then w else 0 := fun m hm => by
    have h4 := LinearMap.congr_fun (pf_mul ρ m μ) v
    change ρ.ac (pf k p s m) w = _ at h4
    rw [h4]
    by_cases h5 : m = l
    · rw [ite_eq_left h5, ite_eq_left (h5 ▸ hl)]
    · rw [ite_eq_right h5, ite_eq_right fun h6 => h5 (Nat.ModEq.eq_of_lt_of_lt (Int.natCast_modEq_iff.1 (h6.trans hl.symm)) hm hlq)]; rfl
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  have h5 : ∀ i j, ∑ m ∈ Finset.range (p ^ s), dd (c0 k p s a) (c0 k p s b) ((uu * ww ^ (p ^ s - 1)) ^ i * (tt * ww) ^ j * ww ^ m) •
      (ρ.ac (yf k p s i) * ρ.ac (xf k p s j) * ρ.ac (pf k p s m)) w =
      ∑ e ∈ Finset.range (min a b + 1), if j + e = a ∧ i + e = b then (N.choose e : k) • (fam ρ).Y i ((fam ρ).X j w) else 0 := fun i j => by
    rw [Finset.sum_eq_single l, coef ha hb (N := N) (hN.trans ((hl.symm.add_right _).sub_right _)), Finset.sum_smul]
    · refine Finset.sum_congr rfl fun e _ => ?_
      change _ • (ρ.ac (yf k p s i)) (ρ.ac (xf k p s j) (ρ.ac (pf k p s l) w)) = _
      rw [h3 l hlq, ite_eq_left rfl]
      split_ifs
      · rfl
      · rw [zero_smul]
    · intro m hm hne
      change _ • (ρ.ac (yf k p s i)) (ρ.ac (xf k p s j) (ρ.ac (pf k p s m) w)) = _
      rw [h3 m (Finset.mem_range.1 hm), ite_eq_right hne, map_zero, map_zero, smul_zero]
    · intro h; exact absurd (Finset.mem_range.2 hlq) h
  simp only [h5]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Finset.mem_range] at he
  rw [Finset.sum_eq_single (b - e), Finset.sum_eq_single (a - e), ite_eq_left (by omega)]
  · intro j _ hj; exact ite_eq_right (by omega)
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · intro i _ hi; exact Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

/-- The operators satisfy the conditions `Wt q`. -/
noncomputable def wt : Wt (p ^ s) (fam ρ) where
  dv := ⟨fun v => LinearMap.congr_fun (X_zero ρ) v, fun v => LinearMap.congr_fun (Y_zero ρ) v, fun a b v => LinearMap.congr_fun (X_rel ρ a b) v,
    fun a b v => LinearMap.congr_fun (Y_rel ρ a b) v⟩
  zero n hn := ⟨by change ρ.ac (xf k p s n) = 0; rw [xf_eq_zero hn, ac_zero], by change ρ.ac (yf k p s n) = 0; rw [yf_eq_zero hn, ac_zero]⟩
  pr a := ρ.ac (pf k p s a)
  pr_congr a b h := by rw [pf_congr h]
  pr_same a v := by
    have := LinearMap.congr_fun (pf_mul ρ a a) v
    rwa [ite_eq_left (Int.ModEq.refl _)] at this
  pr_ne a b h v := by
    have := LinearMap.congr_fun (pf_mul ρ a b) v
    rwa [ite_eq_right h] at this
  pr_sum v := by
    have := LinearMap.congr_fun (pf_sum ρ) v
    rwa [LinearMap.sum_apply] at this
  X_pr n a v := LinearMap.congr_fun (X_pf ρ n a) v
  Y_pr n a v := LinearMap.congr_fun (Y_pf ρ n a) v
  comm a ha b hb μ N hN v := comm_rel ρ ha hb μ N hN v

theorem good {V : Type*} [AddCommGroup V] [Module k V] (ρ : Comodule k (FrobHopf k p s) V) : Good p s V (fam ρ) := (wt ρ).good Fact.out s

/-! ### Stable subspaces are subcomodules -/

section stable
variable {ρ} {U : Submodule k V} (hU : (fam ρ).Stab (p ^ s) U)
include hU

theorem stab_xp {R : Type*} [CommRing R] [Algebra k R] (t : R) (ht : t ^ p ^ s = 0) : ρ.StabR U (lp (xp k t ht)) := by
  rw [xp_eq_sum]; exact StabR.of_sum _ _ _ fun i hi u hu => (hU i hi u hu).1

theorem stab_yp {R : Type*} [CommRing R] [Algebra k R] (t : R) (ht : t ^ p ^ s = 0) : ρ.StabR U (lp (yp k t ht)) := by
  rw [yp_eq_sum]; exact StabR.of_sum _ _ _ fun i hi u hu => (hU i hi u hu).2

omit hU in
private theorem eq_of_mul_eq {M : Type*} [Monoid M] {x' x y' y h r : M} (ex : x' * x = 1) (ey : y' * y = 1) (hr : r = y * x * h) :
    h = x' * (y' * r) := by
  rw [hr, mul_assoc y, ← mul_assoc y', ey, one_mul, ← mul_assoc, ex, one_mul]

theorem stab_ww : ρ.StabR U (lp (hp k ww (ww_q (k := k) (p := p) (s := s)))) := by
  have h1 : (-(tt * ww) : T0 k p s ⊗[k] T0 k p s) ^ p ^ s = 0 := by rw [neg_pow, tw_q, mul_zero]
  have h2 : (-(uu * ww ^ (p ^ s - 1)) : T0 k p s ⊗[k] T0 k p s) ^ p ^ s = 0 := by rw [neg_pow, uw_q, mul_zero]
  have h0 : (0 : T0 k p s ⊗[k] T0 k p s) ^ p ^ s = 0 := zero_pow (q_pos p s).ne'
  have ex : xp k _ h1 * xp k _ (tw_q (k := k) (p := p) (s := s)) = 1 := by
    refine (xp_mul (k := k) (p := p) (s := s) _ _ _ _ (by rw [neg_add_cancel]; exact h0)).trans ((?_ : _ = xp k 0 h0).trans (xp_zero h0)); congr 1; exact neg_add_cancel _
  have ey : yp k _ h2 * yp k _ (uw_q (k := k) (p := p) (s := s)) = 1 := by
    refine (yp_mul (k := k) (p := p) (s := s) _ _ _ _ (by rw [neg_add_cancel]; exact h0)).trans ((?_ : _ = yp k 0 h0).trans (yp_zero h0)); congr 1; exact neg_add_cancel _
  have h := xp_yp (k := k) (p := p) (s := s) (R := T0 k p s ⊗[k] T0 k p s) tt uu ww rfl tt_q uu_q ww_q uw_q tw_q
  have h' : hp k ww (ww_q (k := k) (p := p) (s := s)) = xp k _ h1 * (yp k _ h2 * (xp k _ tt_q * yp k _ uu_q)) := by
    exact eq_of_mul_eq ex ey h
  rw [h', lp_mul, lp_mul, lp_mul]
  exact (stab_xp hU _ h1).mul ((stab_yp hU _ h2).mul ((stab_xp hU _ tt_q).mul (stab_yp hU _ uu_q)))

/-- A stable subspace is stable under the projections to the weight spaces. -/
theorem stab_pf (μ : ℤ) {u : V} (hu : u ∈ U) : ρ.ac (pf k p s μ) u ∈ U := by
  let δ : T0 k p s ⊗[k] T0 k p s →ₗ[k] T1 k p s :=
    ∑ e ∈ Finset.range (p ^ s), (dd (c0 k p s e) (c0 k p s e)).smulRight ((AdjoinRoot.root _ - 1) ^ e)
  have hδ : ∀ l < p ^ s, δ (ww ^ l) = AdjoinRoot.root _ ^ l := fun l hl => by
    have h1 : ∀ e < p ^ s, dd (c0 k p s e) (c0 k p s e) (ww ^ l) = (l.choose e : k) := fun e he => by
      rw [ww_pow, map_sum]
      simp only [map_nsmul, dd_tu he he, and_self]
      rcases lt_or_ge l e with h | h
      · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero]
        refine Finset.sum_eq_zero fun m hm => ?_
        rw [Finset.mem_range] at hm; rw [ite_eq_right (by omega), smul_zero]
      · rw [Finset.sum_eq_single e, ite_eq_left rfl, nsmul_eq_mul, mul_one]
        · intro m _ hm; rw [ite_eq_right hm.symm, smul_zero]
        · intro h'; exact absurd (Finset.mem_range.2 (by omega)) h'
    rw [LinearMap.sum_apply]
    have h2 : (AdjoinRoot.root _ : T1 k p s) ^ l = ∑ e ∈ Finset.range (l + 1), (l.choose e : k) • (AdjoinRoot.root _ - 1 : T1 k p s) ^ e := by
      conv_lhs => rw [← sub_add_cancel (AdjoinRoot.root _ : T1 k p s) 1, add_pow]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [one_pow, mul_one, Algebra.smul_def, map_natCast, mul_comm]
    rw [h2]
    refine Eq.trans (Finset.sum_congr rfl fun e he => ?_) (Finset.sum_subset (Finset.range_subset_range.2 (by omega : l + 1 ≤ p ^ s))
      fun e _ he => ?_).symm
    · rw [LinearMap.smulRight_apply, h1 e (Finset.mem_range.1 he)]
    · rw [Finset.mem_range] at he
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_smul]
  have h := (stab_ww hU).acR_mem (c1 k p s μ ∘ₗ δ) hu
  rw [hp_eq_sum, acR_sum] at h
  have e : ∑ i ∈ Finset.range (p ^ s), (c1 k p s μ ∘ₗ δ) (ww ^ i) • ρ.ac (pf k p s i) = ρ.ac (pf k p s μ) := by
    rw [← sum_c1]
    exact Finset.sum_congr rfl fun i hi => by rw [LinearMap.comp_apply, hδ i (Finset.mem_range.1 hi)]
  rwa [e] at h

theorem stab_hp {R : Type*} [CommRing R] [Algebra k R] (z : R) (hz : z ^ p ^ s = 1) : ρ.StabR U (lp (hp k z hz)) := by
  rw [hp_eq_sum]; exact StabR.of_sum _ _ _ fun i _ u hu => stab_pf hU _ hu

omit hU in
/-- The product `y(u) h(z) x(t)` of the general points is injective on functions. -/
theorem chart_injective {f : FrobHopf k p s} (h : ∀ (R : Type u) [CommRing R] [Algebra k R] (t u z : R) (ht : t ^ p ^ s = 0) (hu : u ^ p ^ s = 0)
    (hz : z ^ p ^ s = 1), (yp k u hu * (hp k z hz * xp k t ht)).ofConv f = 0) : f = 0 := by
  have ha : fcoord k p s 0 0 ^ p ^ s = 1 := by rw [fcoord_pow, ite_eq_left rfl]
  have hb : fcoord k p s 0 1 ^ p ^ s = 0 := by rw [fcoord_pow, ite_eq_right (by decide)]
  have hc : fcoord k p s 1 0 ^ p ^ s = 0 := by rw [fcoord_pow, ite_eq_right (by decide)]
  have h1 := h (FrobHopf k p s) (fcoord k p s 0 0 ^ (p ^ s - 1) * fcoord k p s 0 1) (fcoord k p s 0 0 ^ (p ^ s - 1) * fcoord k p s 1 0)
    (fcoord k p s 0 0) (by rw [mul_pow, hb, mul_zero]) (by rw [mul_pow, hc, mul_zero]) ha
  have e := mul_inv_q ha
  have hd := fcoord_det k p s
  have h2 : yp k (fcoord k p s 0 0 ^ (p ^ s - 1) * fcoord k p s 1 0) (by rw [mul_pow, hc, mul_zero]) * (hp k (fcoord k p s 0 0) ha *
      xp k (fcoord k p s 0 0 ^ (p ^ s - 1) * fcoord k p s 0 1) (by rw [mul_pow, hb, mul_zero])) =
      WithConv.toConv (AlgHom.id k (FrobHopf k p s)) := by
    refine pt_ext fun i j => ?_
    change _ = fcoord k p s i j
    rw [frob_mul_apply, frob_mul_apply, frob_mul_apply]; simp only [yp, xp, hp, pt_apply]
    fin_cases i <;> fin_cases j <;> simp
    · linear_combination fcoord k p s 0 1 * e
    · linear_combination fcoord k p s 1 0 * e
    · linear_combination (fcoord k p s 0 0 ^ (p ^ s - 1) * fcoord k p s 1 0 * fcoord k p s 0 1 + fcoord k p s 1 1) * e -
        fcoord k p s 0 0 ^ (p ^ s - 1) * hd
  rw [h2] at h1
  exact h1

theorem coact_mem_of_stab {u : V} (hu : u ∈ U) : ρ.coact u ∈ LinearMap.range (U.subtype.rTensor (FrobHopf k p s)) := by
  refine coact_mem_of_coeffL ρ fun φ hφ => chart_injective fun R _ _ t v z ht hv hz => ?_
  obtain ⟨n, f, r, hs, hf⟩ : ρ.StabR U (lp (yp k v hv * (hp k z hz * xp k t ht))) := by
    rw [lp_mul, lp_mul]; exact (stab_yp hU _ _).mul ((stab_hp hU _ _).mul (stab_xp hU _ _))
  change (lp (yp k v hv * (hp k z hz * xp k t ht))).ofConv (ρ.coeffL φ u) = 0
  rw [hs, WithConv.ofConv_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  change f i (ρ.coeffL φ u) • r i = 0
  rw [apply_coeffL, hφ _ (hf i u hu), zero_smul]

end stable

/-- Complete reducibility in terms of the operators. -/
theorem isCompletelyReducible_iff : ρ.IsCompletelyReducible ↔ (fam ρ).HasStableComplements (p ^ s) := by
  have h1 : ∀ U : Subcomodule ρ, (fam ρ).Stab (p ^ s) U.toSubmodule := fun U n _ v hv => ⟨U.ac_mem _ hv, U.ac_mem _ hv⟩
  constructor
  · intro h U hU
    obtain ⟨W, hW⟩ := h ⟨U, fun _ => coact_mem_of_stab hU⟩
    exact ⟨W.toSubmodule, h1 W, hW⟩
  · intro h U
    obtain ⟨W, hW, hc⟩ := h U.toSubmodule (h1 U)
    exact ⟨⟨W, fun _ => coact_mem_of_stab hW⟩, hc⟩

end SL2Frob

end GroupScheme

end AlgebraicGeometry
