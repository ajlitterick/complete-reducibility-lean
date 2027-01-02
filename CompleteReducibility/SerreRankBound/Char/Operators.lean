/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.Char.Chain

/-!
# Representations of `SL₂` with a basis of weight vectors: the commutator of raising and lowering operators

Let `σ` be a rational representation of `SL₂` in characteristic `p` with a basis of weight vectors of weights `w`. Write `A_m`, `B_m` for the parts of weight `2 m` and `-2 m` of the
matrices of `x(1)` and `y(1)` (the divided powers of `e` and `f`). From `x(t) y(s) = y(s / u) h(u) x(t / u)`, `u = 1 + s t`, one gets on the weight space of weight `l`
`∑ₘ Tᵐ Aₘ Bₘ = (1 + T)ˡ ∑ₘ Tᵐ Bₘ Aₘ`.

* `trace_dvd`: let `S` be a set of basis elements with weights in `q ℤ`, `q = pⁱ`, which is closed under the steps of weight `± 2 q`. Then `p q` divides the sum of the weights of `S`.
  This is the statement that the infinitesimal group of height `i + 1` has no characters.
* `exists_below`, `exists_two_below`: let `l = m q + s` be a weight, `p ∤ m`, `0 ≤ s < q`, such that there are no weights `l + 2 n` for `0 < n ≤ q`. Then `l - 2 q` is a weight, and its
  multiplicity is at least two if this holds for `l`.
* `no_seven`: there is no module with the weights `±10 q, ±4 q, ±2 q, 0` for `p = 5`.
-/

open Matrix Polynomial SL2Poly SL2Restricted SL2Restricted.IsRestricted SL2Ext Module.End
open scoped Classical

set_option linter.unusedSectionVars false

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1

open LeviProjection

/-- The coefficient of a power of `p` in the binomial coefficient. -/
theorem choose_add_pow {p : ℕ} [Fact p.Prime] (m i : ℕ) : ∀ s < p ^ i, (m * p ^ i + s).choose (p ^ i) ≡ m [MOD p] := by
  induction i with
  | zero => intro s hs; rw [pow_zero] at hs; rw [pow_zero, mul_one, Nat.choose_one_right, Nat.lt_one_iff.1 hs, add_zero]
  | succ i ih =>
    intro s hs
    have hp : 0 < p := (Fact.out : p.Prime).pos
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := m * p ^ (i + 1) + s) (k := p ^ (i + 1)) (p := p)
    have e1 : p ^ (i + 1) % p = 0 := by rw [pow_succ, Nat.mul_mod_left]
    have e2 : p ^ (i + 1) / p = p ^ i := by rw [pow_succ, Nat.mul_div_cancel _ hp]
    have e3 : (m * p ^ (i + 1) + s) / p = m * p ^ i + s / p := by
      rw [show m * p ^ (i + 1) + s = s + p * (m * p ^ i) by ring, Nat.add_mul_div_left _ _ hp, add_comm]
    rw [e1, e2, e3, Nat.choose_zero_right, one_mul] at h
    exact h.trans (ih _ (Nat.div_lt_of_lt_mul (by rwa [pow_succ, mul_comm] at hs)))

variable {k : Type*} [Field k] [IsAlgClosed k] {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : SpecialLinearGroup (Fin 2) k →* Module.End k (ι → k)} {w : ι → ℤ}

/-- The entries of the matrix of `y(1)`. -/
def lowEnt (σ : SpecialLinearGroup (Fin 2) k →* Module.End k (ι → k)) (β' β : ι) : k := σ (lower 1) (Pi.single β 1) β'

variable {D : ℕ}

/-- The entries of `y(t)` are monomials. -/
theorem lower_mono (hd : Diag σ w) (hy : PolyLE D fun t => σ (lower t)) (β' β : ι) :
    (∀ n : ℕ, w β = w β' + 2 * n → ∀ t, σ (lower t) (Pi.single β 1) β' = lowEnt σ β' β * t ^ n) ∧
      ((∀ n : ℕ, w β ≠ w β' + 2 * n) → ∀ t, σ (lower t) (Pi.single β 1) β' = 0) := by
  obtain ⟨q, -, hq⟩ := hy (LinearMap.proj β') (Pi.single β 1)
  change ∀ t, σ (lower t) (Pi.single β 1) β' = q.eval t at hq
  have h1 : ∀ {j}, q.coeff j ≠ 0 → w β = w β' + 2 * j := fun {j} hj => by
    have := coeff_of_homog (q := q) (m := w β' - w β) (ε := -1) (fun r t => by rw [← hq, ← hq, homog_lower hd]) hj
    omega
  constructor
  · intro n hn t
    have h2 : q = C (q.coeff n) * X ^ n := by
      ext j
      rw [coeff_C_mul_X_pow]
      split_ifs with h
      · rw [h]
      · by_contra h0
        have := h1 h0
        omega
    have h3 : lowEnt σ β' β = q.coeff n := by
      rw [lowEnt, hq]; conv_lhs => rw [h2]
      simp
    rw [hq, h3]; conv_lhs => rw [h2]
    simp
  · intro hn t
    have h2 : q = 0 := by
      ext j; rw [coeff_zero]; by_contra h0; exact hn j (h1 h0)
    rw [hq, h2, eval_zero]

theorem lowEnt_eq_zero (hd : Diag σ w) (hy : PolyLE D fun t => σ (lower t)) {β' β : ι} (h : ∀ n : ℕ, w β ≠ w β' + 2 * n) : lowEnt σ β' β = 0 :=
  (lower_mono hd hy β' β).2 h 1

/-- `x(t) y(s) = y(s / u) h(u) x(t / u)` with `u = 1 + s t`. -/
theorem upper_mul_lower {s t : k} (u : kˣ) (hu : (u : k) = 1 + s * t) : upper t * lower s = lower (s * ((u⁻¹ : kˣ) : k)) * tor u * upper (t * ((u⁻¹ : kˣ) : k)) := by
  have h0 := u.ne_zero
  have h1 : ((u⁻¹ : kˣ) : k) = (u : k)⁻¹ := Units.val_inv_eq_inv_val u
  apply ext_fin <;> simp only [mul_fin] <;> simp [tor, upper, lower, h1] <;> field_simp <;> rw [hu] <;> ring

/-- The entry at `(β', β)` of `A_m B_m`. -/
noncomputable def aC (σ : SpecialLinearGroup (Fin 2) k →* Module.End k (ι → k)) (w : ι → ℤ) (β' β : ι) (m : ℕ) : k :=
  ∑ δ, if w β = w δ + 2 * m then ent σ β' δ * lowEnt σ δ β else 0

/-- The entry at `(β', β)` of `B_m A_m`. -/
noncomputable def bC (σ : SpecialLinearGroup (Fin 2) k →* Module.End k (ι → k)) (w : ι → ℤ) (β' β : ι) (m : ℕ) : k :=
  ∑ δ, if w δ = w β + 2 * m then lowEnt σ β' δ * ent σ δ β else 0

/-- The polynomials with the coefficients `aC` and `bC`. -/
theorem exists_poly_pair (hd : Diag σ w) (hx : PolyLE D fun t => σ (upper t)) (hy : PolyLE D fun t => σ (lower t)) {β' β : ι} (hw : w β' = w β) :
    ∃ F G : k[X], (∀ m, F.coeff m = aC σ w β' β m) ∧ (∀ m, G.coeff m = bC σ w β' β m) ∧
      ∀ u : kˣ, F.eval ((u : k) - 1) = ((u ^ w β : kˣ) : k) * G.eval ((u : k) - 1) := by
  let e : ι → ℕ := fun δ => ((w β - w δ) / 2).toNat
  let e' : ι → ℕ := fun δ => ((w δ - w β) / 2).toNat
  refine ⟨∑ δ, C (ent σ β' δ * lowEnt σ δ β) * X ^ e δ, ∑ δ, C (lowEnt σ β' δ * ent σ δ β) * X ^ e' δ, fun m => ?_, fun m => ?_, fun u => ?_⟩
  · rw [finsetSum_coeff, aC]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [coeff_C_mul_X_pow]
    by_cases h3 : ∃ n : ℕ, w β = w δ + 2 * n
    · obtain ⟨n, hn⟩ := h3
      have he : e δ = n := by simp only [e]; omega
      rw [he]
      by_cases hb : m = n
      · rw [ite_eq_left hb, ite_eq_left (by omega)]
      · rw [ite_eq_right hb, ite_eq_right (by omega)]
    · push Not at h3
      rw [lowEnt_eq_zero hd hy h3, mul_zero]; simp
  · rw [finsetSum_coeff, bC]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [coeff_C_mul_X_pow]
    by_cases h3 : ∃ n : ℕ, w δ = w β + 2 * n
    · obtain ⟨n, hn⟩ := h3
      have he : e' δ = n := by simp only [e']; omega
      rw [he]
      by_cases hb : m = n
      · rw [ite_eq_left hb, ite_eq_left (by omega)]
      · rw [ite_eq_right hb, ite_eq_right (by omega)]
    · push Not at h3
      rw [ent_eq_zero hd hx h3, mul_zero]; simp
  · have h1 := congrFun (LinearMap.congr_fun (congrArg σ (upper_mul_lower (s := (u : k) - 1) (t := 1) u (by ring))) (Pi.single β 1)) β'
    rw [map_mul, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, apply_eq_sum, apply_eq_sum (σ (lower _))] at h1
    rw [eval_finsetSum, eval_finsetSum, Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun δ _ => ?_) (h1.trans (Finset.sum_congr rfl fun δ _ => ?_))
    · rw [eval_mul, eval_C, eval_pow, eval_X]
      by_cases h3 : ∃ n : ℕ, w β = w δ + 2 * n
      · obtain ⟨n, hn⟩ := h3
        rw [(lower_mono hd hy δ β).1 n hn, show e δ = n by simp only [e]; omega]
        change _ = ent σ β' δ * _
        ring
      · push Not at h3
        rw [(lower_mono hd hy δ β).2 h3, lowEnt_eq_zero hd hy h3]; ring
    · rw [hd, eval_mul, eval_C, eval_pow, eval_X]
      by_cases h3 : ∃ n : ℕ, w δ = w β + 2 * n
      · obtain ⟨n, hn⟩ := h3
        rw [(upper_entry hd hx δ β).1 n hn, (lower_mono hd hy β' δ).1 n (by rw [hw, hn]), show e' δ = n by simp only [e']; omega, hn, _root_.zpow_add, Units.val_mul]
        have h4 : (((u ^ (2 * (n : ℤ)) : kˣ)) : k) = (u : k) ^ n * (u : k) ^ n := by
          rw [Units.val_zpow_eq_zpow_val, two_mul, zpow_add₀ u.ne_zero, zpow_natCast]
        rw [h4, Units.val_inv_eq_inv_val, one_mul, mul_pow, inv_pow]
        have := pow_ne_zero n u.ne_zero
        field_simp
      · push Not at h3
        rw [(upper_entry hd hx δ β).2 h3, ent_eq_zero hd hx h3]; ring

/-- The identity for weights `l ≥ 0`. -/
theorem poly_pos {F G : k[X]} {l : ℕ} (h : ∀ u : kˣ, F.eval ((u : k) - 1) = ((u ^ (l : ℤ) : kˣ) : k) * G.eval ((u : k) - 1)) : F = (1 + X) ^ l * G := by
  have : Infinite k := IsAlgClosed.instInfinite
  refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (-1 : k)).infinite_compl.mono fun x hx => ?_)
  have h0 : 1 + x ≠ 0 := fun h0 => hx (by rw [Set.mem_singleton_iff]; linear_combination h0)
  have h1 := h (Units.mk0 _ h0)
  rw [zpow_natCast, Units.val_pow_eq_pow_val, Units.val_mk0, show 1 + x - 1 = x by ring] at h1
  rw [Set.mem_ofPred_eq, eval_mul, eval_pow, eval_add, eval_one, eval_X, h1]

/-- The identity for weights `-l ≤ 0`. -/
theorem poly_neg {F G : k[X]} {l : ℕ} (h : ∀ u : kˣ, F.eval ((u : k) - 1) = ((u ^ (-(l : ℤ)) : kˣ) : k) * G.eval ((u : k) - 1)) : G = (1 + X) ^ l * F :=
  poly_pos fun u => by
    rw [h u, ← mul_assoc, ← Units.val_mul, ← _root_.zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_mul]

/-- The coefficient of `T^q` in `(1 + T)^l G`. -/
theorem coeff_mul_of_gap {G : k[X]} {l q : ℕ} (hq : 0 < q) (h : ∀ m, 0 < m → m < q → G.coeff m = 0) : ((1 + X) ^ l * G).coeff q = G.coeff q + (l.choose q : k) * G.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Finset.sum_range_eq_add_Ico _ hq, Finset.sum_eq_zero fun m hm => ?_]
  · simp only [coeff_one_add_X_pow, Nat.choose_zero_right, Nat.cast_one, one_mul, tsub_zero, tsub_self, add_zero]
  · rw [Finset.mem_Ico] at hm
    rw [h _ (by omega) (by omega), mul_zero]

theorem ent_same (hd : Diag σ w) (hx : PolyLE D fun t => σ (upper t)) {β' β : ι} (hw : w β' = w β) : ent σ β' β = if β' = β then 1 else 0 := by
  have h1 := (upper_entry hd hx β' β).1 0 (by simp [hw]) 0
  rw [upper_zero, map_one, pow_zero, mul_one] at h1
  rw [← h1, one_apply_eq_self, Pi.single_apply]

theorem lowEnt_same (hd : Diag σ w) (hy : PolyLE D fun t => σ (lower t)) {β' β : ι} (hw : w β' = w β) : lowEnt σ β' β = if β' = β then 1 else 0 := by
  rw [lowEnt, lower_entry hd hy hw, Pi.single_apply]

theorem aC_zero (hd : Diag σ w) (hx : PolyLE D fun t => σ (upper t)) (hy : PolyLE D fun t => σ (lower t)) {β' β : ι} (hw : w β' = w β) : aC σ w β' β 0 = if β' = β then 1 else 0 := by
  rw [aC, Finset.sum_eq_single β]
  · rw [ite_eq_left (by simp), ent_same hd hx hw, lowEnt_same hd hy rfl, ite_eq_left rfl, mul_one]
  · intro δ _ hne
    split_ifs with h
    · rw [lowEnt_same hd hy (by simpa using h.symm), ite_eq_right hne, mul_zero]
    · rfl
  · simp

theorem bC_zero (hd : Diag σ w) (hx : PolyLE D fun t => σ (upper t)) (hy : PolyLE D fun t => σ (lower t)) {β' β : ι} (hw : w β' = w β) : bC σ w β' β 0 = if β' = β then 1 else 0 := by
  rw [bC, Finset.sum_eq_single β]
  · rw [ite_eq_left (by simp), ent_same hd hx rfl, lowEnt_same hd hy hw, ite_eq_left rfl, mul_one]
  · intro δ _ hne
    split_ifs with h
    · rw [ent_same hd hx (by simpa using h), ite_eq_right hne, mul_zero]
    · rfl
  · simp

/-- `A_q B_q = B_q A_q + (l choose q)` on the weight space of weight `l ≥ 0`, if there are no steps of weight `2 m` for `0 < m < q`. -/
theorem comm_pos (hd : Diag σ w) (hx : PolyLE D fun t => σ (upper t)) (hy : PolyLE D fun t => σ (lower t)) {β' β : ι} {l q : ℕ} (hw : w β' = l) (hw' : w β = l) (hq : 0 < q)
    (h : ∀ m, 0 < m → m < q → bC σ w β' β m = 0) : aC σ w β' β q = bC σ w β' β q + (l.choose q : k) * if β' = β then 1 else 0 := by
  obtain ⟨F, G, hF, hG, hFG⟩ := exists_poly_pair hd hx hy (hw.trans hw'.symm)
  rw [hw'] at hFG
  rw [← hF, poly_pos hFG, coeff_mul_of_gap hq fun m h1 h2 => by rw [hG, h m h1 h2], hG, hG, bC_zero hd hx hy (hw.trans hw'.symm)]

/-- `B_q A_q = A_q B_q + (l choose q)` on the weight space of weight `-l ≤ 0`, if there are no steps of weight `2 m` for `0 < m < q`. -/
theorem comm_neg (hd : Diag σ w) (hx : PolyLE D fun t => σ (upper t)) (hy : PolyLE D fun t => σ (lower t)) {β' β : ι} {l q : ℕ} (hw : w β' = -(l : ℤ)) (hw' : w β = -(l : ℤ)) (hq : 0 < q)
    (h : ∀ m, 0 < m → m < q → aC σ w β' β m = 0) : bC σ w β' β q = aC σ w β' β q + (l.choose q : k) * if β' = β then 1 else 0 := by
  obtain ⟨F, G, hF, hG, hFG⟩ := exists_poly_pair hd hx hy (hw.trans hw'.symm)
  rw [hw'] at hFG
  rw [← hG, poly_neg hFG, coeff_mul_of_gap hq fun m h1 h2 => by rw [hF, h m h1 h2], hF, hF, aC_zero hd hx hy (hw.trans hw'.symm)]

section CharP
variable {p : ℕ} [Fact p.Prime] [CharP k p]

/-- **The trace.** The sum of the weights of a set which is closed under steps of weight `2 q` is divisible by `p q`. -/
theorem trace_dvd (hd : Diag σ w) (hx : PolyLE D fun t => σ (upper t)) (hy : PolyLE D fun t => σ (lower t)) {i : ℕ} {S : Finset ι} {a : ι → ℤ} (ha : ∀ x ∈ S, w x = a x * (p ^ i : ℕ))
    (h1 : ∀ x ∈ S, ∀ y, ent σ y x ≠ 0 → w y = w x + 2 * (p ^ i : ℕ) → y ∈ S) (h2 : ∀ x ∈ S, ∀ y, ent σ x y ≠ 0 → w x = w y + 2 * (p ^ i : ℕ) → y ∈ S)
    (h3 : ∀ x ∈ S, ∀ y, ∀ m : ℕ, 0 < m → m < p ^ i → ent σ y x ≠ 0 → w y ≠ w x + 2 * m) (h4 : ∀ x ∈ S, ∀ y, ∀ m : ℕ, 0 < m → m < p ^ i → ent σ x y ≠ 0 → w x ≠ w y + 2 * m) :
    (p : ℤ) ∣ ∑ x ∈ S, a x := by
  have hq : 0 < p ^ i := pow_pos (Fact.out : p.Prime).pos _
  have key : ∀ x ∈ S, (a x : k) = aC σ w x x (p ^ i) - bC σ w x x (p ^ i) := fun x hxS => by
    have hc : ∀ m : ℕ, ((m * p ^ i).choose (p ^ i) : k) = m := fun m => by
      have := choose_add_pow (p := p) m i 0 hq
      rw [add_zero] at this
      exact (CharP.natCast_eq_natCast k p).2 this
    rcases le_total 0 (a x) with h0 | h0
    · obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le h0
      have hw : w x = ((l * p ^ i : ℕ) : ℤ) := by rw [ha x hxS, hl]; push_cast; ring
      rw [comm_pos hd hx hy hw hw hq fun m hm hm' => Finset.sum_eq_zero fun δ _ => ?_, hc, ite_eq_left rfl, hl]
      · push_cast; ring
      · split_ifs with h
        · by_cases h5 : ent σ δ x = 0
          · rw [h5, mul_zero]
          · exact absurd h (h3 x hxS δ m hm hm' h5)
        · rfl
    · obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h0)
      have hw : w x = -((l * p ^ i : ℕ) : ℤ) := by rw [ha x hxS, show a x = -(l : ℤ) by omega]; push_cast; ring
      rw [comm_neg hd hx hy hw hw hq fun m hm hm' => Finset.sum_eq_zero fun δ _ => ?_, hc, ite_eq_left rfl, show a x = -(l : ℤ) by omega]
      · push_cast; ring
      · split_ifs with h
        · by_cases h5 : ent σ x δ = 0
          · rw [h5, zero_mul]
          · exact absurd h (h4 x hxS δ m hm hm' h5)
        · rfl
  rw [← CharP.intCast_eq_zero_iff k p, Int.cast_sum, Finset.sum_congr rfl key, Finset.sum_sub_distrib, sub_eq_zero]
  have e1 : ∀ x ∈ S, aC σ w x x (p ^ i) = ∑ δ ∈ S, if w x = w δ + 2 * (p ^ i : ℕ) then ent σ x δ * lowEnt σ δ x else 0 := fun x hxS =>
    (Finset.sum_subset (Finset.subset_univ S) fun δ _ hδ => by
      split_ifs with h
      · by_cases h5 : ent σ x δ = 0
        · rw [h5, zero_mul]
        · exact absurd (h2 x hxS δ h5 h) hδ
      · rfl).symm
  have e2 : ∀ x ∈ S, bC σ w x x (p ^ i) = ∑ δ ∈ S, if w δ = w x + 2 * (p ^ i : ℕ) then lowEnt σ x δ * ent σ δ x else 0 := fun x hxS =>
    (Finset.sum_subset (Finset.subset_univ S) fun δ _ hδ => by
      split_ifs with h
      · by_cases h5 : ent σ δ x = 0
        · rw [h5, mul_zero]
        · exact absurd (h1 x hxS δ h5 h) hδ
      · rfl).symm
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_comm]
  exact Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun x _ => by split_ifs <;> ring

/-- `A_q B_q = m` on a weight space of weight `m q + s` without weights above. -/
theorem aC_top (hd : Diag σ w) (hx : PolyLE D fun t => σ (upper t)) (hy : PolyLE D fun t => σ (lower t)) {i m s : ℕ} (hs : s < p ^ i) {x y : ι} (hwx : w x = (m * p ^ i + s : ℕ))
    (hwy : w y = (m * p ^ i + s : ℕ)) (h : ∀ z, ∀ n : ℕ, 0 < n → n ≤ p ^ i → ent σ z x ≠ 0 → w z ≠ w x + 2 * n) : aC σ w y x (p ^ i) = (m : k) * if y = x then 1 else 0 := by
  have hq : 0 < p ^ i := pow_pos (Fact.out : p.Prime).pos _
  have h0 : ∀ n, 0 < n → n ≤ p ^ i → bC σ w y x n = 0 := fun n h1 h2 => Finset.sum_eq_zero fun δ _ => by
    split_ifs with h3
    · by_cases h5 : ent σ δ x = 0
      · rw [h5, mul_zero]
      · exact absurd h3 (h δ n h1 h2 h5)
    · rfl
  rw [comm_pos hd hx hy hwy hwx hq fun n h1 h2 => h0 n h1 h2.le, h0 _ hq le_rfl, zero_add, (CharP.natCast_eq_natCast k p).2 (choose_add_pow (p := p) m i s hs)]

/-- **The next weight.** -/
theorem exists_below (hd : Diag σ w) (hx : PolyLE D fun t => σ (upper t)) (hy : PolyLE D fun t => σ (lower t)) {i m s : ℕ} (hs : s < p ^ i) (hm : ¬ p ∣ m) {x : ι}
    (hwx : w x = (m * p ^ i + s : ℕ)) (h : ∀ z, ∀ n : ℕ, 0 < n → n ≤ p ^ i → ent σ z x ≠ 0 → w z ≠ w x + 2 * n) : ∃ y, w x = w y + 2 * (p ^ i : ℕ) ∧ ent σ x y ≠ 0 := by
  have h1 := aC_top hd hx hy hs hwx hwx h
  rw [ite_eq_left rfl, mul_one] at h1
  obtain ⟨y, -, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.trans_ne fun h0 => hm ((CharP.cast_eq_zero_iff k p m).1 h0))
  split_ifs at h2 with h3
  · exact ⟨y, h3, left_ne_zero_of_mul h2⟩
  · exact absurd rfl h2

/-- **The next weight, multiplicity two.** -/
theorem exists_two_below (hd : Diag σ w) (hx : PolyLE D fun t => σ (upper t)) (hy : PolyLE D fun t => σ (lower t)) {i m s : ℕ} (hs : s < p ^ i) (hm : ¬ p ∣ m) {x x' : ι} (hne : x ≠ x')
    (hwx : w x = (m * p ^ i + s : ℕ)) (hwx' : w x' = (m * p ^ i + s : ℕ)) (h : ∀ z, ∀ n : ℕ, 0 < n → n ≤ p ^ i → ent σ z x ≠ 0 → w z ≠ w x + 2 * n)
    (h' : ∀ z, ∀ n : ℕ, 0 < n → n ≤ p ^ i → ent σ z x' ≠ 0 → w z ≠ w x' + 2 * n) :
    ∃ y y', y ≠ y' ∧ w x = w y + 2 * (p ^ i : ℕ) ∧ w x = w y' + 2 * (p ^ i : ℕ) ∧ (ent σ x y ≠ 0 ∨ ent σ x' y ≠ 0) ∧ (ent σ x y' ≠ 0 ∨ ent σ x' y' ≠ 0) := by
  have hm0 : (m : k) ≠ 0 := fun h0 => hm ((CharP.cast_eq_zero_iff k p m).1 h0)
  have hww : w x' = w x := hwx'.trans hwx.symm
  obtain ⟨y, hy1, hy2⟩ := exists_below hd hx hy hs hm hwx h
  by_contra! hcon
  have h0 : ∀ z, z ≠ y → w x = w z + 2 * (p ^ i : ℕ) → ent σ x z = 0 ∧ ent σ x' z = 0 := fun z hz hz' => by
    by_contra h1
    rw [not_and_or] at h1
    obtain ⟨h2, h3⟩ := hcon y z hz.symm hy1 hz' (.inl hy2)
    exact h1.elim (· h2) (· h3)
  have e : ∀ a b, (a = x ∨ a = x') → w b = w x → aC σ w a b (p ^ i) = ent σ a y * lowEnt σ y b := fun a b ha hb => by
    rw [aC, Finset.sum_eq_single y]
    · rw [ite_eq_left (by rw [hb, hy1])]
    · intro z _ hz
      split_ifs with h1
      · have h2 := h0 z hz (by rw [← hb, h1])
        rcases ha with rfl | rfl
        · rw [h2.1, zero_mul]
        · rw [h2.2, zero_mul]
      · rfl
    · simp
  have e1 := (e x x (.inl rfl) rfl).symm.trans (aC_top hd hx hy hs hwx hwx h)
  have e2 := (e x x' (.inl rfl) hww).symm.trans (aC_top hd hx hy hs hwx' hwx h')
  have e3 := (e x' x (.inr rfl) rfl).symm.trans (aC_top hd hx hy hs hwx hwx' h)
  have e4 := (e x' x' (.inr rfl) hww).symm.trans (aC_top hd hx hy hs hwx' hwx' h')
  rw [ite_eq_left rfl, mul_one] at e1 e4
  rw [ite_eq_right hne, mul_zero] at e2
  exact mul_ne_zero hm0 hm0 (by linear_combination (-(m : k)) * e1 + (-(ent σ x y * lowEnt σ y x)) * e4 + (ent σ x' y * lowEnt σ y x) * e2)

end CharP

/-- An entry of `y(1)` is zero if it is not a composite. -/
theorem lowEnt_eq_zero_of_indecomposable (hd : Diag σ w) (hy : PolyLE D fun t => σ (lower t)) {β' β : ι} {N j : ℕ} (hw : w β = w β' + 2 * N) (hj : 0 < j) (hjN : j < N)
    (hc : (N.choose j : k) ≠ 0) (h : ∀ δ, lowEnt σ β' δ ≠ 0 → lowEnt σ δ β ≠ 0 → w δ = w β' ∨ w δ = w β) : lowEnt σ β' β = 0 := by
  have : Infinite k := IsAlgClosed.instInfinite
  have h1 : C (lowEnt σ β' β) * (1 + X : k[X]) ^ N = C (lowEnt σ β' β) + C (lowEnt σ β' β) * X ^ N := Polynomial.funext fun t => by
    have h2 := (lower_mono hd hy β' β).1 N hw (1 + t)
    rw [show lower (1 + t) = lower (1 : k) * lower t from by rw [← lower_add], map_mul, mul_apply_eq_comp, apply_eq_sum] at h2
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one]
    have hne : β ≠ β' := fun h => by rw [h] at hw; omega
    rw [← h2, Finset.sum_eq_add_of_mem β β' (Finset.mem_univ _) (Finset.mem_univ _) hne fun δ _ hδ => ?_]
    · rw [(lower_mono hd hy β β).1 0 (by simp), (lower_mono hd hy β' β).1 N hw, lowEnt_same hd hy rfl, ite_eq_left rfl]
      have h3 : σ (lower 1) (Pi.single β' 1) β' = 1 := (lowEnt_same hd hy rfl).trans (ite_eq_left rfl)
      rw [h3, (lower_mono hd hy β' β).1 N hw t]; ring
    · by_cases h3 : lowEnt σ β' δ = 0
      · exact mul_eq_zero_of_left h3 _
      · by_cases h4 : lowEnt σ δ β = 0
        · refine mul_eq_zero_of_right _ ?_
          by_cases h5 : ∃ n : ℕ, w β = w δ + 2 * n
          · obtain ⟨n, hn⟩ := h5
            rw [(lower_mono hd hy δ β).1 n hn, h4, zero_mul]
          · push Not at h5; exact (lower_mono hd hy δ β).2 h5 t
        · exfalso
          rcases h δ h3 h4 with h5 | h5
          · rw [lowEnt_same hd hy h5.symm] at h3; exact h3 (ite_eq_right hδ.2.symm)
          · rw [lowEnt_same hd hy h5] at h4; exact h4 (ite_eq_right hδ.1)
  have h2 := congrArg (fun q => q.coeff j) h1
  simp only [coeff_C_mul, coeff_add, coeff_one_add_X_pow, coeff_C, coeff_X_pow, hj.ne', hjN.ne, ite_false, mul_zero, add_zero] at h2
  exact (mul_eq_zero.1 h2).resolve_right hc

/-- The entry at `(β', β)` for a highest weight `w β`. -/
theorem ent_mul_lowEnt_eq_zero (hd : Diag σ w) (hx : PolyLE D fun t => σ (upper t)) (hy : PolyLE D fun t => σ (lower t)) {β' β δ₀ : ι} (htop : ∀ z, ent σ z β ≠ 0 → z = β)
    (h0 : lowEnt σ β' β = 0) (hu : ∀ δ, w δ = w δ₀ → ent σ β' δ ≠ 0 → lowEnt σ δ β ≠ 0 → δ = δ₀) : ent σ β' δ₀ * lowEnt σ δ₀ β = 0 := by
  by_cases h8 : ∃ n : ℕ, w β = w δ₀ + 2 * n
  swap
  · push Not at h8; rw [lowEnt_eq_zero hd hy h8, mul_zero]
  have : Infinite k := IsAlgClosed.instInfinite
  let e : ι → ℕ := fun δ => ((w β - w δ) / 2).toNat
  have hlow : ∀ δ s, σ (lower s) (Pi.single β 1) δ = lowEnt σ δ β * s ^ e δ := fun δ s => by
    by_cases h5 : ∃ n : ℕ, w β = w δ + 2 * n
    · obtain ⟨n, hn⟩ := h5
      rw [(lower_mono hd hy δ β).1 n hn, show e δ = n by simp only [e]; omega]
    · push Not at h5; rw [(lower_mono hd hy δ β).2 h5, lowEnt_eq_zero hd hy h5, zero_mul]
  have hz : ∀ s, σ (lower s) (Pi.single β 1) β' = 0 := fun s => by rw [hlow, h0, zero_mul]
  have hupp : ∀ δ t, δ ≠ β → σ (upper t) (Pi.single β 1) δ = 0 := fun δ t hne => by
    have h6 : ent σ δ β = 0 := by by_contra h; exact hne (htop δ h)
    by_cases h5 : ∃ n : ℕ, w δ = w β + 2 * n
    · obtain ⟨n, hn⟩ := h5; rw [(upper_entry hd hx δ β).1 n hn, h6, zero_mul]
    · push Not at h5; exact (upper_entry hd hx δ β).2 h5 t
  have h1 : (∑ δ, C (ent σ β' δ * lowEnt σ δ β) * X ^ e δ : k[X]) = 0 := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (-1 : k)).infinite_compl.mono fun s hs => ?_)
    have hu0 : 1 + s ≠ 0 := fun h0 => hs (by rw [Set.mem_singleton_iff]; linear_combination h0)
    have h2 := congrFun (LinearMap.congr_fun (congrArg σ (upper_mul_lower (s := s) (t := 1) (Units.mk0 _ hu0) (by rw [Units.val_mk0, mul_one]))) (Pi.single β 1)) β'
    rw [map_mul, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, apply_eq_sum, apply_eq_sum (σ (lower _))] at h2
    rw [Set.mem_ofPred_eq, eval_zero, eval_finsetSum]
    refine Eq.trans (Finset.sum_congr rfl fun δ _ => ?_) (h2.trans (Finset.sum_eq_zero fun δ _ => ?_))
    · rw [eval_mul, eval_C, eval_pow, eval_X, hlow, mul_assoc]; rfl
    · rw [hd]
      by_cases h3 : δ = β
      · rw [h3, hz, zero_mul]
      · rw [hupp δ _ h3, mul_zero, mul_zero]
  have h2 := congrArg (fun q => q.coeff (e δ₀)) h1
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at h2
  rw [Finset.sum_eq_single δ₀] at h2
  · rwa [ite_eq_left rfl] at h2
  · intro δ _ hne
    split_ifs with h3
    · by_contra h4
      have h5 := left_ne_zero_of_mul h4
      have h6 := right_ne_zero_of_mul h4
      refine hne (hu δ ?_ h5 h6)
      have h7 : ∃ n : ℕ, w β = w δ + 2 * n := by by_contra h; push Not at h; exact h6 (lowEnt_eq_zero hd hy h)
      obtain ⟨n, hn⟩ := h7; obtain ⟨n', hn'⟩ := h8; simp only [e] at h3; omega
    · rfl
  · simp

section Seven
variable [CharP k 5]

/-- **There is no module with the weights `±10 q, ±4 q, ±2 q, 0` in characteristic `5`.** Here `S` is a set of basis elements which is closed under the action, `x₁₀, x₄, x₂, x₀` are the
only elements of `S` with the weights `10 q, 4 q, 2 q, 0`. The weight space of weight zero would contain the image of the weight space of weight `10 q` under `f^(5 q)`, on which `e^(q)`
is zero, and the image of the weight space of weight `4 q` under `f^(2 q)`, on which `e^(q)` is not zero. -/
theorem no_seven (hd : Diag σ w) (hx : PolyLE D fun t => σ (upper t)) (hy : PolyLE D fun t => σ (lower t)) {i : ℕ} {S : Set ι}
    (hS : ∀ x ∈ S, ∀ y, ent σ y x ≠ 0 ∨ ent σ x y ≠ 0 ∨ lowEnt σ y x ≠ 0 ∨ lowEnt σ x y ≠ 0 → y ∈ S)
    (hval : ∀ y ∈ S, w y = 10 * (5 ^ i : ℕ) ∨ w y = 4 * (5 ^ i : ℕ) ∨ w y = 2 * (5 ^ i : ℕ) ∨ w y = 0 ∨ w y = -(2 * (5 ^ i : ℕ)) ∨ w y = -(4 * (5 ^ i : ℕ)) ∨ w y = -(10 * (5 ^ i : ℕ)))
    {xa xb xc xd : ι} (ha : xa ∈ S) (hb : xb ∈ S) (hc : xc ∈ S) (hwa : w xa = 10 * (5 ^ i : ℕ)) (hwb : w xb = 4 * (5 ^ i : ℕ)) (hwc : w xc = 2 * (5 ^ i : ℕ)) (hwd : w xd = 0)
    (huc : ∀ y ∈ S, w y = w xc → y = xc) (hud : ∀ y ∈ S, w y = w xd → y = xd) (hua : ∀ y ∈ S, w y = w xa → y = xa) : False := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hq : 0 < 5 ^ i := by positivity
  have h5 : (5 : k) = 0 := by exact_mod_cast CharP.cast_eq_zero k 5
  have h1 : (1 : k) ≠ 0 := one_ne_zero
  -- the string from `4 q` to `0`
  have e1 : ent σ xb xc * lowEnt σ xc xb = 4 := by
    have h := aC_top (p := 5) (i := i) (m := 4) (s := 0) hd hx hy hq (x := xb) (y := xb) (by omega) (by omega) fun z n h2 h3 h4 h5 => by
      have := hval z (hS xb hb z (.inl h4)); omega
    rw [ite_eq_left rfl, mul_one, aC, Finset.sum_eq_single xc] at h
    · rw [ite_eq_left (by omega)] at h; exact_mod_cast h
    · intro δ _ hne
      split_ifs with h2
      · by_contra h3
        exact hne (huc δ (hS xb hb δ (.inr (.inl (left_ne_zero_of_mul h3)))) (by omega))
      · rfl
    · simp
  have e2 : ent σ xc xd * lowEnt σ xd xc = 6 := by
    have h := comm_pos (l := 2 * 5 ^ i) (q := 5 ^ i) hd hx hy (β' := xc) (β := xc) (by omega) (by omega) hq fun m h2 h3 => Finset.sum_eq_zero fun δ _ => by
      split_ifs with h4
      · by_contra h5
        have := hval δ (hS xc hc δ (.inl (right_ne_zero_of_mul h5))); omega
      · rfl
    have h' : ((2 * 5 ^ i).choose (5 ^ i) : k) = 2 := by
      have := (CharP.natCast_eq_natCast k 5).2 (choose_add_pow (p := 5) 2 i 0 hq)
      rw [add_zero] at this; exact_mod_cast this
    have h6 : bC σ w xc xc (5 ^ i) = 4 := by
      rw [bC, Finset.sum_eq_single xb, ite_eq_left (by omega), mul_comm, e1]
      · intro δ _ hne
        split_ifs with h2
        · by_contra h3
          have h4 := hS xc hc δ (.inl (right_ne_zero_of_mul h3))
          have h7 : w δ = w xb := by omega
          have h8 := aC_top (p := 5) (i := i) (m := 4) (s := 0) hd hx hy hq (x := xb) (y := δ) (by omega) (by omega) fun z n h2 h3 h4 h5 => by
            have := hval z (hS xb hb z (.inl h4)); omega
          have h9 := aC_top (p := 5) (i := i) (m := 4) (s := 0) hd hx hy hq (x := δ) (y := δ) (by omega) (by omega) fun z n h2 h3 h4' h5 => by
            have := hval z (hS δ h4 z (.inl h4')); omega
          have key : ∀ a b, a ∈ S → w a = w xb → w b = w xb → aC σ w a b (5 ^ i) = ent σ a xc * lowEnt σ xc b := fun a b ha hwa hwb => by
            rw [aC, Finset.sum_eq_single xc]
            · rw [ite_eq_left (by omega)]
            · intro z _ hz
              split_ifs with h2
              · by_contra h3
                exact hz (huc z (hS a ha z (.inr (.inl (left_ne_zero_of_mul h3)))) (by omega))
              · rfl
            · simp
          rw [key δ xb h4 h7 rfl, ite_eq_right hne, mul_zero] at h8
          rw [key δ δ h4 h7 h7, ite_eq_left rfl, mul_one] at h9
          have h10 : lowEnt σ xc xb ≠ 0 := fun h0 => by rw [h0, mul_zero] at e1; exact h1 (by linear_combination e1 + h5)
          have h11 := (mul_eq_zero.1 h8).resolve_right h10
          rw [h11, zero_mul] at h9
          exact h1 (by push_cast at h9; linear_combination h9 + h5)
        · rfl
      · simp
    rw [h', h6, ite_eq_left rfl, aC, Finset.sum_eq_single xd] at h
    · rw [ite_eq_left (by omega)] at h; rw [h]; ring
    · intro δ _ hne
      split_ifs with h2
      · by_contra h3
        exact hne (hud δ (hS xc hc δ (.inr (.inl (left_ne_zero_of_mul h3)))) (by omega))
      · rfl
    · simp
  -- the step from `10 q` to `0`
  have htop : ∀ z, ent σ z xa ≠ 0 → z = xa := fun z hz => by
    refine hua z (hS xa ha z (.inl hz)) ?_
    have h2 : ∃ n : ℕ, w z = w xa + 2 * n := by by_contra h; push Not at h; exact hz (ent_eq_zero hd hx h)
    have h3 := hval z (hS xa ha z (.inl hz))
    omega
  have hq' : 5 ^ (i + 1) = 5 * 5 ^ i := by ring
  have e3 : ent σ xa xd * lowEnt σ xd xa = 2 := by
    have h := aC_top (p := 5) (i := i + 1) (m := 2) (s := 0) hd hx hy (by positivity) (x := xa) (y := xa) (by rw [hq']; omega) (by rw [hq']; omega)
      fun z n h2 h3 h4 h5 => by rw [htop z h4] at h5; omega
    rw [ite_eq_left rfl, mul_one, aC, Finset.sum_eq_single xd] at h
    · rw [ite_eq_left (by rw [hq']; omega)] at h; exact_mod_cast h
    · intro δ _ hne
      split_ifs with h2
      · by_contra h3
        exact hne (hud δ (hS xa ha δ (.inr (.inl (left_ne_zero_of_mul h3)))) (by rw [hq'] at h2; omega))
      · rfl
    · simp
  have hch : ∀ m : ℕ, ¬ 5 ∣ m → ((m * 5 ^ i).choose (5 ^ i) : k) ≠ 0 := fun m hm h0 => by
    have := (CharP.natCast_eq_natCast k 5).2 (choose_add_pow (p := 5) m i 0 hq)
    rw [add_zero, h0] at this
    exact hm ((CharP.cast_eq_zero_iff k 5 m).1 this.symm)
  have hlt : ∀ {a b : ι}, lowEnt σ a b ≠ 0 → ∃ n : ℕ, w b = w a + 2 * n := fun {a b} h => by by_contra h2; push Not at h2; exact h (lowEnt_eq_zero hd hy h2)
  have e4 : ∀ y ∈ S, w y = w xb → lowEnt σ y xa = 0 := fun y hyS hy4 =>
    lowEnt_eq_zero_of_indecomposable (N := 3 * 5 ^ i) (j := 5 ^ i) hd hy (by omega) hq (by omega) (hch 3 (by norm_num)) fun δ h2 h3 => by
      have := hval δ (hS y hyS δ (.inr (.inr (.inr h2))))
      obtain ⟨n, hn⟩ := hlt h2; obtain ⟨n', hn'⟩ := hlt h3; omega
  have e5 : lowEnt σ xc xa = 0 :=
    lowEnt_eq_zero_of_indecomposable (N := 4 * 5 ^ i) (j := 5 ^ i) hd hy (by omega) hq (by omega) (hch 4 (by norm_num)) fun δ h2 h3 => by
      have h6 := hS xc hc δ (.inr (.inr (.inr h2)))
      have := hval δ h6
      obtain ⟨n, hn⟩ := hlt h2; obtain ⟨n', hn'⟩ := hlt h3
      by_cases h7 : w δ = w xb
      · exact absurd (e4 δ h6 h7) h3
      · omega
  have e6 := ent_mul_lowEnt_eq_zero hd hx hy (β' := xc) (δ₀ := xd) htop e5 fun δ h2 h3 _ => hud δ (hS xc hc δ (.inr (.inl h3))) h2
  rcases mul_eq_zero.1 e6 with h | h
  · rw [h, zero_mul] at e2; exact h1 (by linear_combination -e2 - h5)
  · rw [h, mul_zero] at e3; exact h1 (by linear_combination 2 * e3 + h5)

end Seven

end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
