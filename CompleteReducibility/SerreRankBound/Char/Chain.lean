/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.Support.Parabolic

/-!
# Chains of weights in a module for `SL₂` with the composition factor `(L(p - 2) ⊗ L(1)^[1])^[i]`

Let `σ` be a rational representation of `SL₂(k)` on `k^ι` for which the diagonal torus acts diagonally, with the weights `w β`, `β ∈ ι`. The matrix `x(1)` is unipotent; let
`ent σ β' β` be its entries. Its part of weight `2 n` is the operator `op σ w n`, and `σ(x(t)) = ∑ tⁿ op n`: these operators are the divided powers `E^(n)` of the hyperalgebra.

* `op_op`: `op a ∘ op b = binom(a + b, b) • op (a + b)`.
* `exists_top`: if `(L(p - 2) ⊗ L(1)^[1])^[i]` is a composition factor then `op (2 (p - 1) pⁱ)` does not kill the weight space of weight `-2 (p - 1) pⁱ`.
* `exists_chain`: **in this case, and for `a + b = p - 2`, there is a chain of `p` elements of `ι` such that the entries of `x(1)` for all steps are nonzero and the weights grow by `2 pⁱ` in
  the first `a` steps, by `2 pⁱ⁺¹` in the next step, and by `2 pⁱ` in the last `b` steps.** This holds since `E^(2 (p - 1) q)` is a nonzero multiple of `(E^(q))^b E^(pq) (E^(q))^a`, `q = pⁱ`.
-/

open Matrix Polynomial SL2Poly SL2Restricted SL2Restricted.IsRestricted SL2Ext Module.End

universe u

set_option linter.unusedSectionVars false

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1

open LeviProjection

section Choose

theorem choose_pow_mul {p : ℕ} [Fact p.Prime] (i m n : ℕ) : (p ^ i * m).choose (p ^ i * n) ≡ m.choose n [MOD p] := by
  induction i with
  | zero => rw [pow_zero, one_mul, one_mul]
  | succ i ih =>
    have hp : 0 < p := (Fact.out : p.Prime).pos
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := p ^ (i + 1) * m) (k := p ^ (i + 1) * n) (p := p)
    have e : ∀ m, p ^ (i + 1) * m = p * (p ^ i * m) := fun m => by rw [pow_succ]; ring
    rw [e, e, Nat.mul_mod_right, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hp, Nat.mul_div_cancel_left _ hp, Nat.choose_self, one_mul] at h
    rw [e, e]; exact h.trans ih

end Choose

variable {k : Type u} [Field k] [IsAlgClosed k] {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : SpecialLinearGroup (Fin 2) k →* Module.End k (ι → k)} {w : ι → ℤ}

/-- The diagonal torus acts by the weights `w`. -/
def Diag (σ : SpecialLinearGroup (Fin 2) k →* Module.End k (ι → k)) (w : ι → ℤ) : Prop := ∀ (t : kˣ) z β, σ (tor t) z β = ((t ^ w β : kˣ) : k) * z β

/-- The entries of the matrix of `x(1)`. -/
def ent (σ : SpecialLinearGroup (Fin 2) k →* Module.End k (ι → k)) (β' β : ι) : k := σ (upper 1) (Pi.single β 1) β'

/-- A step of weight `2 n` between two elements of `ι`, with a nonzero entry of `x(1)`. -/
def Arr (σ : SpecialLinearGroup (Fin 2) k →* Module.End k (ι → k)) (w : ι → ℤ) (n : ℕ) (β β' : ι) : Prop := w β' = w β + 2 * n ∧ ent σ β' β ≠ 0

/-- The part of weight `2 n` of `x(1)`. -/
noncomputable def op (σ : SpecialLinearGroup (Fin 2) k →* Module.End k (ι → k)) (w : ι → ℤ) (n : ℕ) : Module.End k (ι → k) :=
  Matrix.mulVecLin (Matrix.of fun β' β => if w β' = w β + 2 * n then ent σ β' β else 0)

theorem op_apply (n : ℕ) (z : ι → k) (β' : ι) : op σ w n z β' = ∑ β, (if w β' = w β + 2 * n then ent σ β' β else 0) * z β := rfl

theorem apply_eq_sum (T : Module.End k (ι → k)) (z : ι → k) (β' : ι) : T z β' = ∑ β, T (Pi.single β 1) β' * z β := by
  conv_lhs => rw [show z = ∑ β, z β • (Pi.single β (1 : k) : ι → k) from by
    funext x; simp [Finset.sum_apply, Pi.single_apply]]
  rw [map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun β _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- The coefficients of a homogeneous polynomial. -/
theorem coeff_of_homog {q : k[X]} {m ε : ℤ} (h : ∀ (r : kˣ) (t : k), q.eval (((r ^ (2 * ε) : kˣ) : k) * t) = ((r ^ m : kˣ) : k) * q.eval t) {j : ℕ} (hj : q.coeff j ≠ 0) :
    m = 2 * ε * j := by
  have : Infinite k := IsAlgClosed.instInfinite
  by_contra hne
  obtain ⟨r, hr⟩ := exists_unit_zpow_ne k hne
  have h1 : q.comp (C ((r ^ (2 * ε) : kˣ) : k) * X) = C ((r ^ m : kˣ) : k) * q := Polynomial.funext fun t => by
    rw [eval_comp, eval_mul, eval_C, eval_X, eval_mul, eval_C, h]
  have h2 := congrArg (fun q => q.coeff j) h1
  simp only [comp_C_mul_X_coeff, coeff_C_mul] at h2
  rw [mul_comm] at h2
  have h3 := mul_right_cancel₀ hj h2
  refine hr ?_
  rw [← h3, _root_.zpow_mul (r) (2 * ε) j, zpow_natCast, Units.val_pow_eq_pow_val]

variable {D : ℕ}

theorem homog_upper (hd : Diag σ w) (β' β : ι) (r : kˣ) (t : k) : σ (upper (((r ^ (2 * 1 : ℤ) : kˣ) : k) * t)) (Pi.single β 1) β' =
    ((r ^ (w β' - w β) : kˣ) : k) * σ (upper t) (Pi.single β 1) β' := by
  have h1 := congrFun (LinearMap.congr_fun (tor_upper σ r t) (Pi.single β 1)) β'
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hd] at h1
  have h2 : σ (tor r) (Pi.single β 1) = ((r ^ w β : kˣ) : k) • (Pi.single β 1 : ι → k) := funext fun x => by
    rw [hd, Pi.smul_apply, smul_eq_mul]
    by_cases hx : x = β
    · rw [hx]
    · rw [Pi.single_eq_of_ne hx, mul_zero, mul_zero]
  rw [h2, map_smul, Pi.smul_apply, smul_eq_mul] at h1
  rw [_root_.zpow_sub, Units.val_mul, mul_comm ((r ^ w β' : kˣ) : k), mul_assoc, h1, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

theorem homog_lower (hd : Diag σ w) (β' β : ι) (r : kˣ) (t : k) : σ (lower (((r ^ (2 * -1 : ℤ) : kˣ) : k) * t)) (Pi.single β 1) β' =
    ((r ^ (w β' - w β) : kˣ) : k) * σ (lower t) (Pi.single β 1) β' := by
  have h1 := congrFun (LinearMap.congr_fun (tor_lower σ r t) (Pi.single β 1)) β'
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hd] at h1
  have h2 : σ (tor r) (Pi.single β 1) = ((r ^ w β : kˣ) : k) • (Pi.single β 1 : ι → k) := funext fun x => by
    rw [hd, Pi.smul_apply, smul_eq_mul]
    by_cases hx : x = β
    · rw [hx]
    · rw [Pi.single_eq_of_ne hx, mul_zero, mul_zero]
  rw [h2, map_smul, Pi.smul_apply, smul_eq_mul] at h1
  rw [_root_.zpow_sub, Units.val_mul, mul_comm ((r ^ w β' : kˣ) : k), mul_assoc, h1, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

/-- The entries of `x(t)` are monomials. -/
theorem upper_entry (hd : Diag σ w) (hx : PolyLE D fun t => σ (upper t)) (β' β : ι) :
    (∀ n : ℕ, w β' = w β + 2 * n → ∀ t, σ (upper t) (Pi.single β 1) β' = ent σ β' β * t ^ n) ∧
      ((∀ n : ℕ, w β' ≠ w β + 2 * n) → ∀ t, σ (upper t) (Pi.single β 1) β' = 0) := by
  obtain ⟨q, -, hq⟩ := hx (LinearMap.proj β') (Pi.single β 1)
  change ∀ t, σ (upper t) (Pi.single β 1) β' = q.eval t at hq
  have h1 : ∀ {j}, q.coeff j ≠ 0 → w β' = w β + 2 * j := fun {j} hj => by
    have := coeff_of_homog (q := q) (m := w β' - w β) (ε := 1) (fun r t => by rw [← hq, ← hq, homog_upper hd]) hj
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
    have h3 : ent σ β' β = q.coeff n := by
      rw [ent, hq]; conv_lhs => rw [h2]
      simp
    rw [hq, h3]; conv_lhs => rw [h2]
    simp
  · intro hn t
    have h2 : q = 0 := by
      ext j; rw [coeff_zero]; by_contra h0; exact hn j (h1 h0)
    rw [hq, h2, eval_zero]

theorem ent_eq_zero (hd : Diag σ w) (hx : PolyLE D fun t => σ (upper t)) {β' β : ι} (h : ∀ n : ℕ, w β' ≠ w β + 2 * n) : ent σ β' β = 0 :=
  (upper_entry hd hx β' β).2 h 1

/-- The matrix of `y(t)` is `1` on every weight space. -/
theorem lower_entry (hd : Diag σ w) (hy : PolyLE D fun t => σ (lower t)) {β' β : ι} (h : w β' = w β) (t : k) :
    σ (lower t) (Pi.single β 1) β' = (Pi.single β 1 : ι → k) β' := by
  obtain ⟨q, -, hq⟩ := hy (LinearMap.proj β') (Pi.single β 1)
  change ∀ t, σ (lower t) (Pi.single β 1) β' = q.eval t at hq
  have h1 : ∀ j, j ≠ 0 → q.coeff j = 0 := fun j hj => by
    by_contra h0
    have := coeff_of_homog (q := q) (m := w β' - w β) (ε := -1) (fun r t => by rw [← hq, ← hq, homog_lower hd]) h0
    omega
  have h2 : q = C (q.coeff 0) := by
    ext j
    rw [coeff_C]
    split_ifs with h
    · rw [h]
    · exact h1 j h
  have h3 := hq 0
  rw [lower_zero, map_one] at h3
  rw [hq, show (Pi.single β 1 : ι → k) β' = q.eval 0 from h3, h2, eval_C, eval_C]

/-- The operators are divided powers. -/
theorem op_op (hd : Diag σ w) (hx : PolyLE D fun t => σ (upper t)) (a b : ℕ) (z : ι → k) : op σ w a (op σ w b z) = ((a + b).choose b : k) • op σ w (a + b) z := by
  have : Infinite k := IsAlgClosed.instInfinite
  have key : ∀ β' β, ∑ δ, (if w β' = w δ + 2 * a then ent σ β' δ else 0) * (if w δ = w β + 2 * b then ent σ δ β else 0) =
      ((a + b).choose b : k) * if w β' = w β + 2 * (a + b : ℕ) then ent σ β' β else 0 := fun β' β => by
    split_ifs with h
    · let e : ι → ℕ := fun δ => ((w δ - w β) / 2).toNat
      have h1 : (1 + X : k[X]) ^ (a + b) * C (ent σ β' β) = ∑ δ, C (ent σ β' δ * ent σ δ β) * X ^ e δ := Polynomial.funext fun t => by
        have h2 := (upper_entry hd hx β' β).1 (a + b) h (1 + t)
        rw [upper_add, map_mul, mul_apply_eq_comp, apply_eq_sum] at h2
        rw [eval_mul, eval_pow, eval_add, eval_one, eval_X, eval_C, mul_comm, ← h2, eval_finsetSum]
        refine Finset.sum_congr rfl fun δ _ => ?_
        rw [eval_mul, eval_C, eval_pow, eval_X]
        change ent σ β' δ * _ = _
        by_cases h3 : ∃ n : ℕ, w δ = w β + 2 * n
        · obtain ⟨n, hn⟩ := h3
          rw [(upper_entry hd hx δ β).1 n hn, show e δ = n by simp only [e]; omega]; ring
        · push Not at h3
          rw [(upper_entry hd hx δ β).2 h3, ent_eq_zero hd hx h3]; ring
      have h2 := congrArg (fun q => q.coeff b) h1
      simp only [coeff_mul_C, finsetSum_coeff, coeff_C_mul_X_pow] at h2
      rw [coeff_one_add_X_pow] at h2
      rw [h2]
      refine Finset.sum_congr rfl fun δ _ => ?_
      by_cases h3 : ∃ n : ℕ, w δ = w β + 2 * n
      · obtain ⟨n, hn⟩ := h3
        have he : e δ = n := by simp only [e]; omega
        rw [he]
        by_cases hb : b = n
        · rw [ite_eq_left (show w β' = w δ + 2 * a by push_cast at h; omega), ite_eq_left (show w δ = w β + 2 * b by omega), ite_eq_left hb]
        · rw [ite_eq_right (show ¬ w δ = w β + 2 * b by omega), ite_eq_right hb, mul_zero]
      · push Not at h3
        rw [ite_eq_right (h3 b), ent_eq_zero hd hx h3]; simp
    · rw [mul_zero]
      refine Finset.sum_eq_zero fun δ _ => ?_
      by_cases h1 : w δ = w β + 2 * b
      · rw [ite_eq_right (show ¬ w β' = w δ + 2 * a by push_cast at h; omega), zero_mul]
      · rw [ite_eq_right h1, mul_zero]
  funext β'
  rw [Pi.smul_apply, op_apply, op_apply, smul_eq_mul, Finset.mul_sum]
  simp only [op_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [← mul_assoc, ← key, Finset.sum_mul]
  exact Finset.sum_congr rfl fun δ _ => by ring

theorem op_zero (hd : Diag σ w) (hx : PolyLE D fun t => σ (upper t)) (z : ι → k) : op σ w 0 z = z := by
  funext β'
  rw [op_apply, Finset.sum_eq_single β']
  · have h1 := (upper_entry hd hx β' β').1 0 (by simp) 0
    rw [upper_zero, map_one, pow_zero, mul_one] at h1
    rw [ite_eq_left (by simp), ← h1]; simp
  · intro β _ hne
    split_ifs with h
    · have h1 := (upper_entry hd hx β' β).1 0 h 0
      rw [upper_zero, map_one, pow_zero, mul_one] at h1
      rw [← h1]; simp [hne.symm]
    · rw [zero_mul]
  · simp

/-- An iterated relation. -/
def Reach (R : ι → ι → Prop) : ℕ → ι → ι → Prop
  | 0, β, β' => β = β'
  | j + 1, β, β' => ∃ δ, Reach R j β δ ∧ R δ β'

theorem exists_arr {n : ℕ} {z : ι → k} {β' : ι} (h : op σ w n z β' ≠ 0) : ∃ β, z β ≠ 0 ∧ Arr σ w n β β' := by
  rw [op_apply] at h
  obtain ⟨β, -, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨β, right_ne_zero_of_mul h1, ?_⟩
  have h2 := left_ne_zero_of_mul h1
  split_ifs at h2 with h3
  · exact ⟨h3, h2⟩
  · exact absurd rfl h2

theorem exists_reach {n : ℕ} (j : ℕ) : ∀ {z : ι → k} {β' : ι}, (op σ w n ^ j) z β' ≠ 0 → ∃ β, z β ≠ 0 ∧ Reach (Arr σ w n) j β β' := by
  induction j with
  | zero => intro z β' h; exact ⟨β', h, rfl⟩
  | succ j ih =>
    intro z β' h
    rw [pow_succ', mul_apply_eq_comp] at h
    obtain ⟨δ, h1, h2⟩ := exists_arr h
    obtain ⟨β, h3, h4⟩ := ih h1
    exact ⟨β, h3, δ, h4, h2⟩

section CharP
variable {p : ℕ} [Fact p.Prime] [CharP k p]

theorem op_pow (hd : Diag σ w) (hx : PolyLE D fun t => σ (upper t)) (i m : ℕ) (hm : m < p) (l : ℕ) (hl : l = 0 ∨ l = p) (z : ι → k) (j : ℕ) (hj : j + m < p) :
    ∃ x : k, x ≠ 0 ∧ (op σ w (p ^ i) ^ j) (op σ w (p ^ i * (m + l)) z) = x • op σ w (p ^ i * (j + m + l)) z := by
  induction j with
  | zero => exact ⟨1, one_ne_zero, by rw [pow_zero, one_smul, zero_add]; rfl⟩
  | succ j ih =>
    obtain ⟨x, hx0, h1⟩ := ih (by omega)
    refine ⟨x * ((p ^ i + p ^ i * (j + m + l)).choose (p ^ i * (j + m + l)) : k), mul_ne_zero hx0 ?_, ?_⟩
    · have e : p ^ i + p ^ i * (j + m + l) = p ^ i * (j + m + l + 1) := by ring
      rw [e, (CharP.natCast_eq_natCast k p).2 (choose_pow_mul i (j + m + l + 1) (j + m + l)), Nat.choose_succ_self_right, Ne, CharP.cast_eq_zero_iff k p]
      rintro ⟨c, hc⟩
      rcases hl with rfl | rfl
      · have : 0 < c := by rcases Nat.eq_zero_or_pos c with rfl | h
                           · omega
                           · exact h
        nlinarith
      · have : c < 2 := by by_contra hc'; have : l * 2 ≤ l * c := Nat.mul_le_mul_left _ (by omega)
                           omega
        have : 1 < c := by by_contra hc'; have : l * c ≤ l * 1 := Nat.mul_le_mul_left _ (by omega)
                           omega
        omega
    · rw [pow_succ', mul_apply_eq_comp, h1, map_smul, op_op hd hx, smul_smul]
      congr 2
      ring_nf

/-- The part of weight `4 (p - 1) pⁱ` of `x(1)` is a composite. -/
theorem op_factor (hd : Diag σ w) (hx : PolyLE D fun t => σ (upper t)) (i a b : ℕ) (hab : a + b + 2 = p) (z : ι → k) :
    ∃ x : k, x ≠ 0 ∧ (op σ w (p ^ i) ^ b) (op σ w (p ^ (i + 1)) ((op σ w (p ^ i) ^ a) z)) = x • op σ w (p ^ i * (2 * (p - 1))) z := by
  obtain ⟨x, hx0, h1⟩ := op_pow (k := k) hd hx i 0 (by omega) 0 (.inl rfl) z a (by omega)
  rw [show p ^ i * (0 + 0) = 0 by simp, op_zero hd hx] at h1
  obtain ⟨y, hy0, h2⟩ := op_pow (k := k) hd hx i a (by omega) p (.inr rfl) z b (by omega)
  have h3 : ((p ^ (i + 1) + p ^ i * a).choose (p ^ i * a) : k) = 1 := by
    have h4 : (p + a).choose a ≡ 1 [MOD p] := by
      have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := p + a) (k := a) (p := p)
      have hp : 0 < p := (Fact.out : p.Prime).pos
      rwa [Nat.add_mod_left, Nat.mod_eq_of_lt (show a < p by omega), Nat.choose_self, Nat.div_eq_of_lt (show a < p by omega), Nat.choose_zero_right, mul_one] at h
    rw [show p ^ (i + 1) + p ^ i * a = p ^ i * (p + a) by ring, (CharP.natCast_eq_natCast k p).2 ((choose_pow_mul i (p + a) a).trans h4), Nat.cast_one]
  refine ⟨x * y, mul_ne_zero hx0 hy0, ?_⟩
  rw [h1, map_smul, map_smul, show p ^ i * (a + 0 + 0) = p ^ i * a by ring, op_op hd hx, h3, one_smul, show p ^ (i + 1) + p ^ i * a = p ^ i * (a + p) by ring, h2, smul_smul,
    show b + a + p = 2 * (p - 1) by omega]

/-- **The highest vector of the composition factor** is reached from its lowest weight space. -/
theorem exists_top (hd : Diag σ w) (hy : PolyLE D fun t => σ (lower t)) {i : ℕ} (h : HasLink p i σ ⊤) :
    ∃ z : ι → k, (∀ β, z β ≠ 0 → w β = -(2 * (p - 1 : ℕ) * (p : ℤ) ^ i)) ∧ op σ w (p ^ i * (2 * (p - 1))) z ≠ 0 := by
  have : Infinite k := IsAlgClosed.instInfinite
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  obtain ⟨S, S', b, -, -, hS, -, hli, -, hb, -, htop⟩ := h
  let j₀ : Fin (p - 1) := ⟨p - 2, by omega⟩
  set v := b (.inl j₀) with hv
  set W : ℤ := 2 * (p - 1 : ℕ) * (p : ℤ) ^ i with hW
  have hvS : v ∉ S := fun h0 => hli.ne_zero (.inl j₀) ((Submodule.Quotient.mk_eq_zero _).2 h0)
  have hwt : ∀ t, σ (tor t) v = ((t ^ W : kˣ) : k) • v := fun t => by
    rw [hv, hb, hW]
    congr 3
    have : (((j₀ : Fin (p - 1)) : ℕ) : ℤ) + 1 = ((p - 1 : ℕ) : ℤ) := by simp only [j₀]; omega
    rw [this]
  have hfix : ∀ s, σ (upper s) v - v ∈ S := fun s => htop s j₀ (by simp only [j₀]; omega)
  have hsupp : ∀ (z : ι → k) (m : ℤ), (∀ t, σ (tor t) z = ((t ^ m : kˣ) : k) • z) → ∀ β, z β ≠ 0 → w β = m := fun z m hz β hβ => by
    by_contra hne
    obtain ⟨t, ht⟩ := exists_unit_zpow_ne k hne
    have h1 := congrFun (hz t) β
    rw [hd, Pi.smul_apply, smul_eq_mul] at h1
    exact ht (mul_right_cancel₀ hβ h1)
  -- the lowest vector
  let g : SpecialLinearGroup (Fin 2) k := (wy k)⁻¹
  let z := σ g v
  have hg1 : ∀ t : kˣ, tor t * g = g * tor t⁻¹ := fun t => by
    have := tor_wy (k := k) t⁻¹
    rw [inv_inv] at this
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← this, mul_assoc, mul_inv_cancel, mul_one]
  have hz : ∀ t, σ (tor t) z = ((t ^ (-W) : kˣ) : k) • z := fun t => by
    change σ (tor t) (σ g v) = _
    rw [← mul_apply_eq_comp, ← map_mul, hg1, map_mul, mul_apply_eq_comp, hwt, map_smul, _root_.inv_zpow, ← _root_.zpow_neg]
  refine ⟨z, fun β hβ => hsupp z _ hz β hβ, fun h0 => hvS ?_⟩
  -- the projection to the weight space of weight `W`
  let P : ℤ → Module.End k (ι → k) := fun n =>
    { toFun := fun z β => if w β = n then z β else 0
      map_add' := fun x y => funext fun β => by simp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun a x => funext fun β => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp }
  have hPd : ∀ n z β, P n z β = if w β = n then z β else 0 := fun _ _ _ => rfl
  have hP : IsGrading (fun t => σ (tor t)) P := by
    refine ⟨⟨Finset.univ.image w, fun n hn => LinearMap.ext fun z => funext fun β => ?_, LinearMap.ext fun z => funext fun β => ?_⟩, fun t n => LinearMap.ext fun z => funext fun β => ?_,
      fun t n => LinearMap.ext fun z => funext fun β => ?_⟩
    · rw [hPd, ite_eq_right fun h : w β = n => hn (h ▸ Finset.mem_image_of_mem w (Finset.mem_univ β))]; rfl
    · rw [LinearMap.sum_apply, Finset.sum_apply]
      simp only [hPd]
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_image_of_mem w (Finset.mem_univ β))]; rfl
    · rw [mul_apply_eq_comp, hd, LinearMap.smul_apply, Pi.smul_apply, hPd, smul_eq_mul]
      split_ifs with h
      · rw [h]
      · rw [mul_zero, mul_zero]
    · rw [mul_apply_eq_comp, hPd, LinearMap.smul_apply, Pi.smul_apply, hPd, hd, smul_eq_mul]
      split_ifs with h
      · rw [h]
      · rw [mul_zero]
  have hPS : ∀ x ∈ S, P W x ∈ S := fun x hx => by
    have h1 := (weight_lift hP (W := S) (fun t v hv => hS _ v hv) W (v₀ := x) fun t => S.sub_mem (hS _ x hx) (S.smul_mem _ hx)).1
    have := S.add_mem h1 hx
    rwa [sub_add_cancel] at this
  have hvw : ∀ β, w β ≠ W → v β = 0 := fun β hβ => by
    by_contra h1; exact hβ (hsupp v W hwt β h1)
  have hPl : ∀ s, P W (σ (lower s) v) = v := fun s => funext fun β' => by
    rw [hPd]
    split_ifs with h1
    · rw [apply_eq_sum]
      conv_rhs => rw [show v β' = ∑ β, (Pi.single β 1 : ι → k) β' * v β by simp [Pi.single_apply]]
      refine Finset.sum_congr rfl fun β _ => ?_
      by_cases h2 : w β = W
      · rw [lower_entry hd hy (h1.trans h2.symm)]
      · rw [hvw β h2, mul_zero, mul_zero]
    · exact (hvw β' h1).symm
  have hPu : P W (σ (upper 1) z) = 0 := funext fun β' => by
    rw [hPd]
    split_ifs with h1
    · refine Eq.trans ?_ (congrFun h0 β')
      rw [apply_eq_sum, op_apply]
      refine Finset.sum_congr rfl fun β _ => ?_
      by_cases h2 : z β = 0
      · rw [h2, mul_zero, mul_zero]
      · rw [ite_eq_left]
        · rfl
        · rw [h1, hsupp z _ hz β h2, hW]; push_cast; ring
    · rfl
  -- `x(1) y(-1) = y(1) n`, where `n` maps the lowest vector to the highest one
  have hlow : σ (lower (-1)) z - z ∈ S := by
    have h1 : lower (-1 : k) * g = g * upper 1 := by
      rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, mul_inv_eq_iff_eq_mul]
      apply ext_fin <;> simp only [mul_fin] <;> simp [lower, upper, wy]
    have h2 : σ (lower (-1)) z = σ g (σ (upper 1) v) := by
      change σ (lower (-1)) (σ g v) = _
      rw [← mul_apply_eq_comp, ← map_mul, h1, map_mul, mul_apply_eq_comp]
    rw [h2, ← map_sub]
    exact hS _ _ (hfix 1)
  have h3 : σ (upper 1) (σ (lower (-1)) z) = σ (lower 1) v := by
    change σ (upper 1) (σ (lower (-1)) (σ g v)) = _
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
    congr 2
    rw [mul_inv_eq_iff_eq_mul]
    apply ext_fin <;> simp only [mul_fin] <;> simp [lower, upper, wy]
  have h4 := hPS _ (hS (upper 1) _ hlow)
  rw [map_sub, h3, map_sub, hPl, hPu, sub_zero] at h4
  exact h4

/-- **A chain of weights.** -/
theorem exists_chain (hd : Diag σ w) (hx : PolyLE D fun t => σ (upper t)) (hy : PolyLE D fun t => σ (lower t)) {i : ℕ} (h : HasLink p i σ ⊤) {a b : ℕ} (hab : a + b + 2 = p) :
    ∃ β₀ β₁ β₂ β₃ : ι, w β₀ = -(2 * (p - 1 : ℕ) * (p : ℤ) ^ i) ∧ Reach (Arr σ w (p ^ i)) a β₀ β₁ ∧ Arr σ w (p ^ (i + 1)) β₁ β₂ ∧ Reach (Arr σ w (p ^ i)) b β₂ β₃ := by
  obtain ⟨z, hz, h1⟩ := exists_top hd hy h
  obtain ⟨x, hx0, h2⟩ := op_factor hd hx i a b hab z
  obtain ⟨β₃, h3⟩ : ∃ β, (op σ w (p ^ i) ^ b) (op σ w (p ^ (i + 1)) ((op σ w (p ^ i) ^ a) z)) β ≠ 0 := by
    by_contra! hc
    exact smul_ne_zero hx0 h1 (h2.symm.trans (funext hc))
  obtain ⟨β₂, h4, h5⟩ := exists_reach b h3
  obtain ⟨β₁, h6, h7⟩ := exists_arr h4
  obtain ⟨β₀, h8, h9⟩ := exists_reach a h6
  exact ⟨β₀, β₁, β₂, β₃, hz _ h8, h9, h7, h5⟩

end CharP

end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
