/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import Mathlib.Algebra.Lie.Classical
import ReductiveReps.SL2.Family

/-!
# Restricted modules for `sl₂`

Let `k` be a field of characteristic `p`. A restricted module for `sl₂` is given by three operators `e`, `h`, `f` with the usual relations and `e ^ p = f ^ p = 0`,
`h ^ p = h`.

* `SL2Restricted.IsTriple`, `SL2Restricted.IsRestricted p e h f`: these relations, for elements of any algebra;
* `Stab e f W`, `HasStableComplements e f`: submodules, semisimplicity;
* `IsRestricted.fam`, `IsRestricted.lev`: the divided powers of `e` and `f` satisfy the relations of `ReductiveReps.SL2.Family`;
* `IsRestricted.f_eq_zero_of_ss`: in a semisimple module `ker e ∩ im f = 0`, a case of `SL2Family.Lev.ker_inf_range`;
* `adE`, `adH`, `adF`: the triple conjugated by an element of `SL₂(k)`. Conjugate modules have the same submodules (`Stab.ad`);
* `IsGrading T P`: the operators `P n`, `n ∈ ℤ`, are the projections to the weight spaces of an action `T` of the group `kˣ`;
* `SLAct p ι V`: compatible actions of the group `SL_ι(k)` and of the restricted Lie algebra `sl_ι` on `V`, such that the diagonal one-parameter subgroups act with
  integral weights.
-/

namespace SL2Restricted

variable {k : Type*} [Field k]

/-- The relations of an `sl₂`-triple in an algebra. -/
structure IsTriple {A : Type*} [Ring A] [Algebra k A] (e h f : A) : Prop where
  h_e : h * e - e * h = (2 : k) • e
  h_f : h * f - f * h = -((2 : k) • f)
  e_f : e * f - f * e = h

/-- The relations of a restricted `sl₂`-triple in an algebra. -/
structure IsRestricted (p : ℕ) {A : Type*} [Ring A] [Algebra k A] (e h f : A) : Prop extends IsTriple (k := k) e h f where
  e_pow : e ^ p = 0
  f_pow : f ^ p = 0
  h_pow : h ^ p = h

section algebra
variable {p : ℕ} {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B] {e h f : A}

theorem IsTriple.map (H : IsTriple (k := k) e h f) (φ : A →ₐ[k] B) : IsTriple (k := k) (φ e) (φ h) (φ f) where
  h_e := by rw [← map_mul, ← map_mul, ← map_sub, H.h_e, map_smul]
  h_f := by rw [← map_mul, ← map_mul, ← map_sub, H.h_f, map_neg, map_smul]
  e_f := by rw [← map_mul, ← map_mul, ← map_sub, H.e_f]

theorem IsRestricted.map (H : IsRestricted (k := k) p e h f) (φ : A →ₐ[k] B) : IsRestricted (k := k) p (φ e) (φ h) (φ f) where
  toIsTriple := H.toIsTriple.map φ
  e_pow := by rw [← map_pow, H.e_pow, map_zero]
  f_pow := by rw [← map_pow, H.f_pow, map_zero]
  h_pow := by rw [← map_pow, H.h_pow]

/-- The triple `(f, -h, e)`. -/
theorem IsRestricted.symm (hp : Odd p) (H : IsRestricted (k := k) p e h f) : IsRestricted (k := k) p f (-h) e where
  h_e := by have := H.h_f; rw [neg_mul, mul_neg, ← neg_inj, ← this]; abel
  h_f := by have := H.h_e; rw [neg_mul, mul_neg, ← this]; abel
  e_f := by rw [← H.e_f]; abel
  e_pow := H.f_pow
  f_pow := H.e_pow
  h_pow := by rw [hp.neg_pow, H.h_pow]

end algebra

variable {V : Type*} [AddCommGroup V] [Module k V]

/-- Submodules. They are stable under `h = [e, f]` as well. -/
def Stab (e f : Module.End k V) (W : Submodule k V) : Prop := ∀ v ∈ W, e v ∈ W ∧ f v ∈ W

/-- Semisimplicity: submodules have complements. -/
def HasStableComplements (e f : Module.End k V) : Prop := ∀ W, Stab e f W → ∃ W', Stab e f W' ∧ IsCompl W W'

theorem Stab.symm {e f : Module.End k V} {W : Submodule k V} (h : Stab e f W) : Stab f e W := fun v hv => (h v hv).symm

theorem HasStableComplements.symm {e f : Module.End k V} (h : HasStableComplements e f) : HasStableComplements f e := fun W hW => by
  obtain ⟨W', h1, h2⟩ := h W hW.symm
  exact ⟨W', h1.symm, h2⟩

theorem Stab.pow_e {e f : Module.End k V} {W : Submodule k V} (h : Stab e f W) (n : ℕ) {v : V} (hv : v ∈ W) : (e ^ n) v ∈ W := by
  induction n with
  | zero => simpa using hv
  | succ n ih => rw [pow_succ', mul_apply_eq_comp]; exact (h _ ih).1

theorem Stab.pow_f {e f : Module.End k V} {W : Submodule k V} (h : Stab e f W) (n : ℕ) {v : V} (hv : v ∈ W) : (f ^ n) v ∈ W := h.symm.pow_e n hv

/-! ### Eigenvectors of `h` -/

namespace IsTriple

variable {e h f : Module.End k V} (H : IsTriple (k := k) e h f)
include H

theorem h_e_apply (v : V) : h (e v) = e (h v) + (2 : k) • e v := by
  have := LinearMap.congr_fun H.h_e v
  rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.smul_apply] at this
  rw [← this]; abel

theorem h_f_apply (v : V) : h (f v) = f (h v) - (2 : k) • f v := by
  have := LinearMap.congr_fun H.h_f v
  rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.neg_apply, LinearMap.smul_apply] at this
  rw [sub_eq_add_neg, ← this]; abel

theorem e_f_apply (v : V) : e (f v) = f (e v) + h v := by
  have := LinearMap.congr_fun H.e_f v
  rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp] at this
  rw [← this]; abel

theorem h_e_pow (n : ℕ) (v : V) : h ((e ^ n) v) = (e ^ n) (h v) + (2 * n : k) • (e ^ n) v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, H.h_e_apply, ih, map_add, map_smul]
    push_cast; module

theorem h_f_pow (n : ℕ) (v : V) : h ((f ^ n) v) = (f ^ n) (h v) - (2 * n : k) • (f ^ n) v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, H.h_f_apply, ih, map_sub, map_smul]
    push_cast; module

theorem f_e_pow (n : ℕ) (v : V) :
    f ((e ^ (n + 1)) v) = (e ^ (n + 1)) (f v) - (n + 1 : k) • (e ^ n) (h v) - ((n + 1) * n : k) • (e ^ n) v := by
  induction n with
  | zero => simp [H.e_f_apply]
  | succ n ih =>
    have h1 : f ((e ^ (n + 1 + 1)) v) = e (f ((e ^ (n + 1)) v)) - h ((e ^ (n + 1)) v) := by
      rw [pow_succ', mul_apply_eq_comp, H.e_f_apply]; abel
    have h2 : ∀ w, e ((e ^ n) w) = (e ^ (n + 1)) w := fun w => by rw [pow_succ', mul_apply_eq_comp]
    have h3 : e ((e ^ (n + 1)) (f v)) = (e ^ (n + 1 + 1)) (f v) := by rw [pow_succ' _ (n + 1), mul_apply_eq_comp]
    rw [h1, ih, H.h_e_pow, map_sub, map_sub, map_smul, map_smul, h2, h2, h3]
    push_cast; module

theorem e_f_pow (n : ℕ) (v : V) :
    e ((f ^ (n + 1)) v) = (f ^ (n + 1)) (e v) + (n + 1 : k) • (f ^ n) (h v) - ((n + 1) * n : k) • (f ^ n) v := by
  induction n with
  | zero => simp [H.e_f_apply]
  | succ n ih =>
    have h1 : e ((f ^ (n + 1 + 1)) v) = f (e ((f ^ (n + 1)) v)) + h ((f ^ (n + 1)) v) := by
      rw [pow_succ', mul_apply_eq_comp, H.e_f_apply]
    have h2 : ∀ w, f ((f ^ n) w) = (f ^ (n + 1)) w := fun w => by rw [pow_succ', mul_apply_eq_comp]
    have h3 : f ((f ^ (n + 1)) (e v)) = (f ^ (n + 1 + 1)) (e v) := by rw [pow_succ' _ (n + 1), mul_apply_eq_comp]
    rw [h1, ih, H.h_f_pow, map_sub, map_add, map_smul, map_smul, h2, h2, h3]
    push_cast; module

end IsTriple

namespace IsRestricted

variable {p : ℕ} {e h f : Module.End k V}

/-! ### The divided powers -/

open SL2Family

/-- The divided powers of `e` and `f`. -/
noncomputable def fam (p : ℕ) (e f : Module.End k V) : OperatorFamily k V where
  X n := if n < p then ((n.factorial : k)⁻¹) • e ^ n else 0
  Y n := if n < p then ((n.factorial : k)⁻¹) • f ^ n else 0

theorem fact_ne_zero (k : Type*) [Field k] {p : ℕ} [CharP k p] (hp : p.Prime) {n : ℕ} (hn : n < p) : (n.factorial : k) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff k p, Nat.Prime.dvd_factorial hp]; omega

theorem div_mul_div (hp : p.Prime) [CharP k p] {T : Module.End k V} (hT : T ^ p = 0) (a b : ℕ) (v : V) :
    (if a < p then ((a.factorial : k)⁻¹) • T ^ a else 0) ((if b < p then ((b.factorial : k)⁻¹) • T ^ b else 0) v) =
      ((a + b).choose a : k) • (if a + b < p then (((a + b).factorial : k)⁻¹) • T ^ (a + b) else 0) v := by
  by_cases h : a + b < p
  · rw [ite_eq_left h, ite_eq_left (by omega : a < p), ite_eq_left (by omega : b < p)]
    simp only [LinearMap.smul_apply, map_smul, smul_smul]
    rw [← mul_apply_eq_comp, ← pow_add]
    congr 1
    have h1 := fact_ne_zero k hp h
    have h2 := fact_ne_zero k hp (by omega : a < p)
    have h3 := fact_ne_zero k hp (by omega : b < p)
    have h4 : ((a + b).choose a : k) * a.factorial * b.factorial = (a + b).factorial := by
      rw [Nat.choose_symm_add]; exact_mod_cast congrArg (Nat.cast : ℕ → k) (Nat.add_choose_mul_factorial_mul_factorial a b)
    field_simp
    linear_combination -h4
  · rw [ite_eq_right h, LinearMap.zero_apply, smul_zero]
    split_ifs
    · simp only [LinearMap.smul_apply, map_smul]
      rw [← mul_apply_eq_comp, ← pow_add, ← Nat.sub_add_cancel (not_lt.1 h), pow_add, hT, mul_zero]; simp
    all_goals simp

theorem fam_X {n : ℕ} (hn : n < p) (v : V) : (fam p e f).X n v = ((n.factorial : k)⁻¹) • (e ^ n) v := by simp [fam, hn]
theorem fam_Y {n : ℕ} (hn : n < p) (v : V) : (fam p e f).Y n v = ((n.factorial : k)⁻¹) • (f ^ n) v := by simp [fam, hn]
theorem fam_X_one (hp : p.Prime) (v : V) : (fam p e f).X 1 v = e v := by rw [fam_X hp.one_lt]; simp
theorem fam_Y_one (hp : p.Prime) (v : V) : (fam p e f).Y 1 v = f v := by rw [fam_Y hp.one_lt]; simp

variable (H : IsRestricted (k := k) p e h f) [CharP k p] (hp : p.Prime)
include H hp

omit [CharP k p] in
theorem fam_h : (fam p e f).h = h := by
  ext v; rw [OperatorFamily.h_apply, fam_X_one hp, fam_Y_one hp, fam_Y_one hp, fam_X_one hp, H.e_f_apply]; abel

theorem lev : Lev p (p * 1) (fam p e f) where
  X_zero v := by rw [fam_X hp.pos]; simp
  Y_zero v := by rw [fam_Y hp.pos]; simp
  X_mul := div_mul_div hp H.e_pow
  Y_mul := div_mul_div hp H.f_pow
  le := by omega
  h_X n v := by
    rw [H.fam_h hp]
    by_cases hn : n < p
    · rw [fam_X hn, fam_X hn, map_smul, H.h_e_pow]; module
    · simp [fam, hn]
  h_Y n v := by
    rw [H.fam_h hp]
    by_cases hn : n < p
    · rw [fam_Y hn, fam_Y hn, map_smul, H.h_f_pow]; module
    · simp [fam, hn]
  relX n hn v := by
    rw [mul_one] at hn
    have h1 := fact_ne_zero k hp hn
    have h2 := fact_ne_zero k hp (by omega : n < p)
    rw [H.fam_h hp, fam_Y_one hp, fam_Y_one hp, fam_X hn, fam_X hn, fam_X (by omega), map_smul, map_smul, H.h_e_pow, H.f_e_pow]
    rw [Nat.factorial_succ] at h1 ⊢
    push_cast at h1 ⊢
    have h3 : (n + 1 : k) ≠ 0 := left_ne_zero_of_mul h1
    match_scalars <;> field_simp <;> ring
  relY n hn v := by
    rw [mul_one] at hn
    have h1 := fact_ne_zero k hp hn
    have h2 := fact_ne_zero k hp (by omega : n < p)
    rw [H.fam_h hp, fam_X_one hp, fam_X_one hp, fam_Y hn, fam_Y hn, fam_Y (by omega), fam_Y (by omega), map_smul, H.e_f_pow]
    rw [Nat.factorial_succ] at h1 ⊢
    push_cast at h1 ⊢
    have h3 : (n + 1 : k) ≠ 0 := left_ne_zero_of_mul h1
    match_scalars <;> field_simp
  h_pow v := by rw [H.fam_h hp, H.h_pow]

omit H hp [CharP k p] in
theorem stab_fam {W : Submodule k V} (hW : Stab e f W) (q : ℕ) : (fam p e f).Stab q W := fun n _ v hv => by
  by_cases hn : n < p
  · rw [fam_X hn, fam_Y hn]; exact ⟨W.smul_mem _ (hW.pow_e n hv), W.smul_mem _ (hW.pow_f n hv)⟩
  · simp [fam, hn]

omit H [CharP k p] in
theorem stab_of_fam {W : Submodule k V} (hW : (fam p e f).Stab (p * 1) W) : Stab e f W := fun v hv => by
  have := hW 1 (by have := hp.one_lt; omega) v hv
  rwa [fam_X_one hp, fam_Y_one hp] at this

omit H [CharP k p] in
theorem ss_fam : (fam p e f).HasStableComplements (p * 1) ↔ HasStableComplements e f := by
  refine ⟨fun hs W hW => ?_, fun hs W hW => ?_⟩
  · obtain ⟨W', h1, h2⟩ := hs W (stab_fam hW _)
    exact ⟨W', stab_of_fam hp h1, h2⟩
  · obtain ⟨W', h1, h2⟩ := hs W (stab_of_fam hp hW)
    exact ⟨W', stab_fam h1 _, h2⟩

/-! ### Semisimple modules -/

/-- In a semisimple module `ker e ∩ im f = 0`. -/
theorem f_eq_zero_of_ss (hs : HasStableComplements e f) {x : V} (hx : e (f x) = 0) : f x = 0 := by
  have := (H.lev hp).ker_inf_range hp ((ss_fam hp).2 hs) x (by rwa [fam_X_one hp, fam_Y_one hp])
  rwa [fam_Y_one hp] at this

end IsRestricted

/-! ### The adjoint action of `SL₂` on triples -/

section ad
variable {A : Type*} [Ring A] [Algebra k A]

open Matrix

/-- The image of `g e g⁻¹`, for a triple `(e, h, f)`. -/
def adE (g : SpecialLinearGroup (Fin 2) k) (e h f : A) : A := (g 0 0 ^ 2) • e - (g 0 0 * g 1 0) • h - (g 1 0 ^ 2) • f

/-- The image of `g h g⁻¹`, for a triple `(e, h, f)`. -/
def adH (g : SpecialLinearGroup (Fin 2) k) (e h f : A) : A := (-(2 * g 0 0 * g 0 1)) • e + (g 0 0 * g 1 1 + g 0 1 * g 1 0) • h + (2 * g 1 0 * g 1 1) • f

/-- The image of `g f g⁻¹`, for a triple `(e, h, f)`. -/
def adF (g : SpecialLinearGroup (Fin 2) k) (e h f : A) : A := (-(g 0 1 ^ 2)) • e + (g 0 1 * g 1 1) • h + (g 1 1 ^ 2) • f

/-- The formulas for `adE`, `adH`, `adF` are the conjugation of `2 × 2` matrices. -/
theorem ad_matrix (g : SpecialLinearGroup (Fin 2) k) :
    adE g (A := Matrix (Fin 2) (Fin 2) k) !![0, 1; 0, 0] !![1, 0; 0, -1] !![0, 0; 1, 0] = g.1 * !![0, 1; 0, 0] * (g⁻¹).1 ∧
    adH g (A := Matrix (Fin 2) (Fin 2) k) !![0, 1; 0, 0] !![1, 0; 0, -1] !![0, 0; 1, 0] = g.1 * !![1, 0; 0, -1] * (g⁻¹).1 ∧
    adF g (A := Matrix (Fin 2) (Fin 2) k) !![0, 1; 0, 0] !![1, 0; 0, -1] !![0, 0; 1, 0] = g.1 * !![0, 0; 1, 0] * (g⁻¹).1 := by
  have h1 : (g⁻¹).1 = !![g 1 1, -g 0 1; -g 1 0, g 0 0] := (Matrix.SpecialLinearGroup.coe_inv g).trans (adjugate_fin_two g.1)
  rw [h1]
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [adE, adH, adF, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end ad

theorem Stab.ad {e h f : Module.End k V} (H : IsTriple (k := k) e h f) {W : Submodule k V} (hW : Stab e f W) (g : Matrix.SpecialLinearGroup (Fin 2) k) :
    Stab (adE g e h f) (adF g e h f) W := fun v hv => by
  have hh : h v ∈ W := by
    have : h v = e (f v) - f (e v) := by rw [H.e_f_apply]; abel
    rw [this]; exact sub_mem (hW _ (hW v hv).2).1 (hW _ (hW v hv).1).2
  constructor
  · exact sub_mem (sub_mem (W.smul_mem _ (hW v hv).1) (W.smul_mem _ hh)) (W.smul_mem _ (hW v hv).2)
  · exact add_mem (add_mem (W.smul_mem _ (hW v hv).1) (W.smul_mem _ hh)) (W.smul_mem _ (hW v hv).2)

section classification

variable {p : ℕ} {e h f : Module.End k V}

namespace IsRestricted

/-- The upper unitriangular matrix. -/
def upper (t : k) : Matrix.SpecialLinearGroup (Fin 2) k := ⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two]⟩

theorem ad_upper (t : k) (e h f : Module.End k V) :
    adE (upper t) e h f = e ∧ adH (upper t) e h f = h - (2 * t) • e ∧ adF (upper t) e h f = f + t • h - t ^ 2 • e := by
  have h1 : upper t 0 0 = 1 := rfl
  have h2 : upper t 0 1 = t := rfl
  have h3 : upper t 1 0 = 0 := rfl
  have h4 : upper t 1 1 = 1 := rfl
  simp only [adE, adH, adF, h1, h2, h3, h4]
  refine ⟨?_, ?_, ?_⟩ <;> module

end IsRestricted

end classification

/-! ### Gradings -/

/-- The operators `P n` are the projections to the weight spaces of `T`. -/
structure IsGrading (T : kˣ → Module.End k V) (P : ℤ → Module.End k V) : Prop where
  finite : ∃ S : Finset ℤ, (∀ n ∉ S, P n = 0) ∧ ∑ n ∈ S, P n = 1
  act : ∀ t n, T t * P n = ((t ^ n : kˣ) : k) • P n
  act' : ∀ t n, P n * T t = ((t ^ n : kˣ) : k) • P n

theorem exists_unit_zpow_ne (k : Type*) [Field k] [Infinite k] {a b : ℤ} (h : a ≠ b) : ∃ t : kˣ, ((t ^ a : kˣ) : k) ≠ ((t ^ b : kˣ) : k) := by
  by_contra! hc
  have h1 : ∀ t : kˣ, t ^ (a - b).natAbs = 1 := fun t => by
    have h2 : t ^ (a - b) = 1 := by rw [zpow_sub, Units.ext (hc t), mul_inv_cancel]
    rcases Int.natAbs_eq (a - b) with h3 | h3
    · rw [h3] at h2; exact_mod_cast h2
    · rw [h3, zpow_neg, inv_eq_one] at h2; exact_mod_cast h2
  have hn : 0 < (a - b).natAbs := Int.natAbs_pos.2 (sub_ne_zero.2 h)
  classical
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (insert 0 (Polynomial.nthRoots (a - b).natAbs (1 : k)).toFinset)
  rw [Finset.mem_insert, not_or, Multiset.mem_toFinset, Polynomial.mem_nthRoots hn] at hc
  exact hc.2 (by simpa using congrArg Units.val (h1 (Units.mk0 c hc.1)))

section commute

open IsRestricted

variable {W U : Type*} [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U] {p : ℕ}

/-- The relations hold on a submodule. -/
theorem IsRestricted.of_injective {e h f : Module.End k V} (H : IsRestricted (k := k) p e h f) {e' h' f' : Module.End k W} (j : W →ₗ[k] V)
    (hj : Function.Injective j) (h1 : ∀ w, j (e' w) = e (j w)) (h2 : ∀ w, j (h' w) = h (j w)) (h3 : ∀ w, j (f' w) = f (j w)) :
    IsRestricted (k := k) p e' h' f' := by
  have hpow : ∀ {x : Module.End k V} {x' : Module.End k W}, (∀ w, j (x' w) = x (j w)) → ∀ n w, j ((x' ^ n) w) = (x ^ n) (j w) := fun {x x'} hx n => by
    induction n with
    | zero => intro w; simp
    | succ n ih => intro w; rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih, hx]
  refine { h_e := ?_, h_f := ?_, e_f := ?_, e_pow := ?_, f_pow := ?_, h_pow := ?_ } <;> refine LinearMap.ext fun w => hj ?_
  · have := LinearMap.congr_fun H.h_e (j w)
    simpa [h1, h2, h3, mul_apply_eq_comp] using this
  · have := LinearMap.congr_fun H.h_f (j w)
    simpa [h1, h2, h3, mul_apply_eq_comp] using this
  · have := LinearMap.congr_fun H.e_f (j w)
    simpa [h1, h2, h3, mul_apply_eq_comp] using this
  · rw [hpow h1, H.e_pow]; simp
  · rw [hpow h3, H.f_pow]; simp
  · rw [hpow h2, H.h_pow, h2]

end commute

/-! ### Compatible actions of `SL_n(k)` and `sl_n` -/

section Compatible

open LieAlgebra.SpecialLinear Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type*} [Field k] {p : ℕ}

theorem prod_zpow {ι G : Type*} [CommGroup G] (s : Finset ι) (r : ι → ℤ) (t : G) : ∏ i ∈ s, t ^ r i = t ^ ∑ i ∈ s, r i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, _root_.zpow_add, ih]

/-- The diagonal matrix with entries `t ^ r i`, where `∑ r i = 0`. -/
def diagSL {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι → ℤ) (hr : ∑ i, r i = 0) (t : kˣ) : SpecialLinearGroup ι k :=
  ⟨diagonal fun i => ((t ^ r i : kˣ) : k), by
    rw [det_diagonal, ← Units.coe_prod, prod_zpow, hr, zpow_zero, Units.val_one]⟩

/-- Conjugation by an invertible matrix `M` with inverse `M'`. -/
def conjSL {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (M : Matrix ι ι' k) (M' : Matrix ι' ι k) (h : M * M' = 1) (h' : M' * M = 1) :
    SpecialLinearGroup ι' k →* SpecialLinearGroup ι k where
  toFun g := ⟨M * g.1 * M', by rw [det_conj_of_mul_eq_one h h', g.2]⟩
  map_one' := Subtype.ext (by change M * 1 * M' = 1; rw [Matrix.mul_one, h])
  map_mul' a b := Subtype.ext (by
    change M * (a.1 * b.1) * M' = M * a.1 * M' * (M * b.1 * M')
    rw [show M * a.1 * M' * (M * b.1 * M') = M * a.1 * (M' * M) * b.1 * M' by simp only [Matrix.mul_assoc], h', Matrix.mul_one]
    simp only [Matrix.mul_assoc])

/-- Compatible actions of `SL_ι(k)` and `sl_ι` on `V`. -/
structure SLAct (p : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] (V : Type*) [AddCommGroup V] [Module k V] where
  /-- The action of the group. -/
  G : SpecialLinearGroup ι k →* Module.End k V
  /-- The action of the Lie algebra. -/
  L : sl ι k →ₗ⁅k⁆ Module.End k V
  conj : ∀ (g : SpecialLinearGroup ι k) (x y : sl ι k), y.1 * g.1 = g.1 * x.1 → L y * G g = G g * L x
  pow : ∀ x y : sl ι k, y.1 = x.1 ^ p → L x ^ p = L y
  grading_conj : ∀ (r : ι → ℤ) (hr : ∑ i, r i = 0) (M M' : Matrix ι ι k) (h : M * M' = 1) (h' : M' * M = 1),
    ∃ P, IsGrading (fun t => G (conjSL M M' h h' (diagSL r hr t))) P

namespace SLAct

section general
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Type*} [AddCommGroup V] [Module k V] (S : SLAct (k := k) p ι V)

/-- Restricted triples in `sl_ι` act as restricted triples. -/
theorem isRestricted {e h f : sl ι k} (H : IsRestricted (k := k) p e.1 h.1 f.1) : IsRestricted (k := k) p (S.L e) (S.L h) (S.L f) where
  h_e := by
    rw [← Ring.lie_def, ← LieHom.map_lie, ← map_smul]; exact congrArg _ (Subtype.ext H.h_e)
  h_f := by
    rw [← Ring.lie_def, ← LieHom.map_lie, ← map_smul, ← map_neg]; exact congrArg _ (Subtype.ext H.h_f)
  e_f := by
    rw [← Ring.lie_def, ← LieHom.map_lie]; exact congrArg _ (Subtype.ext H.e_f)
  e_pow := by rw [S.pow e 0 (by rw [H.e_pow]; rfl), map_zero]
  f_pow := by rw [S.pow f 0 (by rw [H.f_pow]; rfl), map_zero]
  h_pow := S.pow h h H.h_pow.symm

end general

end SLAct

end Compatible

end SL2Restricted
