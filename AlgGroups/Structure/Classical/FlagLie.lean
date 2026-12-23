/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Classical.FlagUnipotent
import Mathlib.LinearAlgebra.QuadraticForm.Basis

/-!
# Level 1 of `Lie(U_λ)` for the flag cocharacter of `SO_{2n}`, `SO_{2n+1}`

Matrix-level statement (S6.2(c)).  For `ν = flagNuD n m` or `flagNuB n m`, a *level-1 matrix* is
`M` with `M a b = 0` unless `ν a - ν b = 1`; it has two blocks `A : U* → W`, `B : W → U`
(`M (u,w,x) = (0, Bw, Ax)`).  Let `lie1 ν q` be the space of level-1 matrices that are
`q`-skew: `b(v, M w) + b(M v, w) = 0` (this is the linearisation of `UEqs`:
`x(Bw) + b_W(w, Ax) = 0`, see `FlagUnipotent`).

* `lie_polarSkew`: every element of `Lie SO(q)` (`InLieOf (soIdeal q)`) is `q`-skew.
* `mem_lie_of_level1`, `soD_mem_lie1_iff`, `soB_mem_lie1_iff`: conversely every `q`-skew level-1
  matrix lies in `Lie SO(q)` (tangent of the curve `1 + tM + t²D`, `x(Dx) = -q(Mx)`).
* `eq_zero_of_ablk_zero`, `exists_level1_of_ablk`, `soDAblkEquiv`, `soBAblkEquiv`: projection to
  the `A`-block (rows `W`, columns `U*`) is a linear isomorphism `V_1 ≅ Matrix W U*`
  (`B` determined by `A`: `x(Bw) = -b_W(w, Ax)`; every `A` occurs).
* `ablk_conj`, `conj_mem_lie1`, `soD_levi_equivariant`, `soB_levi_equivariant`: Levi equivariance,
  `A(g M g⁻¹) = g_W A(M) (g⁻¹)_{U*}`.
-/

open CategoryTheory Limits AlgebraicGeometry
open scoped Matrix
open ClassicalForms QuadraticMap

universe u
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace AlgebraicGeometry
namespace GroupScheme
namespace FlagLie

open FlagParabolics FlagUnipotent

section Abstract

variable {k : Type*} [Field k] {κ : Type} [Fintype κ] [DecidableEq κ] {ν : κ → ℤ}
  {q : QuadraticForm k (κ → k)}

/-- A level-1 matrix: `M a b = 0` unless `ν a - ν b = 1`. -/
def IsLevel1 (ν : κ → ℤ) (M : Matrix κ κ k) : Prop := ∀ a b, ν a - ν b ≠ 1 → M a b = 0

/-- `q`-skewness: `b(v, M w) + b(M v, w) = 0`. -/
def PolarSkew (q : QuadraticForm k (κ → k)) (M : Matrix κ κ k) : Prop :=
  ∀ v w, polar q v (M.mulVec w) + polar q (M.mulVec v) w = 0

lemma lvlPart_eq_of_level1 {M : Matrix κ κ k} (h : IsLevel1 ν M) : lvlPart ν 1 M = M := by
  ext a b
  simp only [lvlPart, Matrix.of_apply]
  by_cases hab : ν a - ν b = 1
  · rw [if_pos hab]
  · rw [if_neg hab, h a b hab]

lemma level1_mulVec (hr : ∀ a, -1 ≤ ν a ∧ ν a ≤ 1) {M : Matrix κ κ k} (h : IsLevel1 ν M)
    (v : κ → k) :
    M.mulVec v = Ablk (ν := ν) M (lproj ν (-1) v) + Bblk (ν := ν) M (lproj ν 0 v) := by
  rw [← lvlPart_one_mulVec hr M v, lvlPart_eq_of_level1 h]

lemma polar_levels_zero (hG : Graded ν q) {a b : ℤ} (h : a + b ≠ 0) {x y : κ → k}
    (hx : x ∈ levelEq k ν a) (hy : y ∈ levelEq k ν b) : polar q x y = 0 :=
  hG.2 a b h x hx y hy

lemma polar_proj_zero (hr : ∀ a, -1 ≤ ν a ∧ ν a ≤ 1) (hG : Graded ν q) (v : κ → k) {y : κ → k}
    (hy : y ∈ levelEq k ν 0) : polar q v y = polar q (lproj ν 0 v) y := by
  conv_lhs => rw [← sum_lproj hr v]
  rw [QuadraticMap.polar_add_left, QuadraticMap.polar_add_left,
    polar_levels_zero hG (by norm_num) (lproj_mem 1 v) hy,
    polar_levels_zero hG (by norm_num) (lproj_mem (-1) v) hy]
  ring

lemma polar_proj_one (hr : ∀ a, -1 ≤ ν a ∧ ν a ≤ 1) (hG : Graded ν q) (v : κ → k) {y : κ → k}
    (hy : y ∈ levelEq k ν 1) : polar q v y = polar q (lproj ν (-1) v) y := by
  conv_lhs => rw [← sum_lproj hr v]
  rw [QuadraticMap.polar_add_left, QuadraticMap.polar_add_left,
    polar_levels_zero hG (by norm_num) (lproj_mem 1 v) hy,
    polar_levels_zero hG (by norm_num) (lproj_mem 0 v) hy]
  ring

/-- The linearisation of `UEqs`: `x(Bw) + b_W(w, Ax) = 0`. -/
def LinEq (q : QuadraticForm k (κ → k)) (ν : κ → ℤ) (M : Matrix κ κ k) : Prop :=
  ∀ w ∈ levelEq k ν 0, ∀ x ∈ levelEq k ν (-1),
    polar q x (M.mulVec w) + polar q w (M.mulVec x) = 0

lemma level1_mulVec_L0 (hr : ∀ a, -1 ≤ ν a ∧ ν a ≤ 1) {M : Matrix κ κ k} (h : IsLevel1 ν M)
    {w : κ → k} (hw : w ∈ levelEq k ν 0) : M.mulVec w = Bblk (ν := ν) M w := by
  have h0 := lproj_lproj_ne (ν := ν) (c := -1) (c' := 0) (by norm_num) w
  rw [lproj_of_mem hw] at h0
  rw [level1_mulVec hr h, h0, lproj_of_mem hw]
  simp [Ablk, lproj_zero]

lemma level1_mulVec_Lm1 (hr : ∀ a, -1 ≤ ν a ∧ ν a ≤ 1) {M : Matrix κ κ k} (h : IsLevel1 ν M)
    {x : κ → k} (hx : x ∈ levelEq k ν (-1)) : M.mulVec x = Ablk (ν := ν) M x := by
  have h0 := lproj_lproj_ne (ν := ν) (c := 0) (c' := -1) (by norm_num) x
  rw [lproj_of_mem hx] at h0
  rw [level1_mulVec hr h, h0, lproj_of_mem hx]
  simp [Bblk, lproj_zero]

lemma polarSkew_iff (hr : ∀ a, -1 ≤ ν a ∧ ν a ≤ 1) (hG : Graded ν q) {M : Matrix κ κ k}
    (hM : IsLevel1 ν M) : PolarSkew q M ↔ LinEq q ν M := by
  constructor
  · intro h w hw x hx
    have := h x w
    rwa [QuadraticMap.polar_comm q (M.mulVec x) w] at this
  · intro h v w
    have e1 : ∀ v w : κ → k, polar q v (M.mulVec w) =
        polar q (lproj ν 0 v) (Ablk (ν := ν) M (lproj ν (-1) w)) +
          polar q (lproj ν (-1) v) (Bblk (ν := ν) M (lproj ν 0 w)) := by
      intro v w
      rw [level1_mulVec hr hM w, QuadraticMap.polar_add_right,
        polar_proj_zero hr hG v (Ablk_mem _ _), polar_proj_one hr hG v (Bblk_mem _ _)]
    have l1 := h _ (lproj_mem 0 v) _ (lproj_mem (-1) w)
    have l2 := h _ (lproj_mem 0 w) _ (lproj_mem (-1) v)
    rw [level1_mulVec_L0 hr hM (lproj_mem 0 v), level1_mulVec_Lm1 hr hM (lproj_mem (-1) w)] at l1
    rw [level1_mulVec_L0 hr hM (lproj_mem 0 w), level1_mulVec_Lm1 hr hM (lproj_mem (-1) v)] at l2
    rw [QuadraticMap.polar_comm q (M.mulVec v) w, e1 v w, e1 w v]
    linear_combination l1 + l2

lemma polar_expand (q : QuadraticForm k (κ → k)) (v w : κ → k) :
    polar q v w = ∑ c, ∑ d, v c * w d * polar q (Pi.single c 1) (Pi.single d 1) := by
  have hv : ∀ v : κ → k, v = ∑ c, v c • (Pi.single c (1 : k) : κ → k) := fun v => by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [← QuadraticMap.polarBilin_apply_apply]
  conv_lhs => rw [hv v, hv w]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    QuadraticMap.polarBilin_apply_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  ring

lemma polar_left_expand (q : QuadraticForm k (κ → k)) (v y : κ → k) :
    polar q v y = ∑ c, v c * polar q (Pi.single c 1) y := by
  have hv : v = ∑ c, v c • (Pi.single c (1 : k) : κ → k) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [← QuadraticMap.polarBilin_apply_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    QuadraticMap.polarBilin_apply_apply]

/-- Duality datum between the weight spaces `U*` (weight `-1`) and `U` (weight `1`). -/
structure FlagDual (ν : κ → ℤ) (q : QuadraticForm k (κ → k)) where
  σ : κ → κ
  ν_σ : ∀ a, ν a = -1 → ν (σ a) = 1
  pair : ∀ a, ν a = -1 → ∀ x ∈ levelEq k ν (-1), polar q x (Pi.single (σ a) 1) = x a
  nondeg : ∀ u ∈ levelEq k ν 1, (∀ x ∈ levelEq k ν (-1), polar q x u = 0) → u = 0

lemma level1_cases (hr : ∀ a, -1 ≤ ν a ∧ ν a ≤ 1) {a b : κ} (h : ν a - ν b = 1) :
    (ν a = 1 ∧ ν b = 0) ∨ (ν a = 0 ∧ ν b = -1) := by
  have := hr a; have := hr b; omega

/-- **B is determined by A.** A `q`-skew level-1 matrix with zero `A`-block is zero. -/
theorem eq_zero_of_ablk_zero (hr : ∀ a, -1 ≤ ν a ∧ ν a ≤ 1) (D : FlagDual ν q)
    {M : Matrix κ κ k} (hM : IsLevel1 ν M) (hs : PolarSkew q M)
    (hA : ∀ a b, ν a = 0 → ν b = -1 → M a b = 0) : M = 0 := by
  have hx : ∀ x ∈ levelEq k ν (-1), M.mulVec x = 0 := by
    intro x hx
    ext a
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : ν b = -1
    · by_cases ha : ν a - ν b = 1
      · rw [hA a b (by omega) hb, zero_mul]
      · rw [hM a b ha, zero_mul]
    · rw [(mem_levelEq).1 hx b hb, mul_zero]
  ext a b
  simp only [Matrix.zero_apply]
  by_cases hab : ν a - ν b = 1
  · rcases level1_cases hr hab with ⟨h1, h0⟩ | ⟨h0, h1⟩
    · have hu : (M.mulVec (Pi.single b 1)) ∈ levelEq k ν 1 := by
        rw [mem_levelEq]; intro a' ha'
        rw [mulVec_single_one]
        exact hM a' b (by omega)
      have := D.nondeg _ hu (fun x hx' => by
        have := hs x (Pi.single b 1)
        rw [hx x hx', QuadraticMap.polar_zero_left, add_zero] at this
        exact this)
      have := congr_fun this a
      rwa [mulVec_single_one] at this
    · exact hA a b h0 h1
  · exact hM a b hab

lemma polar_mulVec_expand (q : QuadraticForm k (κ → k)) (N : Matrix κ κ k) (w x : κ → k) :
    polar q w (N.mulVec x) = ∑ c, x c * polar q w (N.mulVec (Pi.single c 1)) := by
  have hv : x = ∑ c, x c • (Pi.single c (1 : k) : κ → k) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [← QuadraticMap.polarBilin_apply_apply]
  conv_lhs => rw [hv]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, map_sum, map_smul, smul_eq_mul,
    QuadraticMap.polarBilin_apply_apply]

variable (ν) in
/-- The `A`-block `A : U* → W` extended by zero to a `κ × κ` matrix. -/
def Aext (A : Matrix {a // ν a = 0} {b // ν b = -1} k) : Matrix κ κ k :=
  Matrix.of fun a b => if h : ν a = 0 ∧ ν b = -1 then A ⟨a, h.1⟩ ⟨b, h.2⟩ else 0

/-- The `B`-block determined by `A`: `x(Bw) = -b_W(w, Ax)`. -/
def Bext (D : FlagDual ν q) (A : Matrix {a // ν a = 0} {b // ν b = -1} k) : Matrix κ κ k :=
  Matrix.of fun a b => if ν b = 0 then ∑ c, (if ν c = -1 ∧ D.σ c = a then
    -polar q (Pi.single b 1) ((Aext ν A).mulVec (Pi.single c 1)) else 0) else 0

lemma Bext_mulVec (D : FlagDual ν q) (A : Matrix {a // ν a = 0} {b // ν b = -1} k)
    {w : κ → k} (hw : w ∈ levelEq k ν 0) :
    (Bext D A).mulVec w = ∑ c, if ν c = -1 then
      (-(polar q w ((Aext ν A).mulVec (Pi.single c 1)))) • (Pi.single (D.σ c) 1 : κ → k) else 0 := by
  ext a
  simp only [Matrix.mulVec, dotProduct, Bext, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  have : ∀ b, (if ν b = 0 then ∑ c, (if ν c = -1 ∧ D.σ c = a then
      -polar q (Pi.single b 1) ((Aext ν A).mulVec (Pi.single c 1)) else 0) else 0) * w b =
      ∑ c, if ν c = -1 ∧ D.σ c = a then
        -(w b * polar q (Pi.single b 1) ((Aext ν A).mulVec (Pi.single c 1))) else 0 := by
    intro b
    by_cases hb : ν b = 0
    · rw [if_pos hb, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs <;> ring
    · rw [(mem_levelEq).1 hw b hb]
      simp
  simp only [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : ν c = -1
  · simp only [hc, true_and, if_true, Pi.single_apply]
    by_cases hca : D.σ c = a
    · simp only [hca, if_true, mul_one]
      rw [Finset.sum_neg_distrib, polar_left_expand q w]
      simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    · simp [hca, Ne.symm hca]
  · simp [hc]

lemma Aext_mulVec_L0 (A : Matrix {a // ν a = 0} {b // ν b = -1} k) {w : κ → k}
    (hw : w ∈ levelEq k ν 0) : (Aext ν A).mulVec w = 0 := by
  ext a
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : ν b = 0
  · simp [Aext, hb]
  · rw [(mem_levelEq).1 hw b hb, mul_zero]

lemma Bext_mulVec_Lm1 (D : FlagDual ν q) (A : Matrix {a // ν a = 0} {b // ν b = -1} k)
    {x : κ → k} (hx : x ∈ levelEq k ν (-1)) : (Bext D A).mulVec x = 0 := by
  ext a
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : ν b = -1
  · simp [Bext, show ν b ≠ 0 by omega]
  · rw [(mem_levelEq).1 hx b hb, mul_zero]

lemma polar_Bext (D : FlagDual ν q) (A : Matrix {a // ν a = 0} {b // ν b = -1} k)
    {w x : κ → k} (hw : w ∈ levelEq k ν 0) (hx : x ∈ levelEq k ν (-1)) :
    polar q x ((Bext D A).mulVec w) = -polar q w ((Aext ν A).mulVec x) := by
  rw [Bext_mulVec D A hw, ← QuadraticMap.polarBilin_apply_apply, map_sum,
    polar_mulVec_expand q (Aext ν A) w x, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : ν c = -1
  · simp only [hc, if_true, map_smul, smul_eq_mul, QuadraticMap.polarBilin_apply_apply,
      D.pair c hc x hx]
    ring
  · simp [hc, (mem_levelEq).1 hx c hc]

lemma isLevel1_Aext_add_Bext (D : FlagDual ν q) (A : Matrix {a // ν a = 0} {b // ν b = -1} k) :
    IsLevel1 ν (Aext ν A + Bext D A) := by
  intro a b hab
  simp only [Matrix.add_apply]
  have h1 : Aext ν A a b = 0 := by
    simp only [Aext, Matrix.of_apply]
    rw [dif_neg]; rintro ⟨h0, h1⟩; omega
  have h2 : Bext D A a b = 0 := by
    simp only [Bext, Matrix.of_apply]
    split_ifs with hb
    · refine Finset.sum_eq_zero fun c _ => ?_
      rw [if_neg]; rintro ⟨hc, rfl⟩; have := D.ν_σ c hc; omega
    · rfl
  rw [h1, h2, add_zero]

/-- **Every `A` occurs.** For every `A : Hom(U*, W)` there is a `q`-skew level-1 matrix with
`A`-block `A`. -/
theorem exists_level1_of_ablk (hr : ∀ a, -1 ≤ ν a ∧ ν a ≤ 1) (hG : Graded ν q) (D : FlagDual ν q)
    (A : Matrix {a // ν a = 0} {b // ν b = -1} k) :
    ∃ M : Matrix κ κ k, IsLevel1 ν M ∧ PolarSkew q M ∧
      ∀ a b (ha : ν a = 0) (hb : ν b = -1), M a b = A ⟨a, ha⟩ ⟨b, hb⟩ := by
  refine ⟨Aext ν A + Bext D A, isLevel1_Aext_add_Bext D A, ?_, fun a b ha hb => ?_⟩
  · refine (polarSkew_iff hr hG (isLevel1_Aext_add_Bext D A)).2 fun w hw x hx => ?_
    rw [Matrix.add_mulVec, Matrix.add_mulVec, Aext_mulVec_L0 A hw, Bext_mulVec_Lm1 D A hx,
      zero_add, add_zero, polar_Bext D A hw hx]
    ring
  · have : Bext D A a b = 0 := by
      simp only [Bext, Matrix.of_apply]
      split_ifs with hb'
      · refine Finset.sum_eq_zero fun c _ => ?_
        rw [if_neg]; rintro ⟨hc, rfl⟩; have := D.ν_σ c hc; omega
      · rfl
    simp [Matrix.add_apply, this, Aext, ha, hb]

/-- A level-2 matrix: `N a b = 0` unless `ν a - ν b = 2`. -/
def IsLevel2 (ν : κ → ℤ) (N : Matrix κ κ k) : Prop := ∀ a b, ν a - ν b ≠ 2 → N a b = 0

/-- The `D`-block: a matrix `U* → U` with `x(Dx) = -β(x,x)` for a bilinear form `β`. -/
def Dext (D : FlagDual ν q) (β : LinearMap.BilinMap k (κ → k) k) : Matrix κ κ k :=
  Matrix.of fun a b => if ν b = -1 then ∑ c, (if ν c = -1 ∧ D.σ c = a then
    -β (Pi.single b 1) (Pi.single c 1) else 0) else 0

lemma Dext_mulVec (D : FlagDual ν q) (β : LinearMap.BilinMap k (κ → k) k)
    {x : κ → k} (hx : x ∈ levelEq k ν (-1)) :
    (Dext D β).mulVec x = ∑ c, if ν c = -1 then
      (-(β x (Pi.single c 1))) • (Pi.single (D.σ c) 1 : κ → k) else 0 := by
  have hv : x = ∑ c, x c • (Pi.single c (1 : k) : κ → k) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  ext a
  simp only [Matrix.mulVec, dotProduct, Dext, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  have : ∀ b, (if ν b = -1 then ∑ c, (if ν c = -1 ∧ D.σ c = a then
      -β (Pi.single b 1) (Pi.single c 1) else 0) else 0) * x b =
      ∑ c, if ν c = -1 ∧ D.σ c = a then
        -(x b * β (Pi.single b 1) (Pi.single c 1)) else 0 := by
    intro b
    by_cases hb : ν b = -1
    · rw [if_pos hb, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs <;> ring
    · rw [(mem_levelEq).1 hx b hb]
      simp
  simp only [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : ν c = -1
  · simp only [hc, true_and, if_true, Pi.single_apply]
    by_cases hca : D.σ c = a
    · simp only [hca, if_true, mul_one]
      rw [Finset.sum_neg_distrib]
      simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      congr 1
      conv_rhs => rw [hv]
      simp [map_sum, LinearMap.sum_apply]
    · simp [hca, Ne.symm hca]
  · simp [hc]

lemma polar_Dext (D : FlagDual ν q) (β : LinearMap.BilinMap k (κ → k) k)
    {x : κ → k} (hx : x ∈ levelEq k ν (-1)) :
    polar q x ((Dext D β).mulVec x) = -β x x := by
  have hv : x = ∑ c, x c • (Pi.single c (1 : k) : κ → k) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [Dext_mulVec D β hx, ← QuadraticMap.polarBilin_apply_apply, map_sum]
  have : β x x = ∑ c, x c * β x (Pi.single c 1) := by
    rw [show β x x = β x (∑ c, x c • (Pi.single c (1 : k) : κ → k)) from by rw [← hv]]
    simp [map_sum, map_smul]
  rw [this, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : ν c = -1
  · simp only [hc, if_true, map_smul, smul_eq_mul, QuadraticMap.polarBilin_apply_apply,
      D.pair c hc x hx]
    ring
  · simp [hc, (mem_levelEq).1 hx c hc]

lemma isLevel2_Dext (D : FlagDual ν q) (β : LinearMap.BilinMap k (κ → k) k) :
    IsLevel2 ν (Dext D β) := by
  intro a b hab
  simp only [Dext, Matrix.of_apply]
  split_ifs with hb
  · refine Finset.sum_eq_zero fun c _ => ?_
    rw [if_neg]; rintro ⟨hc, rfl⟩; have := D.ν_σ c hc; omega
  · rfl

end Abstract

section Curve2

variable {k : Type*} [Field k] {κ : Type} [Fintype κ] [DecidableEq κ] {ν : κ → ℤ}
  {q : QuadraticForm k (κ → k)}

lemma lvlPart_one_of {M N : Matrix κ κ k} (hM : IsLevel1 ν M) (hN : IsLevel2 ν N) :
    lvlPart ν 1 (1 + M + N) = M := by
  ext a b
  simp only [lvlPart, Matrix.of_apply, Matrix.add_apply]
  by_cases h : ν a - ν b = 1
  · rw [if_pos h, hN a b (by omega), Matrix.one_apply_ne (by rintro rfl; omega)]; ring
  · rw [if_neg h, hM a b h]

lemma lvlPart_two_of {M N : Matrix κ κ k} (hM : IsLevel1 ν M) (hN : IsLevel2 ν N) :
    lvlPart ν 2 (1 + M + N) = N := by
  ext a b
  simp only [lvlPart, Matrix.of_apply, Matrix.add_apply]
  by_cases h : ν a - ν b = 2
  · rw [if_pos h, hM a b (by omega), Matrix.one_apply_ne (by rintro rfl; omega)]; ring
  · rw [if_neg h, hN a b h]

lemma isBlockUni_of {M N : Matrix κ κ k} (hM : IsLevel1 ν M) (hN : IsLevel2 ν N) :
    IsBlockUni ν (1 + M + N) where
  zero a b h := by
    simp only [Matrix.add_apply]
    rw [hM a b (by omega), hN a b (by omega), Matrix.one_apply_ne (by rintro rfl; omega)]; ring
  one a b h := by
    simp only [Matrix.add_apply]
    rw [hM a b (by omega), hN a b (by omega), Matrix.one_apply]; simp

lemma Ablk_eq_lvl (hr : ∀ a, -1 ≤ ν a ∧ ν a ≤ 1) (g : Matrix κ κ k) {x : κ → k}
    (hx : x ∈ levelEq k ν (-1)) : Ablk (ν := ν) g x = (lvlPart ν 1 g).mulVec x := by
  have h0 := lproj_lproj_ne (ν := ν) (c := 0) (c' := -1) (by norm_num) x
  rw [lproj_of_mem hx] at h0
  rw [lvlPart_one_mulVec hr, lproj_of_mem hx, h0]
  simp [Bblk, lproj_zero]

lemma Bblk_eq_lvl (hr : ∀ a, -1 ≤ ν a ∧ ν a ≤ 1) (g : Matrix κ κ k) {w : κ → k}
    (hw : w ∈ levelEq k ν 0) : Bblk (ν := ν) g w = (lvlPart ν 1 g).mulVec w := by
  have h0 := lproj_lproj_ne (ν := ν) (c := -1) (c' := 0) (by norm_num) w
  rw [lproj_of_mem hw] at h0
  rw [lvlPart_one_mulVec hr, lproj_of_mem hw, h0]
  simp [Ablk, lproj_zero]

lemma Dblk_eq_lvl (hr : ∀ a, -1 ≤ ν a ∧ ν a ≤ 1) (g : Matrix κ κ k) {x : κ → k}
    (hx : x ∈ levelEq k ν (-1)) : Dblk (ν := ν) g x = (lvlPart ν 2 g).mulVec x := by
  rw [lvlPart_two_mulVec hr, lproj_of_mem hx]

lemma isUnit_of_blockUni (hr : ∀ a, -1 ≤ ν a ∧ ν a ≤ 1) {g : Matrix κ κ k}
    (hg : IsBlockUni ν g) : IsUnit g := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  have key : ∀ z, g.mulVec z = 0 → z = 0 := by
    intro z hz0
    have e := mulVec_decomp g hr hg z
    rw [hz0] at e
    have A1 : lproj ν (-1) (Ablk (ν := ν) g (lproj ν (-1) z)) = 0 :=
      lproj_of_mem_ne (Ablk_mem g _) (by norm_num)
    have A2 : lproj ν 1 (Ablk (ν := ν) g (lproj ν (-1) z)) = 0 :=
      lproj_of_mem_ne (Ablk_mem g _) (by norm_num)
    have B1 : lproj ν (-1) (Bblk (ν := ν) g (lproj ν 0 z)) = 0 :=
      lproj_of_mem_ne (Bblk_mem g _) (by norm_num)
    have B2 : lproj ν 0 (Bblk (ν := ν) g (lproj ν 0 z)) = 0 :=
      lproj_of_mem_ne (Bblk_mem g _) (by norm_num)
    have D1 : lproj ν (-1) (Dblk (ν := ν) g (lproj ν (-1) z)) = 0 :=
      lproj_of_mem_ne (Dblk_mem g _) (by norm_num)
    have D2 : lproj ν 0 (Dblk (ν := ν) g (lproj ν (-1) z)) = 0 :=
      lproj_of_mem_ne (Dblk_mem g _) (by norm_num)
    have a1 := congrArg (lproj ν (-1)) e
    simp only [lproj_add, lproj_zero, A1, B1, D1, add_zero] at a1
    have a0 := congrArg (lproj ν 0) e
    simp only [lproj_add, lproj_zero, B2, D2, add_zero] at a0
    have a2 := congrArg (lproj ν 1) e
    simp only [lproj_add, lproj_zero, A2] at a2
    have zm : lproj ν (-1) z = 0 := by simpa using a1.symm
    have b0 : Ablk (ν := ν) g (lproj ν (-1) z) = 0 := by
      rw [zm]; simp [Ablk, lproj_zero]
    have c0 : lproj ν 0 z = 0 := by
      rw [b0, lproj_zero] at a0; simpa using a0.symm
    have b1 : Bblk (ν := ν) g (lproj ν 0 z) = 0 := by
      rw [c0]; simp [Bblk, lproj_zero]
    have b2 : Dblk (ν := ν) g (lproj ν (-1) z) = 0 := by
      rw [zm]; simp [Dblk, lproj_zero]
    rw [b1, b2] at a2
    have c1 : lproj ν 1 z = 0 := by
      simp only [lproj_zero, add_zero] at a2
      exact a2.symm
    rw [← sum_lproj hr z, c1, c0, zm]; simp
  intro v v' h
  have : g.mulVec (v - v') = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
  exact sub_eq_zero.1 (key _ this)

end Curve2

section Concrete

variable {k : Type u} [Field k] {n m : ℕ}

lemma single_mem_level {κ : Type} [DecidableEq κ] {ν : κ → ℤ} {c : ℤ} {a : κ} (h : ν a = c) :
    (Pi.single a (1 : k) : κ → k) ∈ levelEq k ν c := by
  rw [mem_levelEq]; intro b hb
  have : b ≠ a := fun e => hb (e ▸ h)
  simp [Pi.single_apply, this]

/-- The duality datum for `SO_{2n}`: `σ = swap`. -/
def flagDualD : FlagDual (k := k) (flagNuD n m) (qD (Fin n) k) where
  σ := Sum.swap
  ν_σ := by
    rintro (i | i) h
    · have := flagWt_range (n := n) (m := m) i; simp at h; omega
    · have := flagWt_range (n := n) (m := m) i; simp at h ⊢; omega
  pair := by
    rintro (i | i) h x hx
    · have := flagWt_range (n := n) (m := m) i; simp at h; omega
    · simp [polar_qD, Pi.single_apply]
  nondeg := by
    intro u hu h
    ext c
    rcases c with i | i
    · by_cases hi : flagNuD n m (Sum.inl i) = 1
      · have hx : (Pi.single (Sum.inr i) (1 : k) : Fin n ⊕ Fin n → k) ∈
            levelEq k (flagNuD n m) (-1) := single_mem_level (by simp at hi ⊢; omega)
        have := h _ hx
        simpa [polar_qD, Pi.single_apply] using this
      · exact (mem_levelEq).1 hu _ hi
    · have := flagWt_range (n := n) (m := m) i
      exact (mem_levelEq).1 hu _ (by simp; omega)

/-- The duality datum for `SO_{2n+1}`: `σ = swap` on `some _`, fixing `none`. -/
def flagDualB : FlagDual (k := k) (flagNuB n m) (qB (Fin n) k) where
  σ := Option.map Sum.swap
  ν_σ := by
    rintro (_ | (i | i)) h
    · simp at h
    · have := flagWt_range (n := n) (m := m) i; simp at h; omega
    · have := flagWt_range (n := n) (m := m) i; simp at h ⊢; omega
  pair := by
    rintro (_ | (i | i)) h x hx
    · simp at h
    · have := flagWt_range (n := n) (m := m) i; simp at h; omega
    · simp [polar_qB, Pi.single_apply]
  nondeg := by
    intro u hu h
    ext c
    rcases c with _ | (i | i)
    · exact (mem_levelEq).1 hu _ (by simp)
    · by_cases hi : flagNuD n m (Sum.inl i) = 1
      · have hx : (Pi.single (some (Sum.inr i)) (1 : k) : Option (Fin n ⊕ Fin n) → k) ∈
            levelEq k (flagNuB n m) (-1) := single_mem_level (by simp at hi ⊢; omega)
        have := h _ hx
        simpa [polar_qB, Pi.single_apply] using this
      · exact (mem_levelEq).1 hu _ (by simpa using hi)
    · have := flagWt_range (n := n) (m := m) i
      exact (mem_levelEq).1 hu _ (by simp; omega)

end Concrete

section Packaging

variable {k : Type*} [Field k] {κ : Type} [Fintype κ] [DecidableEq κ] {ν : κ → ℤ}
  {q : QuadraticForm k (κ → k)}

variable (ν q) in
/-- **Level 1 of `Lie(U_λ)` at matrix level**: the `q`-skew level-1 matrices. -/
def lie1 : Submodule k (Matrix κ κ k) where
  carrier := {M | IsLevel1 ν M ∧ PolarSkew q M}
  add_mem' := by
    rintro M N ⟨hM1, hM2⟩ ⟨hN1, hN2⟩
    refine ⟨fun a b h => by simp [hM1 a b h, hN1 a b h], fun v w => ?_⟩
    simp only [Matrix.add_mulVec, QuadraticMap.polar_add_right, QuadraticMap.polar_add_left]
    linear_combination hM2 v w + hN2 v w
  zero_mem' := ⟨fun a b _ => rfl, fun v w => by simp⟩
  smul_mem' := by
    rintro c M ⟨hM1, hM2⟩
    refine ⟨fun a b h => by simp [hM1 a b h], fun v w => ?_⟩
    simp only [Matrix.smul_mulVec, QuadraticMap.polar_smul_right, QuadraticMap.polar_smul_left]
    linear_combination c * hM2 v w

variable (ν) in
/-- The `A`-block: rows in `W` (level `0`), columns in `U*` (level `-1`). -/
def ablkLin : Matrix κ κ k →ₗ[k] Matrix {a // ν a = 0} {b // ν b = -1} k where
  toFun M := Matrix.of fun a b => M a b
  map_add' M N := by ext a b; rfl
  map_smul' c M := by ext a b; rfl

/-- **S6.2(c), matrix level.** Projection to the `A`-block is a linear isomorphism
`lie1 ≃ Hom(U*, W) = Matrix W U*`. -/
noncomputable def ablkEquiv (hr : ∀ a, -1 ≤ ν a ∧ ν a ≤ 1) (hG : Graded ν q) (D : FlagDual ν q) :
    lie1 ν q ≃ₗ[k] Matrix {a // ν a = 0} {b // ν b = -1} k :=
  LinearEquiv.ofBijective ((ablkLin ν).comp (lie1 ν q).subtype) ⟨by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨M, hM1, hM2⟩ h
    refine Subtype.ext (eq_zero_of_ablk_zero hr D hM1 hM2 fun a b ha hb => ?_)
    exact congr_fun (congr_fun h ⟨a, ha⟩) ⟨b, hb⟩, fun A => by
    obtain ⟨M, h1, h2, h3⟩ := exists_level1_of_ablk hr hG D A
    refine ⟨⟨M, h1, h2⟩, ?_⟩
    ext a b
    exact h3 a.1 b.1 a.2 b.2⟩

lemma ablkEquiv_apply (hr : ∀ a, -1 ≤ ν a ∧ ν a ≤ 1) (hG : Graded ν q) (D : FlagDual ν q)
    (M : lie1 ν q) (a : {a // ν a = 0}) (b : {b // ν b = -1}) :
    ablkEquiv hr hG D M a b = (M : Matrix κ κ k) a b := rfl

/-! #### Levi equivariance -/

/-- Block diagonal matrices: `g a b = 0` unless `ν a = ν b`. -/
def BlockDiag (ν : κ → ℤ) (g : Matrix κ κ k) : Prop := ∀ a b, ν a ≠ ν b → g a b = 0

/-- The diagonal block of `g` at level `c`. -/
def blk (ν : κ → ℤ) (c : ℤ) (g : Matrix κ κ k) : Matrix {a // ν a = c} {a // ν a = c} k :=
  Matrix.of fun a b => g a b

lemma sum_subtype_level {f : κ → k} (e : ℤ) (h : ∀ c, ν c ≠ e → f c = 0) :
    ∑ c, f c = ∑ c : {c // ν c = e}, f c := by
  classical
  have : ∑ c, f c = ∑ c, if ν c = e then f c else 0 :=
    Finset.sum_congr rfl fun c _ => by
      by_cases h' : ν c = e
      · simp [h']
      · simp [h', h c h']
  rw [this, ← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) f

lemma blk_mul {g h : Matrix κ κ k} (hg : BlockDiag ν g) (hh : BlockDiag ν h) (c : ℤ) :
    blk ν c (g * h) = blk ν c g * blk ν c h := by
  ext a b
  simp only [blk, Matrix.of_apply, Matrix.mul_apply]
  refine sum_subtype_level c fun d hd => ?_
  rw [hg a d (by rw [a.2]; exact Ne.symm hd), zero_mul]

lemma blk_one (c : ℤ) : blk ν c (1 : Matrix κ κ k) = 1 := by
  ext a b
  simp [blk, Matrix.one_apply, Subtype.ext_iff]

/-- **Equivariance of the `A`-block**: for block diagonal `g`, `h` (e.g. `g` in the Levi and
`h = g⁻¹`), `A(g M h) = g_W · A(M) · h_{U*}`. -/
theorem ablk_conj {g h M : Matrix κ κ k} (hg : BlockDiag ν g) (hh : BlockDiag ν h) :
    ablkLin ν (g * M * h) = blk ν 0 g * ablkLin ν M * blk ν (-1) h := by
  ext a b
  simp only [ablkLin, LinearMap.coe_mk, AddHom.coe_mk, blk, Matrix.of_apply, Matrix.mul_apply]
  rw [sum_subtype_level (-1) (f := fun d => (∑ c, g a c * M c d) * h d b)]
  · refine Finset.sum_congr rfl fun d _ => ?_
    congr 1
    rw [sum_subtype_level 0 (f := fun c => g a c * M c d)]
    intro c hc
    rw [hg a c (by rw [a.2]; exact Ne.symm hc), zero_mul]
  · intro d hd
    rw [hh d b (by rw [b.2]; exact hd), mul_zero]

/-- Blocks of an inverse pair are inverse to each other. -/
lemma blk_inv_mul {g h : Matrix κ κ k} (hg : BlockDiag ν g) (hh : BlockDiag ν h)
    (hgh : g * h = 1) (c : ℤ) : blk ν c g * blk ν c h = 1 := by
  rw [← blk_mul hg hh, hgh, blk_one]

/-- The inverse of a block diagonal invertible matrix is block diagonal. -/
lemma blockDiag_inv {G : Matrix.GeneralLinearGroup κ k} (hg : BlockDiag ν (G : Matrix κ κ k)) :
    BlockDiag ν ((G⁻¹ : Matrix.GeneralLinearGroup κ k) : Matrix κ κ k) := by
  have hpres := (mulVec_levelEq_iff ν Set.univ (fun _ => Set.mem_univ _) (G : Matrix κ κ k)).2 hg
  refine (mulVec_levelEq_iff ν Set.univ (fun _ => Set.mem_univ _) _).1 ?_
  intro c _ v hv
  have hinv : ((G⁻¹ : Matrix.GeneralLinearGroup κ k) : Matrix κ κ k) * (G : Matrix κ κ k) = 1 :=
    by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  let f : levelEq k ν c →ₗ[k] levelEq k ν c :=
    (Matrix.mulVecLin (G : Matrix κ κ k)).restrict (fun u hu => hpres c trivial u hu)
  have fc : ∀ u, ((f u : levelEq k ν c) : κ → k) = (G : Matrix κ κ k).mulVec u := fun u => rfl
  have hinj : Function.Injective f := by
    intro u u' h
    have h2 := congrArg (fun z : levelEq k ν c => (z : κ → k)) h
    simp only [fc] at h2
    have h3 := congrArg (((G⁻¹ : Matrix.GeneralLinearGroup κ k) : Matrix κ κ k).mulVec) h2
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec,
      Matrix.one_mulVec] at h3
    exact Subtype.ext h3
  obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective.1 hinj) ⟨v, hv⟩
  have h2 := congrArg (fun z : levelEq k ν c => (z : κ → k)) hu
  simp only [fc] at h2
  rw [← h2, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  exact u.2

/-- The Levi action preserves `lie1`: `g M g⁻¹ ∈ lie1` for an isometry `g` (a point of `O(q)`)
all of whose entries lie in the diagonal blocks (as does `g⁻¹`). -/
theorem conj_mem_lie1 {G : Matrix.GeneralLinearGroup κ k} (hGO : G ∈ oGroup k κ q)
    (hg : BlockDiag ν (G : Matrix κ κ k)) {M : Matrix κ κ k} (hM : M ∈ lie1 ν q) :
    (G : Matrix κ κ k) * M * ((G⁻¹ : Matrix.GeneralLinearGroup κ k) : Matrix κ κ k) ∈ lie1 ν q := by
  obtain ⟨hM1, hM2⟩ := hM
  have hgi := blockDiag_inv hg
  have hinv : ((G⁻¹ : Matrix.GeneralLinearGroup κ k) : Matrix κ κ k) * (G : Matrix κ κ k) = 1 :=
    by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hinv' : (G : Matrix κ κ k) * ((G⁻¹ : Matrix.GeneralLinearGroup κ k) : Matrix κ κ k) = 1 :=
    by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hO' : G⁻¹ ∈ oGroup k κ q := (oGroup k κ q).inv_mem hGO
  refine ⟨fun a b hab => ?_, fun v w => ?_⟩
  · simp only [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases h1 : ν a = ν c
    · by_cases h2 : ν d = ν b
      · rw [hM1 c d (by omega), mul_zero, zero_mul]
      · rw [hgi d b h2]; simp
    · rw [hg a c h1]; simp
  · have e1 : ∀ z : κ → k, (G : Matrix κ κ k).mulVec (((G⁻¹ : Matrix.GeneralLinearGroup κ k) :
        Matrix κ κ k).mulVec z) = z := fun z => by rw [Matrix.mulVec_mulVec, hinv', Matrix.one_mulVec]
    have e2 : ∀ z : κ → k, ((G⁻¹ : Matrix.GeneralLinearGroup κ k) : Matrix κ κ k).mulVec
        ((G : Matrix κ κ k).mulVec z) = z := fun z => by
      rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    set Gi : Matrix κ κ k := ((G⁻¹ : Matrix.GeneralLinearGroup κ k) : Matrix κ κ k) with hGi
    have t1 := polar_mulVec q G hGO (Gi.mulVec v) (M.mulVec (Gi.mulVec w))
    have t2 := polar_mulVec q G hGO (M.mulVec (Gi.mulVec v)) (Gi.mulVec w)
    rw [e1 v] at t1
    rw [e1 w] at t2
    have f1 : ∀ z, ((G : Matrix κ κ k) * M * Gi).mulVec z =
        (G : Matrix κ κ k).mulVec (M.mulVec (Gi.mulVec z)) := fun z => by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [f1 w, f1 v, t1, t2]
    exact hM2 (Gi.mulVec v) (Gi.mulVec w)

end Packaging

section LieSkew

variable {k : Type u} [Field k] [IsAlgClosed k] {κ : Type} [Fintype κ] [DecidableEq κ]

/-- `Lie O(q)` and hence `Lie SO(q)` consists of `q`-skew matrices (all characteristics). -/
lemma lie_polarSkew {q : QuadraticForm k (κ → k)} {M : Matrix κ κ k}
    (hM : InLieOf (soIdeal k κ q) M) : PolarSkew q M := by
  have hO := Orth.inLieOf_oIdeal_of_soIdeal hM
  let pol : κ → κ → k := fun c d => polar q (Pi.single c 1) (Pi.single d 1)
  let Ds : MvPolynomial (κ × κ) k → k := fun f =>
    ∑ r : κ × κ, MvPolynomial.eval (fun r : κ × κ => (1 : Matrix κ κ k) r.1 r.2)
      (MvPolynomial.pderiv r f) * M r.1 r.2
  have Ds_sub : ∀ f g, Ds (f - g) = Ds f - Ds g := fun f g => by
    simp only [Ds, map_sub, sub_mul, Finset.sum_sub_distrib]
  have Ds_sum : ∀ (s : Finset κ) (f : κ → MvPolynomial (κ × κ) k),
      Ds (∑ i ∈ s, f i) = ∑ i ∈ s, Ds (f i) := fun s f => by
    simp only [Ds, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
  have Ds_C : ∀ (r : k), Ds (MvPolynomial.C r) = 0 := fun r => by
    simp [Ds]
  have Ds_Cmul : ∀ (r : k) f, Ds (MvPolynomial.C r * f) = r * Ds f := fun r f => by
    simp only [Ds, Derivation.leibniz, smul_eq_mul, map_add, map_mul, MvPolynomial.derivation_C,
      MvPolynomial.eval_C, mul_zero, add_zero, add_mul, Finset.sum_add_distrib, zero_mul,
      Finset.sum_const_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => by ring
  have key : ∀ a b : κ, polar q (Pi.single a 1) (M.mulVec (Pi.single b 1)) +
      polar q (M.mulVec (Pi.single a 1)) (Pi.single b 1) = 0 := by
    intro a b
    let P : MvPolynomial (κ × κ) k :=
      ∑ c, ∑ d, MvPolynomial.C (pol c d) * (MvPolynomial.X (c, a) * MvPolynomial.X (d, b)) -
        MvPolynomial.C (pol a b)
    have hP : ∀ g ∈ oGroup k κ q, MvPolynomial.eval
        (fun r : κ × κ => (g : Matrix κ κ k) r.1 r.2) P = 0 := by
      intro g hg
      have h1 := Orth.mem_oGroup_iff q g
      have h2 := polar_mulVec q g hg (Pi.single a 1) (Pi.single b 1)
      rw [polar_expand q ((g : Matrix κ κ k).mulVec (Pi.single a 1))] at h2
      simp only [P, map_sub, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      simp only [mulVec_single_one] at h2
      rw [sub_eq_zero]
      refine Eq.trans (Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_) h2
      simp only [pol]; ring
    have h : Ds P = 0 := Orth.lieUpper (S := oGroup k κ q) P hP hO
    have Ds_XX : ∀ x y : κ × κ, Ds (MvPolynomial.X x * MvPolynomial.X y) =
        (1 : Matrix κ κ k) x.1 x.2 * M y.1 y.2 + (1 : Matrix κ κ k) y.1 y.2 * M x.1 x.2 :=
      fun x y => Orth.derivSum_mul_X M x y
    simp only [P, Ds_sub, Ds_sum, Ds_Cmul, Ds_C, Ds_XX, sub_zero] at h
    rw [polar_expand q (Pi.single a 1), polar_expand q (M.mulVec (Pi.single a 1))]
    simp only [mulVec_single_one, Matrix.one_apply, Pi.single_apply] at h ⊢
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h ⊢
    simp only [pol, mul_comm] at h ⊢
    exact h
  intro v w
  have hv : ∀ v : κ → k, v = ∑ c, v c • (Pi.single c (1 : k) : κ → k) := fun v => by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  have e : polar q v (M.mulVec w) + polar q (M.mulVec v) w =
      ∑ c, ∑ d, v c * w d * (polar q (Pi.single c 1) (M.mulVec (Pi.single d 1)) +
        polar q (M.mulVec (Pi.single c 1)) (Pi.single d 1)) := by
    simp only [← QuadraticMap.polarBilin_apply_apply]
    conv_lhs => rw [hv v, hv w]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, map_sum, LinearMap.sum_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    ring
  rw [e]
  exact Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => by rw [key c d, mul_zero]

end LieSkew

section MemLie

variable {k : Type u} [Field k] [IsAlgClosed k] {κ : Type} [Fintype κ] [DecidableEq κ]
  {ν : κ → ℤ} {q : QuadraticForm k (κ → k)}

/-- **Every `q`-skew level-1 matrix lies in `Lie SO(q)`**: complete `M` to the block unitriangular
isometry `g = 1 + M + D` (with `x(Dx) = -q(Mx)`), and take the tangent of `t ↦ 1 + tM + t²D`. -/
theorem mem_lie_of_level1 (hr : ∀ a, -1 ≤ ν a ∧ ν a ≤ 1) (hG : Graded ν q) (D : FlagDual ν q)
    (hd : ∀ t : k, t ≠ 0 → ∃ d ∈ oGroup k κ q,
      (d : Matrix κ κ k) = Matrix.diagonal fun a => t ^ ν a)
    {M : Matrix κ κ k} (hM : IsLevel1 ν M) (hs : PolarSkew q M) :
    InLieOf (soIdeal k κ q) M := by
  obtain ⟨β, hβ⟩ := LinearMap.BilinMap.toQuadraticMap_surjective
    (R := k) (M := κ → k) (q.comp (Matrix.mulVecLin M))
  have hββ : ∀ x, β x x = q (M.mulVec x) := fun x => by
    have := congrArg (fun Q : QuadraticMap k (κ → k) k => Q x) hβ
    simpa [LinearMap.BilinMap.toQuadraticMap_apply] using this
  set N := Dext D β with hN
  have hN2 : IsLevel2 ν N := isLevel2_Dext D β
  have hbu : IsBlockUni ν (1 + M + N) := isBlockUni_of hM hN2
  obtain ⟨G, hG1⟩ : ∃ G : Matrix.GeneralLinearGroup κ k, (G : Matrix κ κ k) = 1 + M + N :=
    ⟨(isUnit_of_blockUni hr hbu).unit, rfl⟩
  have hGu : IsBlockUni ν (G : Matrix κ κ k) := hG1 ▸ hbu
  have hGO : G ∈ oGroup k κ q := by
    rw [Orth.mem_oGroup_iff]
    refine (presQ_iff_uEqs hr hG hGu).2 ⟨fun w hw x hx => ?_, fun x hx => ?_⟩
    · rw [Bblk_eq_lvl hr _ hw, Ablk_eq_lvl hr _ hx, hG1, lvlPart_one_of hM hN2]
      exact ((polarSkew_iff hr hG hM).1 hs) w hw x hx
    · rw [Dblk_eq_lvl hr _ hx, Ablk_eq_lvl hr _ hx, hG1, lvlPart_one_of hM hN2,
        lvlPart_two_of hM hN2, hN, polar_Dext D β hx, hββ]
      ring
  have hc := Orth.isCurveIn_polyCurve (S := oGroup k κ q)
    (lvlPart ν 1 (G : Matrix κ κ k)) (lvlPart ν 2 (G : Matrix κ κ k))
    (exists_curve (oGroup k κ q) hr hGO hGu hd)
  have := Orth.inLieOf_soIdeal_polyCurve _ _ hc
  rwa [hG1, lvlPart_one_of hM hN2] at this

/-- `lie1` is exactly the level-1 part of `Lie SO(q)` (inside `gl`). -/
theorem mem_lie1_iff (hr : ∀ a, -1 ≤ ν a ∧ ν a ≤ 1) (hG : Graded ν q) (D : FlagDual ν q)
    (hd : ∀ t : k, t ≠ 0 → ∃ d ∈ oGroup k κ q,
      (d : Matrix κ κ k) = Matrix.diagonal fun a => t ^ ν a) {M : Matrix κ κ k} :
    M ∈ lie1 ν q ↔ IsLevel1 ν M ∧ InLieOf (soIdeal k κ q) M :=
  ⟨fun h => ⟨h.1, mem_lie_of_level1 hr hG D hd h.1 h.2⟩, fun h => ⟨h.1, lie_polarSkew h.2⟩⟩

end MemLie

section Final

variable {k : Type u} [Field k] [IsAlgClosed k] {n m : ℕ}

/-- **S6.2(c) for `SO_{2n}`.** `M` is a level-1 element of `Lie SO_{2n}` iff it is a `q_D`-skew
level-1 matrix. -/
theorem soD_mem_lie1_iff {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) k} :
    M ∈ lie1 (flagNuD n m) (qD (Fin n) k) ↔
      IsLevel1 (flagNuD n m) M ∧ InLieOf (soIdeal k (Fin n ⊕ Fin n) (qD (Fin n) k)) M :=
  mem_lie1_iff (flagNuD_range n m) (graded_D n m) flagDualD
    (fun t ht => diag_mem_oGroup_D (n := n) (m := m) t ht)

/-- **S6.2(c) for `SO_{2n+1}`.** -/
theorem soB_mem_lie1_iff {M : Matrix (Option (Fin n ⊕ Fin n)) (Option (Fin n ⊕ Fin n)) k} :
    M ∈ lie1 (flagNuB n m) (qB (Fin n) k) ↔
      IsLevel1 (flagNuB n m) M ∧
        InLieOf (soIdeal k (Option (Fin n ⊕ Fin n)) (qB (Fin n) k)) M :=
  mem_lie1_iff (flagNuB_range n m) (graded_B n m) flagDualB
    (fun t ht => diag_mem_oGroup_B (n := n) (m := m) t ht)

/-- `V_1 ≅ Hom(U*, W)` for `SO_{2n}`: the `A`-block. -/
noncomputable def soDAblkEquiv :
    lie1 (flagNuD n m) (qD (Fin n) k) ≃ₗ[k]
      Matrix {a // flagNuD n m a = 0} {b // flagNuD n m b = -1} k :=
  ablkEquiv (flagNuD_range n m) (graded_D n m) flagDualD

/-- `V_1 ≅ Hom(U*, W)` for `SO_{2n+1}`: the `A`-block. -/
noncomputable def soBAblkEquiv :
    lie1 (flagNuB n m) (qB (Fin n) k) ≃ₗ[k]
      Matrix {a // flagNuB n m a = 0} {b // flagNuB n m b = -1} k :=
  ablkEquiv (flagNuB_range n m) (graded_B n m) flagDualB

/-- **Levi equivariance for `SO_{2n}`**: a Levi point `g` acts on `V_1` by conjugation, and the
`A`-block transforms by `A ↦ g_W A g_{U*}⁻¹`. -/
theorem soD_levi_equivariant
    {x : WithConv ((GLHopf k (Fin n ⊕ Fin n) ⧸ soIdeal k (Fin n ⊕ Fin n) (qD (Fin n) k)) →ₐ[k] k)}
    (hx : KillsIdeal k _ (dynamicLeviIdeal k _ (soDFlagCochar k n m)) x)
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) k} (hM : M ∈ lie1 (flagNuD n m) (qD (Fin n) k)) :
    (((ptGL _ x : Matrix.GeneralLinearGroup _ k) : Matrix _ _ k) * M *
        (((ptGL _ x)⁻¹ : Matrix.GeneralLinearGroup _ k) : Matrix _ _ k)
        ∈ lie1 (flagNuD n m) (qD (Fin n) k)) ∧
      ablkLin (flagNuD n m) (((ptGL _ x : Matrix.GeneralLinearGroup _ k) : Matrix _ _ k) * M *
          (((ptGL _ x)⁻¹ : Matrix.GeneralLinearGroup _ k) : Matrix _ _ k)) =
        blk (flagNuD n m) 0 (ptMat _ x) * ablkLin (flagNuD n m) M *
          blk (flagNuD n m) (-1) (((ptGL _ x)⁻¹ : Matrix.GeneralLinearGroup _ k) : Matrix _ _ k) := by
  have hg : BlockDiag (flagNuD n m) ((ptGL _ x : Matrix.GeneralLinearGroup _ k) : Matrix _ _ k) :=
    soD_levi_entries hx
  refine ⟨conj_mem_lie1 (soD_ptGL_mem x) hg hM, ?_⟩
  exact ablk_conj hg (blockDiag_inv hg)

/-- **Levi equivariance for `SO_{2n+1}`.** -/
theorem soB_levi_equivariant
    {x : WithConv ((GLHopf k (Option (Fin n ⊕ Fin n)) ⧸
      soIdeal k (Option (Fin n ⊕ Fin n)) (qB (Fin n) k)) →ₐ[k] k)}
    (hx : KillsIdeal k _ (dynamicLeviIdeal k _ (soBFlagCochar k n m)) x)
    {M : Matrix (Option (Fin n ⊕ Fin n)) (Option (Fin n ⊕ Fin n)) k}
    (hM : M ∈ lie1 (flagNuB n m) (qB (Fin n) k)) :
    (((ptGL _ x : Matrix.GeneralLinearGroup _ k) : Matrix _ _ k) * M *
        (((ptGL _ x)⁻¹ : Matrix.GeneralLinearGroup _ k) : Matrix _ _ k)
        ∈ lie1 (flagNuB n m) (qB (Fin n) k)) ∧
      ablkLin (flagNuB n m) (((ptGL _ x : Matrix.GeneralLinearGroup _ k) : Matrix _ _ k) * M *
          (((ptGL _ x)⁻¹ : Matrix.GeneralLinearGroup _ k) : Matrix _ _ k)) =
        blk (flagNuB n m) 0 (ptMat _ x) * ablkLin (flagNuB n m) M *
          blk (flagNuB n m) (-1) (((ptGL _ x)⁻¹ : Matrix.GeneralLinearGroup _ k) : Matrix _ _ k) := by
  have hg : BlockDiag (flagNuB n m) ((ptGL _ x : Matrix.GeneralLinearGroup _ k) : Matrix _ _ k) :=
    soB_levi_entries hx
  refine ⟨conj_mem_lie1 (soB_ptGL_mem x) hg hM, ?_⟩
  exact ablk_conj hg (blockDiag_inv hg)

end Final





end FlagLie
end GroupScheme
end AlgebraicGeometry
