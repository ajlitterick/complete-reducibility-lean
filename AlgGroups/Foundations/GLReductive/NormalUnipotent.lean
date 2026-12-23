/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.LinearCombination

/-!
# Normal subgroups of `GL_n(k)` consisting of unipotent matrices are trivial

The main result is `Matrix.GeneralLinearGroup.eq_bot_of_normal_of_forall_isNilpotent_sub_one`:
over any field `k`, a normal subgroup `N` of `GL_n(k)` all of whose elements `x` have `x - 1`
nilpotent is trivial.

The proof is elementary. Let `x ∈ N`, `a = x - 1` and `c = 1 - x⁻¹`; these commute. For every
`h ∈ GL_n(k)` the element `x · (h x⁻¹ h⁻¹)` lies in `N`, so it has trace `n`; expanding gives
`tr(a h c h⁻¹) = 0`. Taking `h = 1 + v ⊗ φ` with `φ(v) = 0` (a transvection) yields
`φ(a v) · φ(c v) = 0` for all such `v`, `φ`. If `a v ≠ 0` for some `v`, then `a v` and `c v` are
not multiples of `v` (as `a` and `c` are nilpotent), and one finds `φ` with `φ(v) = 0`,
`φ(a v) ≠ 0` and `φ(c v) ≠ 0`, a contradiction. Hence `a = 0`.
-/

open Matrix

namespace NormalUnipotentAux

variable {n k : Type*} [Fintype n] [DecidableEq n] [Field k]

/-- A nilpotent matrix over a field has trace zero. -/
lemma trace_eq_zero_of_isNilpotent {m : Matrix n n k} (hm : IsNilpotent m) : trace m = 0 :=
  isNilpotent_iff_eq_zero.mp (Matrix.isNilpotent_trace_of_isNilpotent hm)

/-- If `m` is nilpotent and `m v ≠ 0`, then `m v` is not a scalar multiple of `v`. -/
lemma mulVec_ne_smul {m : Matrix n n k} (hm : IsNilpotent m) (v : n → k) (h : m *ᵥ v ≠ 0)
    (t : k) : m *ᵥ v ≠ t • v := by
  intro e
  obtain ⟨r, hr⟩ := hm
  have hpow : ∀ j : ℕ, (m ^ j) *ᵥ v = t ^ j • v := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, e, smul_smul, pow_succ]
  have hv : v ≠ 0 := by
    rintro rfl
    simp at h
  have h0 := hpow r
  rw [hr, Matrix.zero_mulVec] at h0
  have ht : t ^ r = 0 := by
    rcases smul_eq_zero.mp h0.symm with h1 | h1
    · exact h1
    · exact absurd h1 hv
  have : t = 0 := pow_eq_zero_iff'.mp ht |>.1
  apply h
  rw [e, this, zero_smul]

/-- If `w` is not a scalar multiple of `v`, some linear functional kills `v` but not `w`. -/
lemma exists_dot (v w : n → k) (hw : ∀ t : k, w ≠ t • v) :
    ∃ φ : n → k, φ ⬝ᵥ v = 0 ∧ φ ⬝ᵥ w ≠ 0 := by
  have hx : w ∉ Submodule.span k {v} := by
    rw [Submodule.mem_span_singleton]
    rintro ⟨t, ht⟩
    exact hw t ht.symm
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  have key : ∀ u : n → k, (fun i => f (Pi.single i 1)) ⬝ᵥ u = f u := by
    intro u
    rw [LinearMap.pi_apply_eq_sum_univ f u]
    simp only [dotProduct, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
    congr 2
    ext j
    simp [Pi.single_apply, eq_comm]
  refine ⟨fun i => f (Pi.single i 1), ?_, ?_⟩
  · rw [key]
    have : f v ∈ (Submodule.span k {v}).map f :=
      Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self v)
    rw [hmap] at this
    exact this
  · rw [key]; exact hf

/-- The transvection identity: if `tr(a (1 + P) c (1 - P)) = 0` for all `P` with `P² = 0` and `a`,
`c` commute, then `φ(a v) · φ(c v) = 0` whenever `φ(v) = 0`. -/
lemma dot_identity (a c : Matrix n n k) (hac : a * c = c * a)
    (H : ∀ P : Matrix n n k, P * P = 0 → trace (a * (1 + P) * c * (1 - P)) = 0)
    (v φ : n → k) (hφ : φ ⬝ᵥ v = 0) : (φ ⬝ᵥ a *ᵥ v) * (φ ⬝ᵥ c *ᵥ v) = 0 := by
  set P : Matrix n n k := vecMulVec v φ with hP
  have hPP : P * P = 0 := by
    rw [hP, vecMulVec_mul_vecMulVec, hφ, zero_smul]
    ext i j
    simp [vecMulVec]
  have h1 := H P hPP
  have h0 := H 0 (by simp)
  have e : ∀ Q : Matrix n n k, a * (1 + Q) * c * (1 - Q)
      = a * c + a * Q * c - a * c * Q - a * Q * c * Q := by
    intro Q; noncomm_ring
  rw [e] at h1 h0
  simp only [trace_add, trace_sub, mul_zero, zero_mul, sub_zero, add_zero] at h0 h1
  have h2 : trace (a * P * c) = trace (a * c * P) := by
    rw [Matrix.trace_mul_comm (a * P) c, ← mul_assoc, ← hac]
  have h3 : trace (a * P * c * P) = (φ ⬝ᵥ a *ᵥ v) * (φ ⬝ᵥ c *ᵥ v) := by
    rw [hP, Matrix.mul_vecMulVec a v φ, Matrix.vecMulVec_mul (a *ᵥ v) φ c,
      Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_smul, smul_eq_mul,
      ← Matrix.dotProduct_mulVec, dotProduct_comm (a *ᵥ v) φ]
    ring
  rw [h0, h2, h3] at h1
  linear_combination (-1 : k) * h1

/-- If `X`, `Y = X⁻¹` are unipotent and `X · (h Y h⁻¹)` is unipotent for every invertible `h`,
then `X = 1`. -/
lemma eq_one_of_conj (X Y : Matrix n n k) (hXY : X * Y = 1) (hYX : Y * X = 1)
    (hX : IsNilpotent (X - 1)) (hY : IsNilpotent (Y - 1))
    (H : ∀ h hi : Matrix n n k, h * hi = 1 → hi * h = 1 →
      IsNilpotent (X * (h * Y * hi) - 1)) : X = 1 := by
  set a : Matrix n n k := X - 1 with ha_def
  set c : Matrix n n k := 1 - Y with hc_def
  have ha : IsNilpotent a := hX
  have hc : IsNilpotent c := by
    have : c = -(Y - 1) := by rw [hc_def]; noncomm_ring
    rw [this]; exact hY.neg
  have hta : trace a = 0 := trace_eq_zero_of_isNilpotent ha
  have htc : trace c = 0 := trace_eq_zero_of_isNilpotent hc
  have hac : a * c = c * a := by
    have e1 : a * c = X - 1 - X * Y + Y := by rw [ha_def, hc_def]; noncomm_ring
    have e2 : c * a = X - 1 - Y * X + Y := by rw [ha_def, hc_def]; noncomm_ring
    rw [e1, e2, hXY, hYX]
  -- Step 1
  have step1 : ∀ h hi : Matrix n n k, h * hi = 1 → hi * h = 1 →
      trace (a * h * c * hi) = 0 := by
    intro h hi hhi hihi
    have hn := trace_eq_zero_of_isNilpotent (H h hi hhi hihi)
    have hd : h * c * hi = 1 - h * Y * hi := by
      rw [hc_def, mul_sub, mul_one, sub_mul, hhi]
    have htd : trace (h * c * hi) = 0 := by
      rw [Matrix.trace_mul_comm (h * c) hi, ← mul_assoc, hihi, one_mul, htc]
    have e : X * (h * Y * hi) - 1 = a - h * c * hi - a * (h * c * hi) := by
      rw [hd, ha_def]; noncomm_ring
    rw [e, trace_sub, trace_sub, htd, hta] at hn
    have : a * h * c * hi = a * (h * c * hi) := by simp [mul_assoc]
    rw [this]
    linear_combination (-1 : k) * hn
  -- Step 2
  have step2 : ∀ P : Matrix n n k, P * P = 0 → trace (a * (1 + P) * c * (1 - P)) = 0 := by
    intro P hP
    refine step1 (1 + P) (1 - P) ?_ ?_
    · have : (1 + P) * (1 - P) = 1 - P * P := by noncomm_ring
      rw [this, hP, sub_zero]
    · have : (1 - P) * (1 + P) = 1 - P * P := by noncomm_ring
      rw [this, hP, sub_zero]
  have step3 : ∀ v : n → k, a *ᵥ v = 0 := by
    intro v
    by_contra hav
    have hcv : c *ᵥ v ≠ 0 := by
      intro h0
      apply hav
      rw [hc_def, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h0
      rw [ha_def, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
      calc X *ᵥ v = X *ᵥ (Y *ᵥ v) := by rw [← h0]
        _ = (X * Y) *ᵥ v := by rw [Matrix.mulVec_mulVec]
        _ = v := by rw [hXY, Matrix.one_mulVec]
    obtain ⟨φ₁, h11, h12⟩ := exists_dot v (a *ᵥ v) (mulVec_ne_smul ha v hav)
    obtain ⟨φ₂, h21, h22⟩ := exists_dot v (c *ᵥ v) (mulVec_ne_smul hc v hcv)
    have I := fun φ (hφ : φ ⬝ᵥ v = 0) => dot_identity a c hac step2 v φ hφ
    by_cases h1 : φ₁ ⬝ᵥ c *ᵥ v = 0
    · by_cases h2 : φ₂ ⬝ᵥ a *ᵥ v = 0
      · have := I (φ₁ + φ₂) (by rw [add_dotProduct, h11, h21, add_zero])
        rw [add_dotProduct, add_dotProduct, h1, h2, zero_add, add_zero] at this
        exact mul_ne_zero h12 h22 this
      · exact mul_ne_zero h2 h22 (I φ₂ h21)
    · exact mul_ne_zero h12 h1 (I φ₁ h11)
  have : a = 0 := Matrix.ext_iff_mulVec.mpr fun v => by rw [step3 v, Matrix.zero_mulVec]
  exact sub_eq_zero.mp this

end NormalUnipotentAux

/-- Over a field, a normal subgroup of `GL_n(k)` consisting of unipotent matrices is trivial. -/
theorem Matrix.GeneralLinearGroup.eq_bot_of_normal_of_forall_isNilpotent_sub_one
    {n k : Type*} [Fintype n] [DecidableEq n] [Field k]
    (N : Subgroup (Matrix.GeneralLinearGroup n k)) [N.Normal]
    (h : ∀ x ∈ N, IsNilpotent ((x : Matrix n n k) - 1)) : N = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro x hx
  have key := NormalUnipotentAux.eq_one_of_conj (x : Matrix n n k)
    ((x⁻¹ : Matrix.GeneralLinearGroup n k) : Matrix n n k)
    (by simp) (by simp) (h x hx) (h x⁻¹ (N.inv_mem hx)) (by
      intro m mi hmi himi
      let g : Matrix.GeneralLinearGroup n k := ⟨m, mi, hmi, himi⟩
      have hmem : x * (g * x⁻¹ * g⁻¹) ∈ N :=
        N.mul_mem hx ((inferInstance : N.Normal).conj_mem x⁻¹ (N.inv_mem hx) g)
      simpa [g] using h _ hmem)
  exact Units.ext key
