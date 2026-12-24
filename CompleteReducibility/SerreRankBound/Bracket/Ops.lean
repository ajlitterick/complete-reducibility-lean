/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.Char.Chain

/-!
# Divided power operators without coordinates

Let `P : k → End V` be polynomial in the sense of `SL2Poly.PolyLE`. Then `P(t) = ∑ tᵐ E m` for operators `E m`. We state this with functionals (`IsOps`) and prove, for the action of the
matrices `x(t)` in a representation of `SL₂`:

* `IsOps.comp`: `E a ∘ E b = binom(a + b, b) • E (a + b)`;
* `IsOps.mem`, `IsOps.mem_of_sub`: submodules which are stable under all `P(t)` are stable under all `E m`;
* `IsOps.weight`: `E m` maps the weight space of weight `w` to the weight space of weight `w + 2 m`;
* `IsOps.fixed`: a vector which is killed by all `E m`, `m > 0`, is fixed;
* `IsOps.intertwine`: a linear map which commutes with all `P(t)` on one vector commutes with all `E m` on this vector.
-/

open Matrix Polynomial SL2Poly SL2Restricted SL2Restricted.IsRestricted SL2Ext Module.End

universe u

set_option linter.unusedSectionVars false

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1

open LeviProjection

variable {k : Type*} [Field k] [Infinite k] {V : Type*} [AddCommGroup V] [Module k V] {P : k → Module.End k V} {E : ℕ → Module.End k V}

/-- `P(t) = ∑ tᵐ E m`. -/
def IsOps (P : k → Module.End k V) (E : ℕ → Module.End k V) : Prop := ∀ (f : Module.Dual k V) (v : V), ∃ q : k[X], (∀ t, f (P t v) = q.eval t) ∧ ∀ m, q.coeff m = f (E m v)

theorem exists_isOps [FiniteDimensional k V] {D : ℕ} (h : PolyLE D P) : ∃ E, IsOps P E := by
  let b := Module.finBasis k V
  choose q _ hq using fun i v => h (b.coord i) v
  have huniq : ∀ i v (q' : k[X]), (∀ t, b.coord i (P t v) = q'.eval t) → q i v = q' := fun i v q' h' => Polynomial.funext fun t => by rw [← hq, h']
  let E : ℕ → Module.End k V := fun m =>
    { toFun := fun v => ∑ i, (q i v).coeff m • b i
      map_add' := fun v w => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [huniq i (v + w) (q i v + q i w) fun t => by rw [map_add, map_add, hq, hq, eval_add], coeff_add, add_smul]
      map_smul' := fun a v => by
        rw [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [huniq i (a • v) (C a * q i v) fun t => by rw [map_smul, map_smul, hq, eval_mul, eval_C, smul_eq_mul], coeff_C_mul, smul_smul] }
  refine ⟨E, fun f v => ⟨∑ i, C (f (b i)) * q i v, fun t => ?_, fun m => ?_⟩⟩
  · have h1 : P t v = ∑ i, b.coord i (P t v) • b i := (b.sum_repr _).symm
    rw [h1, map_sum, eval_finsetSum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hq, eval_mul, eval_C, smul_eq_mul, mul_comm]
  · rw [finsetSum_coeff]
    change _ = f (∑ i, (q i v).coeff m • b i)
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [coeff_C_mul, map_smul, smul_eq_mul, mul_comm]

namespace IsOps

/-- The coefficients of a matrix entry. -/
theorem coeff_eq (h : IsOps P E) {f : Module.Dual k V} {v : V} {q : k[X]} (hq : ∀ t, f (P t v) = q.eval t) (m : ℕ) : q.coeff m = f (E m v) := by
  obtain ⟨q', h1, h2⟩ := h f v
  rw [← h2, show q = q' from Polynomial.funext fun t => by rw [← hq, h1]]

theorem ext_dual {v w : V} (h : ∀ f : Module.Dual k V, f v = f w) : v = w := by
  rw [← sub_eq_zero]
  exact (Module.forall_dual_apply_eq_zero_iff k _).1 fun f => by rw [map_sub, h, sub_self]

theorem mem_of_sub (h : IsOps P E) {W : Submodule k V} {v : V} (hv : ∀ t, P t v - v ∈ W) {m : ℕ} (hm : 0 < m) : E m v ∈ W := by
  by_contra hc
  obtain ⟨f, hf1, hf2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hc inferInstance
  have hf : ∀ w ∈ W, f w = 0 := fun w hw => (Submodule.mem_bot k).1 (hf2 ▸ Submodule.mem_map_of_mem hw)
  refine hf1 ?_
  rw [← h.coeff_eq (q := C (f v)) (fun t => by rw [eval_C, ← sub_eq_zero, ← map_sub, hf _ (hv t)]), coeff_C, ite_eq_right hm.ne']

theorem mem (h : IsOps P E) {W : Submodule k V} {v : V} (hv : ∀ t, P t v ∈ W) (m : ℕ) : E m v ∈ W := by
  by_contra hc
  obtain ⟨f, hf1, hf2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hc inferInstance
  have hf : ∀ w ∈ W, f w = 0 := fun w hw => (Submodule.mem_bot k).1 (hf2 ▸ Submodule.mem_map_of_mem hw)
  refine hf1 ?_
  rw [← h.coeff_eq (q := 0) (fun t => by rw [eval_zero, hf _ (hv t)]), coeff_zero]

theorem intertwine (h : IsOps P E) {V' : Type*} [AddCommGroup V'] [Module k V'] {P' : k → Module.End k V'} {E' : ℕ → Module.End k V'} (h' : IsOps P' E') (T : V →ₗ[k] V') {v : V}
    {v' : V'} (hv : ∀ t, T (P t v) = P' t v') (m : ℕ) : T (E m v) = E' m v' := ext_dual fun f => by
  obtain ⟨q, h1, h2⟩ := h (f ∘ₗ T) v
  have h3 := h2 m
  rw [LinearMap.comp_apply] at h3
  rw [← h3]
  exact h'.coeff_eq (fun t => by rw [← hv]; exact h1 t) m

theorem fixed (h : IsOps P E) (h0 : P 0 = 1) {v : V} (hv : ∀ m, 0 < m → E m v = 0) (t : k) : P t v = v := ext_dual fun f => by
  obtain ⟨q, h1, h2⟩ := h f v
  have h3 : q = C (q.coeff 0) := by
    ext j
    rw [coeff_C]
    split_ifs with hj
    · rw [hj]
    · rw [h2, hv j (Nat.pos_of_ne_zero hj), map_zero]
  have h4 := h1 0
  rw [h0, one_apply_eq_self, h3, eval_C] at h4
  rw [h1, h3, eval_C, h4]

/-- The operators are divided powers. -/
theorem comp (h : IsOps P E) (hP : ∀ s t, P (s + t) = P s * P t) (a b : ℕ) (v : V) : E a (E b v) = ((a + b).choose b : k) • E (a + b) v := ext_dual fun f => by
  obtain ⟨q, h1, h2⟩ := h f v
  have h3 : ∀ s, f (P s (E b v)) = (hasseDeriv b q).eval s := fun s => by
    rw [← LinearMap.comp_apply, ← h.coeff_eq (f := f ∘ₗ P s) (q := taylor s q) (fun t => by
      rw [LinearMap.comp_apply, ← mul_apply_eq_comp, ← hP, h1, taylor_eval, add_comm]), taylor_coeff]
  rw [← h.coeff_eq h3, hasseDeriv_coeff, h2, map_smul, smul_eq_mul]

end IsOps

variable {ω : SpecialLinearGroup (Fin 2) k →* Module.End k V}

theorem IsOps.weight (h : IsOps (fun t => ω (upper t)) E) {v : V} {w : ℤ} (hv : ∀ r, ω (tor r) v = ((r ^ w : kˣ) : k) • v) (m : ℕ) (r : kˣ) :
    ω (tor r) (E m v) = ((r ^ (w + 2 * m) : kˣ) : k) • E m v := by
  have h1 : IsOps (fun t => ω (upper (((r ^ (2 : ℤ) : kˣ) : k) * t))) fun m => (((r ^ (2 * m : ℤ) : kˣ) : k)) • E m := fun f v => by
    obtain ⟨q, h1, h2⟩ := h f v
    refine ⟨q.comp (C ((r ^ (2 : ℤ) : kˣ) : k) * X), fun t => by rw [h1, eval_comp, eval_mul, eval_C, eval_X], fun m => ?_⟩
    rw [comp_C_mul_X_coeff, h2, LinearMap.smul_apply, map_smul, smul_eq_mul, mul_comm, _root_.zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val]
  rw [h.intertwine h1 (ω (tor r)) (v := v) (v' := ((r ^ w : kˣ) : k) • v) (fun t => ?_) m, LinearMap.smul_apply, map_smul, smul_smul, ← Units.val_mul, ← _root_.zpow_add, add_comm]
  rw [← hv, ← mul_apply_eq_comp, ← mul_apply_eq_comp, tor_upper]; rfl

theorem IsOps.comp_upper (h : IsOps (fun t => ω (upper t)) E) (a b : ℕ) (v : V) : E a (E b v) = ((a + b).choose b : k) • E (a + b) v :=
  h.comp (fun s t => by rw [upper_add, map_mul]) a b v

theorem IsOps.fixed_upper (h : IsOps (fun t => ω (upper t)) E) {v : V} (hv : ∀ m, 0 < m → E m v = 0) (t : k) : ω (upper t) v = v := h.fixed (by rw [upper_zero, map_one]) hv t

section CharP
variable {p : ℕ} [Fact p.Prime] [CharP k p]

theorem cast_choose_pow (i m n : ℕ) : ((p ^ i * m).choose (p ^ i * n) : k) = (m.choose n : k) := (CharP.natCast_eq_natCast k p).2 (choose_pow_mul i m n)

end CharP

end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
