/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Flat.Basic
import ReductiveReps.SL2.Family

/-!
# Semisimple tensor products for `SL₂`: the operators

Tensor products of the families of divided power operators of `ReductiveReps.SL2.Family`.

* `tens F G`: the tensor product, `Xₙ = ∑ X_a ⊗ X_b` over `a + b = n`;
* `Lev.tens`: the relations hold for a tensor product;
* `flat p G`: the family with `X_{pn} = Gₙ`, and `X_m = 0` if `p ∤ m`. The first Frobenius kernel acts trivially.
-/

open TensorProduct

namespace SL2Family

variable {k : Type*} [Field k]

/-! ### Divided powers -/

/-- The relations which involve only the `Xₙ`, or only the `Yₙ`. -/
structure DividedPowerRelations {V : Type*} [AddCommGroup V] [Module k V] (F : OperatorFamily k V) : Prop where
  X_zero : ∀ v, F.X 0 v = v
  Y_zero : ∀ v, F.Y 0 v = v
  X_mul : ∀ a b v, F.X a (F.X b v) = ((a + b).choose a : k) • F.X (a + b) v
  Y_mul : ∀ a b v, F.Y a (F.Y b v) = ((a + b).choose a : k) • F.Y (a + b) v

section defs
variable {V W U : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]

theorem Lev.dv {p q : ℕ} {F : OperatorFamily k V} (hF : Lev p q F) : DividedPowerRelations F := ⟨hF.X_zero, hF.Y_zero, hF.X_mul, hF.Y_mul⟩

/-- The tensor product of two families. -/
noncomputable def tens (F : OperatorFamily k V) (G : OperatorFamily k W) : OperatorFamily k (V ⊗[k] W) where
  X n := ∑ z ∈ Finset.antidiagonal n, TensorProduct.map (F.X z.1) (G.X z.2)
  Y n := ∑ z ∈ Finset.antidiagonal n, TensorProduct.map (F.Y z.1) (G.Y z.2)

theorem tens_X (F : OperatorFamily k V) (G : OperatorFamily k W) (n : ℕ) (v : V) (w : W) :
    (tens F G).X n (v ⊗ₜ w) = ∑ z ∈ Finset.antidiagonal n, F.X z.1 v ⊗ₜ[k] G.X z.2 w := by
  simp [tens, LinearMap.sum_apply]

theorem tens_Y (F : OperatorFamily k V) (G : OperatorFamily k W) (n : ℕ) (v : V) (w : W) :
    (tens F G).Y n (v ⊗ₜ w) = ∑ z ∈ Finset.antidiagonal n, F.Y z.1 v ⊗ₜ[k] G.Y z.2 w := by
  simp [tens, LinearMap.sum_apply]

/-- It is enough to compare operators on pure tensors. -/
theorem hom_of_tmul {F : OperatorFamily k (V ⊗[k] W)} {G : OperatorFamily k U} {φ : V ⊗[k] W →ₗ[k] U}
    {q : ℕ}
    (h : ∀ n < q, ∀ v w, φ (F.X n (v ⊗ₜ w)) = G.X n (φ (v ⊗ₜ w)) ∧ φ (F.Y n (v ⊗ₜ w)) = G.Y n (φ (v ⊗ₜ w))) : F.Hom q G φ := by
  intro n hn t
  induction t with
  | tmul v w => exact h n hn v w
  | add x y hx hy => simp only [map_add, hx.1, hy.1, hx.2, hy.2, and_self]

theorem Hom.comp {F : OperatorFamily k V} {G : OperatorFamily k W} {H : OperatorFamily k U} {q : ℕ} {φ : V →ₗ[k] W} {ψ : W →ₗ[k] U} (hψ : G.Hom q H ψ) (hφ : F.Hom q G φ) :
    F.Hom q H (ψ ∘ₗ φ) := fun n hn v => by
  simp only [LinearMap.comp_apply, (hφ n hn v).1, (hφ n hn v).2, (hψ n hn _).1, (hψ n hn _).2, and_self]

theorem Hom.rTensor {F : OperatorFamily k V} {F' : OperatorFamily k U} {q : ℕ} {φ : V →ₗ[k] U} (hφ : F.Hom q F' φ) (G : OperatorFamily k W) :
    (tens F G).Hom q (tens F' G) (LinearMap.rTensor W φ) := hom_of_tmul fun n hn v w => by
  rw [tens_X, tens_Y, map_sum, map_sum, LinearMap.rTensor_tmul, tens_X, tens_Y]
  exact ⟨Finset.sum_congr rfl fun z hz => by
      rw [Finset.mem_antidiagonal] at hz; rw [LinearMap.rTensor_tmul, (hφ _ (by omega) _).1],
    Finset.sum_congr rfl fun z hz => by
      rw [Finset.mem_antidiagonal] at hz; rw [LinearMap.rTensor_tmul, (hφ _ (by omega) _).2]⟩

theorem Hom.lTensor {F : OperatorFamily k V} {F' : OperatorFamily k U} {q : ℕ} {φ : V →ₗ[k] U} (hφ : F.Hom q F' φ) (G : OperatorFamily k W) :
    (tens G F).Hom q (tens G F') (LinearMap.lTensor W φ) := hom_of_tmul fun n hn v w => by
  rw [tens_X, tens_Y, map_sum, map_sum, LinearMap.lTensor_tmul, tens_X, tens_Y]
  exact ⟨Finset.sum_congr rfl fun z hz => by
      rw [Finset.mem_antidiagonal] at hz; rw [LinearMap.lTensor_tmul, (hφ _ (by omega) _).1],
    Finset.sum_congr rfl fun z hz => by
      rw [Finset.mem_antidiagonal] at hz; rw [LinearMap.lTensor_tmul, (hφ _ (by omega) _).2]⟩

theorem sum_assoc {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → ℕ → ℕ → M) :
    ∑ z ∈ Finset.antidiagonal n, ∑ y ∈ Finset.antidiagonal z.1, f y.1 y.2 z.2 =
      ∑ z ∈ Finset.antidiagonal n, ∑ y ∈ Finset.antidiagonal z.2, f z.1 y.1 y.2 := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x => ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩) (fun x => ⟨(x.1.1 + x.2.1, x.2.2), (x.1.1, x.2.1)⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h
    refine Finset.mem_sigma.2 ⟨Finset.mem_antidiagonal.2 ?_, Finset.mem_antidiagonal.2 ?_⟩ <;> dsimp only at * <;> omega
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h
    refine Finset.mem_sigma.2 ⟨Finset.mem_antidiagonal.2 ?_, Finset.mem_antidiagonal.2 ?_⟩ <;> dsimp only at * <;> omega
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h
    obtain ⟨h1, rfl⟩ := h; rfl
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h
    obtain ⟨h1, rfl⟩ := h; rfl
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ _; rfl

theorem hom_assoc (q : ℕ) (F : OperatorFamily k V) (G : OperatorFamily k W) (H : OperatorFamily k U) :
    (tens (tens F G) H).Hom q (tens F (tens G H)) (TensorProduct.assoc k V W U).toLinearMap := hom_of_tmul fun n _ t u => by
  induction t with
  | add x y hx hy => simp only [add_tmul, map_add, hx.1, hy.1, hx.2, hy.2, and_self]
  | tmul v w =>
    simp only [tens_X, tens_Y, LinearEquiv.coe_toLinearMap, TensorProduct.assoc_tmul, sum_tmul, tmul_sum, map_sum]
    exact ⟨sum_assoc n fun a b c => F.X a v ⊗ₜ[k] (G.X b w ⊗ₜ[k] H.X c u), sum_assoc n fun a b c => F.Y a v ⊗ₜ[k] (G.Y b w ⊗ₜ[k] H.Y c u)⟩

theorem Hom.symm {F : OperatorFamily k V} {G : OperatorFamily k W} {q : ℕ} (e : V ≃ₗ[k] W) (h : F.Hom q G e.toLinearMap) :
    G.Hom q F e.symm.toLinearMap := fun n hn w => by
  have := h n hn (e.symm w)
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at this ⊢
  rw [← this.1, ← this.2]; simp

/-! ### The relations for tensor products -/

theorem sum_choose_mul {M : Type*} [AddCommGroup M] [Module k M] (a b : ℕ) (f : ℕ → ℕ → M) :
    ∑ z ∈ Finset.antidiagonal a, ∑ y ∈ Finset.antidiagonal b,
      (((z.1 + y.1).choose z.1 : k) * ((z.2 + y.2).choose z.2 : k)) • f (z.1 + y.1) (z.2 + y.2) =
      ((a + b).choose a : k) • ∑ s ∈ Finset.antidiagonal (a + b), f s.1 s.2 := by
  have h1 : ∀ s ∈ Finset.antidiagonal (a + b), ((a + b).choose a : k) • f s.1 s.2 =
      ∑ z ∈ Finset.antidiagonal a, ((s.1.choose z.1 : k) * (s.2.choose z.2 : k)) • f s.1 s.2 := fun s hs => by
    rw [← Finset.sum_smul, ← Finset.mem_antidiagonal.1 hs, Nat.add_choose_eq]
    push_cast; rfl
  rw [Finset.smul_sum, Finset.sum_congr rfl h1]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [Finset.mem_antidiagonal] at hz
  refine (Finset.sum_of_injOn (fun y => (z.1 + y.1, z.2 + y.2)) ?_ ?_ ?_ (fun _ _ => rfl))
  · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢; omega
  · rintro ⟨c, d⟩ h
    simp only [Finset.mem_coe, Finset.mem_antidiagonal] at h ⊢; omega
  · rintro ⟨c, d⟩ h h'
    rw [Finset.mem_antidiagonal] at h
    dsimp only at h ⊢
    by_cases h2 : z.1 ≤ c ∧ z.2 ≤ d
    · refine absurd ⟨(c - z.1, d - z.2), ?_, ?_⟩ h'
      · simp only [Finset.mem_coe, Finset.mem_antidiagonal]; omega
      · ext <;> dsimp only <;> omega
    · rcases not_and_or.1 h2 with h3 | h3
      · rw [Nat.choose_eq_zero_of_lt (by omega : c < z.1)]; simp
      · rw [Nat.choose_eq_zero_of_lt (by omega : d < z.2)]; simp

theorem DividedPowerRelations.tens {F : OperatorFamily k V} {G : OperatorFamily k W} (hF : DividedPowerRelations F) (hG : DividedPowerRelations G) : DividedPowerRelations (tens F G) where
  X_zero v := by
    suffices h : (SL2Family.tens F G).X 0 = LinearMap.id by rw [h]; rfl
    refine TensorProduct.ext' fun v w => ?_
    rw [tens_X]; simp [hF.X_zero, hG.X_zero]
  Y_zero v := by
    suffices h : (SL2Family.tens F G).Y 0 = LinearMap.id by rw [h]; rfl
    refine TensorProduct.ext' fun v w => ?_
    rw [tens_Y]; simp [hF.Y_zero, hG.Y_zero]
  X_mul a b v := by
    suffices h : (SL2Family.tens F G).X a ∘ₗ (SL2Family.tens F G).X b = ((a + b).choose a : k) • (SL2Family.tens F G).X (a + b) from
      LinearMap.congr_fun h v
    refine TensorProduct.ext' fun v w => ?_
    rw [LinearMap.comp_apply, LinearMap.smul_apply, tens_X, tens_X, map_sum, ← sum_choose_mul a b fun i j => F.X i v ⊗ₜ[k] G.X j w,
      Finset.sum_comm]
    simp only [tens_X, hF.X_mul, hG.X_mul, smul_tmul_smul]
  Y_mul a b v := by
    suffices h : (SL2Family.tens F G).Y a ∘ₗ (SL2Family.tens F G).Y b = ((a + b).choose a : k) • (SL2Family.tens F G).Y (a + b) from
      LinearMap.congr_fun h v
    refine TensorProduct.ext' fun v w => ?_
    rw [LinearMap.comp_apply, LinearMap.smul_apply, tens_Y, tens_Y, map_sum, ← sum_choose_mul a b fun i j => F.Y i v ⊗ₜ[k] G.Y j w,
      Finset.sum_comm]
    simp only [tens_Y, hF.Y_mul, hG.Y_mul, smul_tmul_smul]

section one
variable {F : OperatorFamily k V} {G : OperatorFamily k W} (hF : DividedPowerRelations F) (hG : DividedPowerRelations G)
include hF hG

theorem tens_X_one (v : V) (w : W) : (tens F G).X 1 (v ⊗ₜ w) = F.X 1 v ⊗ₜ w + v ⊗ₜ G.X 1 w := by
  rw [tens_X, Finset.Nat.sum_antidiagonal_succ]; simp [hF.X_zero, hG.X_zero, add_comm]

theorem tens_Y_one (v : V) (w : W) : (tens F G).Y 1 (v ⊗ₜ w) = F.Y 1 v ⊗ₜ w + v ⊗ₜ G.Y 1 w := by
  rw [tens_Y, Finset.Nat.sum_antidiagonal_succ]; simp [hF.Y_zero, hG.Y_zero, add_comm]

theorem tens_h (v : V) (w : W) : (tens F G).h (v ⊗ₜ w) = F.h v ⊗ₜ w + v ⊗ₜ G.h w := by
  rw [OperatorFamily.h_apply, tens_X_one hF hG, tens_Y_one hF hG, map_add, map_add, tens_X_one hF hG, tens_X_one hF hG, tens_Y_one hF hG,
    tens_Y_one hF hG, OperatorFamily.h_apply, OperatorFamily.h_apply, sub_tmul, tmul_sub]
  abel

end one

theorem Lev.tens {p q : ℕ} [CharP k p] (hp : p.Prime) {F : OperatorFamily k V} {G : OperatorFamily k W} (hF : Lev p q F) (hG : Lev p q G) :
    Lev p q (tens F G) := by
  have hD := hF.dv.tens hG.dv
  have hsm : ∀ (n : ℕ) (z : ℕ × ℕ), z ∈ Finset.antidiagonal n → (2 * n : k) = 2 * z.1 + 2 * z.2 := fun n z hz => by
    rw [← Finset.mem_antidiagonal.1 hz]; push_cast; ring
  refine ⟨hD.X_zero, hD.Y_zero, hD.X_mul, hD.Y_mul, hF.le, fun n t => ?_, fun n t => ?_, fun n hn t => ?_, fun n hn t => ?_, fun t => ?_⟩
  · induction t with
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]; abel
    | tmul v w =>
      rw [tens_h hF.dv hG.dv, map_add, tens_X, tens_X, tens_X, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [tens_h hF.dv hG.dv, hF.h_X, hG.h_X, hsm n z hz, add_tmul, tmul_add, tmul_smul, ← smul_tmul']
      module
  · induction t with
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]; abel
    | tmul v w =>
      rw [tens_h hF.dv hG.dv, map_add, tens_Y, tens_Y, tens_Y, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [tens_h hF.dv hG.dv, hF.h_Y, hG.h_Y, hsm n z hz, sub_tmul, tmul_sub, tmul_smul, ← smul_tmul']
      module
  · induction t with
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]; abel
    | tmul v w =>
      rw [tens_Y_one hF.dv hG.dv, map_add, tens_X, tens_X, tens_X, tens_X, map_sum, map_sum]
      simp only [tens_Y_one hF.dv hG.dv, tens_h hF.dv hG.dv]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.Nat.sum_antidiagonal_succ (f := fun z => F.X z.1 (F.Y 1 v) ⊗ₜ[k] G.X z.2 w),
        Finset.Nat.sum_antidiagonal_succ (f := fun z => F.Y 1 (F.X z.1 v) ⊗ₜ[k] G.X z.2 w),
        Finset.Nat.sum_antidiagonal_succ' (f := fun z => F.X z.1 v ⊗ₜ[k] G.X z.2 (G.Y 1 w)),
        Finset.Nat.sum_antidiagonal_succ' (f := fun z => F.X z.1 v ⊗ₜ[k] G.Y 1 (G.X z.2 w))]
      have r1 : ∑ z ∈ Finset.antidiagonal n, F.X (z.1 + 1) (F.Y 1 v) ⊗ₜ[k] G.X z.2 w =
          ∑ z ∈ Finset.antidiagonal n, (F.Y 1 (F.X (z.1 + 1) v) + F.h (F.X z.1 v) - (z.1 : k) • F.X z.1 v) ⊗ₜ[k] G.X z.2 w :=
        Finset.sum_congr rfl fun z hz => by
          rw [Finset.mem_antidiagonal] at hz; rw [hF.relX _ (by omega)]
      have r2 : ∑ z ∈ Finset.antidiagonal n, F.X z.1 v ⊗ₜ[k] G.X (z.2 + 1) (G.Y 1 w) =
          ∑ z ∈ Finset.antidiagonal n, F.X z.1 v ⊗ₜ[k] (G.Y 1 (G.X (z.2 + 1) w) + G.h (G.X z.2 w) - (z.2 : k) • G.X z.2 w) :=
        Finset.sum_congr rfl fun z hz => by
          rw [Finset.mem_antidiagonal] at hz; rw [hG.relX _ (by omega)]
      simp only [r1, r2, hF.X_zero, hG.X_zero, sub_tmul, tmul_sub, add_tmul, tmul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have e2 : (n : k) • ∑ z ∈ Finset.antidiagonal n, F.X z.1 v ⊗ₜ[k] G.X z.2 w =
          ∑ z ∈ Finset.antidiagonal n, ((z.1 : k) • F.X z.1 v) ⊗ₜ[k] G.X z.2 w +
          ∑ z ∈ Finset.antidiagonal n, F.X z.1 v ⊗ₜ[k] ((z.2 : k) • G.X z.2 w) := by
        rw [← Finset.sum_add_distrib, Finset.smul_sum]
        refine Finset.sum_congr rfl fun z hz => ?_
        rw [tmul_smul, ← smul_tmul', ← add_smul, ← Nat.cast_add, Finset.mem_antidiagonal.1 hz]
      rw [e2]
      abel
  · induction t with
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]; abel
    | tmul v w =>
      rw [tens_X_one hF.dv hG.dv, tens_h hF.dv hG.dv, map_add, map_add, tens_Y, tens_Y, tens_Y, tens_Y, tens_Y, tens_Y, map_sum]
      simp only [tens_X_one hF.dv hG.dv]
      rw [Finset.sum_add_distrib, Finset.Nat.sum_antidiagonal_succ (f := fun z => F.X 1 (F.Y z.1 v) ⊗ₜ[k] G.Y z.2 w),
        Finset.Nat.sum_antidiagonal_succ (f := fun z => F.Y z.1 (F.X 1 v) ⊗ₜ[k] G.Y z.2 w),
        Finset.Nat.sum_antidiagonal_succ' (f := fun z => F.Y z.1 v ⊗ₜ[k] G.Y z.2 (G.X 1 w)),
        Finset.Nat.sum_antidiagonal_succ' (f := fun z => F.Y z.1 v ⊗ₜ[k] G.X 1 (G.Y z.2 w))]
      have r1 : ∑ z ∈ Finset.antidiagonal n, F.X 1 (F.Y (z.1 + 1) v) ⊗ₜ[k] G.Y z.2 w =
          ∑ z ∈ Finset.antidiagonal n, (F.Y (z.1 + 1) (F.X 1 v) + F.Y z.1 (F.h v) - (z.1 : k) • F.Y z.1 v) ⊗ₜ[k] G.Y z.2 w :=
        Finset.sum_congr rfl fun z hz => by
          rw [Finset.mem_antidiagonal] at hz; rw [hF.relY _ (by omega)]
      have r2 : ∑ z ∈ Finset.antidiagonal n, F.Y z.1 v ⊗ₜ[k] G.X 1 (G.Y (z.2 + 1) w) =
          ∑ z ∈ Finset.antidiagonal n, F.Y z.1 v ⊗ₜ[k] (G.Y (z.2 + 1) (G.X 1 w) + G.Y z.2 (G.h w) - (z.2 : k) • G.Y z.2 w) :=
        Finset.sum_congr rfl fun z hz => by
          rw [Finset.mem_antidiagonal] at hz; rw [hG.relY _ (by omega)]
      simp only [r1, r2, hF.Y_zero, hG.Y_zero, sub_tmul, tmul_sub, add_tmul, tmul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have e2 : (n : k) • ∑ z ∈ Finset.antidiagonal n, F.Y z.1 v ⊗ₜ[k] G.Y z.2 w =
          ∑ z ∈ Finset.antidiagonal n, ((z.1 : k) • F.Y z.1 v) ⊗ₜ[k] G.Y z.2 w +
          ∑ z ∈ Finset.antidiagonal n, F.Y z.1 v ⊗ₜ[k] ((z.2 : k) • G.Y z.2 w) := by
        rw [← Finset.sum_add_distrib, Finset.smul_sum]
        refine Finset.sum_congr rfl fun z hz => ?_
        rw [tmul_smul, ← smul_tmul', ← add_smul, ← Nat.cast_add, Finset.mem_antidiagonal.1 hz]
      rw [e2]
      abel
  · have hsum : (SL2Family.tens F G).h = TensorProduct.map F.h LinearMap.id + TensorProduct.map LinearMap.id G.h :=
      TensorProduct.ext' fun v w => by rw [tens_h hF.dv hG.dv]; rfl
    rcases subsingleton_or_nontrivial (V ⊗[k] W) with hs | hs
    · exact Subsingleton.elim _ _
    have : Fact p.Prime := ⟨hp⟩
    have : CharP (Module.End k (V ⊗[k] W)) p := charP_of_injective_algebraMap (algebraMap k _).injective p
    let A : Module.End k (V ⊗[k] W) := TensorProduct.map F.h LinearMap.id
    let B : Module.End k (V ⊗[k] W) := TensorProduct.map LinearMap.id G.h
    have hAB : Commute A B := TensorProduct.ext' fun v w => rfl
    have hA : A ^ p = A := by
      have : ∀ n (v : V) (w : W), (A ^ n) (v ⊗ₜ w) = (F.h ^ n) v ⊗ₜ w := fun n => by
        induction n with
        | zero => intro v w; simp
        | succ n ih => intro v w; rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ← ih]; rfl
      exact TensorProduct.ext' fun v w => by rw [this, hF.h_pow]; rfl
    have hB : B ^ p = B := by
      have : ∀ n (v : V) (w : W), (B ^ n) (v ⊗ₜ w) = v ⊗ₜ (G.h ^ n) w := fun n => by
        induction n with
        | zero => intro v w; simp
        | succ n ih => intro v w; rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ← ih]; rfl
      exact TensorProduct.ext' fun v w => by rw [this, hG.h_pow]; rfl
    rw [hsum]
    exact LinearMap.congr_fun ((add_pow_char_of_commute p hAB).trans (by rw [hA, hB])) t

/-! ### Families on which the first Frobenius kernel is trivial -/

/-- The family `X_{pn} = Gₙ`, and `X_m = 0` if `p ∤ m`. -/
noncomputable def flat (p : ℕ) (G : OperatorFamily k W) : OperatorFamily k W where
  X n := if p ∣ n then G.X (n / p) else 0
  Y n := if p ∣ n then G.Y (n / p) else 0

theorem flat_X_mul {p : ℕ} (hp : p.Prime) (G : OperatorFamily k W) (n : ℕ) : (flat p G).X (p * n) = G.X n := by
  simp [flat, Nat.mul_div_cancel_left n hp.pos]
theorem flat_Y_mul {p : ℕ} (hp : p.Prime) (G : OperatorFamily k W) (n : ℕ) : (flat p G).Y (p * n) = G.Y n := by
  simp [flat, Nat.mul_div_cancel_left n hp.pos]
theorem flat_X_of_not_dvd {p n : ℕ} (G : OperatorFamily k W) (h : ¬ p ∣ n) : (flat p G).X n = 0 := ite_eq_right h
theorem flat_Y_of_not_dvd {p n : ℕ} (G : OperatorFamily k W) (h : ¬ p ∣ n) : (flat p G).Y n = 0 := ite_eq_right h

theorem choose_mul_mul (k : Type*) [Field k] (p : ℕ) [CharP k p] (hp : p.Prime) (n m : ℕ) :
    ((p * n).choose (p * m) : k) = (n.choose m : k) := by
  have : Fact p.Prime := ⟨hp⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := p * n) (k := p * m) (p := p)
  rw [Nat.mul_mod_right, Nat.mul_mod_right, Nat.choose_self, Nat.mul_div_cancel_left _ hp.pos, Nat.mul_div_cancel_left _ hp.pos,
    one_mul] at h
  exact CharP.natCast_eq_natCast' k p h

theorem choose_eq_zero_of_not_dvd (k : Type*) [Field k] (p : ℕ) [CharP k p] (hp : p.Prime) (n m : ℕ) (h : ¬ p ∣ m) :
    ((p * n).choose m : k) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := p * n) (k := m) (p := p)
  rw [Nat.mul_mod_right, Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero fun h' => h (Nat.dvd_of_mod_eq_zero h')), zero_mul] at h1
  simpa using CharP.natCast_eq_natCast' k p h1

theorem lev_flat {p q : ℕ} [CharP k p] (hp : p.Prime) (hle : p ≤ q) {G : OperatorFamily k W} (hG : DividedPowerRelations G) : Lev p q (flat p G) := by
  have h1 : ¬ p ∣ 1 := fun h => hp.one_lt.ne' (Nat.dvd_one.1 h)
  have hX1 := flat_X_of_not_dvd G h1
  have hY1 := flat_Y_of_not_dvd G h1
  have hh : (flat p G).h = 0 := by rw [OperatorFamily.h, hX1, hY1]; simp
  have hn : ∀ n (T : W →ₗ[k] W), (¬ p ∣ n → T = 0) → ∀ v, (n : k) • T v = 0 := fun n T hT v => by
    by_cases h : p ∣ n
    · rw [(CharP.cast_eq_zero_iff k p n).2 h, zero_smul]
    · rw [hT h, LinearMap.zero_apply, smul_zero]
  have mulc : ∀ (T : ℕ → W →ₗ[k] W) (S : ℕ → W →ₗ[k] W), (∀ n, T (p * n) = S n) → (∀ n, ¬ p ∣ n → T n = 0) →
      (∀ a b v, S a (S b v) = ((a + b).choose a : k) • S (a + b) v) → ∀ a b v, T a (T b v) = ((a + b).choose a : k) • T (a + b) v := by
    intro T S h2 h3 h4 a b v
    by_cases hab : p ∣ a + b
    · by_cases ha : p ∣ a
      · obtain ⟨a, rfl⟩ := ha
        obtain ⟨b, rfl⟩ := (Nat.dvd_add_right ⟨a, rfl⟩).1 hab
        rw [← mul_add, h2, h2, h2, h4, choose_mul_mul k p hp]
      · obtain ⟨m, hm⟩ := hab
        rw [h3 a ha, hm, choose_eq_zero_of_not_dvd k p hp m a ha, zero_smul]; rfl
    · rw [h3 _ hab, LinearMap.zero_apply, smul_zero]
      by_cases ha : p ∣ a
      · have hb : ¬ p ∣ b := fun hb => hab (dvd_add ha hb)
        rw [h3 b hb, LinearMap.zero_apply, map_zero]
      · rw [h3 a ha, LinearMap.zero_apply]
  refine ⟨fun v => ?_, fun v => ?_, mulc _ G.X (flat_X_mul hp G) (fun _ => flat_X_of_not_dvd G) hG.X_mul,
    mulc _ G.Y (flat_Y_mul hp G) (fun _ => flat_Y_of_not_dvd G) hG.Y_mul, hle, fun n v => ?_, fun n v => ?_,
    fun n _ v => ?_, fun n _ v => ?_, fun v => ?_⟩
  · have := LinearMap.congr_fun (flat_X_mul hp G 0) v; rwa [mul_zero, hG.X_zero] at this
  · have := LinearMap.congr_fun (flat_Y_mul hp G 0) v; rwa [mul_zero, hG.Y_zero] at this
  · rw [hh, mul_smul, hn n _ (fun h => flat_X_of_not_dvd G h)]; simp
  · rw [hh, mul_smul, hn n _ (fun h => flat_Y_of_not_dvd G h)]; simp
  · rw [hh, hY1, hn n _ (fun h => flat_X_of_not_dvd G h)]; simp
  · rw [hh, hX1, hn n _ (fun h => flat_Y_of_not_dvd G h)]; simp
  · rw [hh, zero_pow hp.ne_zero]

/-- If the relations hold for all `n` then `[h, Xₙ] = 2n Xₙ` and `[h, Yₙ] = -2n Yₙ` follow. -/
theorem DividedPowerRelations.lev {p q : ℕ} (hle : p ≤ q) {F : OperatorFamily k V} (hF : DividedPowerRelations F)
    (relX : ∀ n v, F.X (n + 1) (F.Y 1 v) = F.Y 1 (F.X (n + 1) v) + F.h (F.X n v) - (n : k) • F.X n v)
    (relY : ∀ n v, F.X 1 (F.Y (n + 1) v) = F.Y (n + 1) (F.X 1 v) + F.Y n (F.h v) - (n : k) • F.Y n v)
    (h_pow : ∀ v, (F.h ^ p) v = F.h v) : Lev p q F := by
  have X_one_X : ∀ n v, F.X n (F.X 1 v) = ((n : k) + 1) • F.X (n + 1) v := fun n v => by
    rw [hF.X_mul, Nat.choose_succ_self_right]; push_cast; rfl
  have Y_one_Y : ∀ n v, F.Y 1 (F.Y n v) = ((n : k) + 1) • F.Y (n + 1) v := fun n v => by
    rw [hF.Y_mul, add_comm 1 n, Nat.choose_one_right]; push_cast; rfl
  refine ⟨hF.X_zero, hF.Y_zero, hF.X_mul, hF.Y_mul, hle, fun n v => ?_, fun n v => ?_, fun n _ => relX n, fun n _ => relY n, h_pow⟩
  · rcases n with _ | n
    · simp [hF.X_zero]
    have e1 := X_one_X (n + 1) (F.Y 1 v)
    rw [relX (n + 1)] at e1
    have e2 : F.X 1 (F.Y 1 v) = F.Y 1 (F.X 1 v) + F.h v := by rw [OperatorFamily.h_apply]; abel
    rw [e2, map_add, relX, X_one_X, X_one_X, map_smul, map_smul] at e1
    push_cast at e1 ⊢
    rw [← sub_eq_zero] at e1 ⊢
    rw [← neg_eq_zero, ← e1]
    module
  · rcases n with _ | n
    · simp [hF.Y_zero]
    rw [OperatorFamily.h_apply F (F.Y (n + 1) v), Y_one_Y, map_smul, relY, relY, map_sub, map_add, map_smul, Y_one_Y, Y_one_Y, Y_one_Y]
    push_cast
    module

end defs

end SL2Family
