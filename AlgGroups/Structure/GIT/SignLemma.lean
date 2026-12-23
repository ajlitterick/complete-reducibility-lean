/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Integral linear forms with prescribed signs

* `exists_addMonoidHom_pos`: let `P` be a set of nonzero elements of a finitely generated free abelian group `X`, closed under addition. For every finite subset `S`
  of `P` there is a homomorphism `y : X → ℤ` which is positive on `S`.
* `exists_addMonoidHom_of_valuationSubring`: let `v : X → Kˣ` be a homomorphism to the units of a field with a valuation ring `V`. For every finite `S ⊆ X` there is
  a homomorphism `y : X → ℤ` with `y s = 0` if `v s` is a unit of `V`, and `y s > 0` if `s ∈ S` and `v s` lies in the maximal ideal of `V`.
-/

namespace AlgebraicGeometry
namespace GroupScheme

/-- **Gordan's alternative** for a set `P` closed under addition which does not contain `0`. -/
theorem exists_addMonoidHom_pos {X : Type*} [AddCommGroup X] [Module.Free ℤ X] {P : X → Prop} (h0 : ¬ P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    {ι : Type*} (S : Finset ι) : ∀ f : ι → X, (∀ i ∈ S, P (f i)) → ∃ y : X →+ ℤ, ∀ i ∈ S, 0 < y (f i) := by
  classical
  have hsmul : ∀ (n : ℕ) x, P x → P ((n + 1) • x) := fun n x hx => by
    induction n with
    | zero => rwa [zero_add, one_smul]
    | succ n ih => rw [succ_nsmul]; exact hadd _ _ ih hx
  have hz : ∀ (n : ℤ) x, 0 < n → P x → P (n • x) := fun n x hn hx => by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m + 1 : ℕ) := ⟨(n - 1).toNat, by omega⟩
    rw [natCast_zsmul]; exact hsmul m x hx
  induction S using Finset.induction_on with
  | empty => exact fun f _ => ⟨0, by simp⟩
  | insert j S hj ih =>
    intro f hf
    obtain ⟨y₁, h1⟩ := ih f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hPj := hf j (Finset.mem_insert_self j S)
    -- a common bound
    obtain ⟨L, hL0, hL⟩ : ∃ L : ℤ, 0 < L ∧ ∀ i ∈ S, y₁ (f i) < L := by
      refine ⟨1 + ∑ i ∈ S, y₁ (f i), by have := Finset.sum_nonneg fun i hi => (h1 i hi).le; omega, fun i hi => ?_⟩
      have := Finset.single_le_sum (fun i hi => (h1 i hi).le) hi
      omega
    rcases lt_trichotomy (y₁ (f j)) 0 with hlt | heq | hgt
    · obtain ⟨m, hm'⟩ : ∃ m, m = -y₁ (f j) := ⟨_, rfl⟩
      have hm : 0 < m := by omega
      obtain ⟨y₂, h2⟩ := ih (fun i => m • f i + y₁ (f i) • f j) fun i hi =>
        hadd _ _ (hz _ _ hm (hf i (Finset.mem_insert_of_mem hi))) (hz _ _ (h1 i hi) hPj)
      refine ⟨(m * L) • y₂ + (L * y₂ (f j) - 1) • y₁, fun i hi => ?_⟩
      have e1 : ∀ x, ((m * L) • y₂ + (L * y₂ (f j) - 1) • y₁) x = m * L * y₂ x + (L * y₂ (f j) - 1) * y₁ x := fun x => by
        simp [AddMonoidHom.add_apply]
      have h6 : y₁ (f j) = -m := by omega
      rw [e1]
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [h6]; nlinarith
      · have h3 := h2 i hi
        rw [map_add, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul] at h3
        have h4 := h1 i hi
        have h5 := hL i hi
        have h7 : 0 < m * (m * L * y₂ (f i) + (L * y₂ (f j) - 1) * y₁ (f i)) := by
          have e2 : m * (m * L * y₂ (f i) + (L * y₂ (f j) - 1) * y₁ (f i)) = m * (L * (m * y₂ (f i) + y₁ (f i) * y₂ (f j)) - y₁ (f i)) := by ring
          rw [e2]
          refine mul_pos hm ?_
          nlinarith
        exact pos_of_mul_pos_right h7 hm.le
    · have hne : f j ≠ 0 := fun h => h0 (h ▸ hPj)
      obtain ⟨g, hg⟩ : ∃ g : Module.Dual ℤ X, g (f j) ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hne ((Module.forall_dual_apply_eq_zero_iff ℤ _).1 hcon)
      let y' : X →+ ℤ := (g (f j)).sign • g.toAddMonoidHom
      have hy' : 0 < y' (f j) := by
        change 0 < (g (f j)).sign * g (f j)
        rw [Int.sign_mul_self_eq_natAbs]; exact_mod_cast Int.natAbs_pos.2 hg
      obtain ⟨M, hM⟩ : ∃ M : ℤ, ∀ i ∈ S, |y' (f i)| < M := by
        refine ⟨1 + ∑ i ∈ S, |y' (f i)|, fun i hi => ?_⟩
        have := Finset.single_le_sum (f := fun i => |y' (f i)|) (fun i _ => abs_nonneg _) hi
        omega
      refine ⟨M • y₁ + y', fun i hi => ?_⟩
      rw [show (M • y₁ + y') (f i) = M * y₁ (f i) + y' (f i) by simp [AddMonoidHom.add_apply]]
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [heq, mul_zero, zero_add]; exact hy'
      · have h3 := h1 i hi
        have h4 := hM i hi
        have h5 := neg_abs_le (y' (f i))
        have h6 := abs_nonneg (y' (f i))
        nlinarith
    · refine ⟨y₁, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact hgt
      · exact h1 i hi

/-- **Integral forms with the signs of a valuation.** -/
theorem exists_addMonoidHom_of_valuationSubring {X : Type*} [AddCommGroup X] [Module.Finite ℤ X] {K : Type*} [Field K] (V : ValuationSubring K)
    (v : Multiplicative X →* K) (S : Finset X) : ∃ y : X →+ ℤ, (∀ s, V.valuation (v (.ofAdd s)) = 1 → y s = 0) ∧
      ∀ s ∈ S, V.valuation (v (.ofAdd s)) < 1 → 0 < y s := by
  classical
  have h1 : ∀ s, v (.ofAdd s) * v (.ofAdd (-s)) = 1 := fun s => by rw [← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, map_one]
  have hinv : ∀ s, v (.ofAdd (-s)) = (v (.ofAdd s))⁻¹ := fun s => eq_inv_of_mul_eq_one_right (h1 s)
  let Z : Submodule ℤ X := AddSubgroup.toIntSubmodule
    { carrier := {s | V.valuation (v (.ofAdd s)) = 1}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        rw [Set.mem_ofPred_eq] at ha hb ⊢
        rw [ofAdd_add, map_mul, map_mul, ha, hb, one_mul]
      neg_mem' := fun {a} ha => by
        rw [Set.mem_ofPred_eq] at ha ⊢
        rw [hinv, map_inv₀, ha, inv_one] }
  have hZ : ∀ s, s ∈ Z ↔ V.valuation (v (.ofAdd s)) = 1 := fun s => Iff.rfl
  have hpow : ∀ (n : ℕ) s, v (.ofAdd (n • s)) = v (.ofAdd s) ^ n := fun n s => by rw [ofAdd_nsmul, map_pow]
  have hsat : ∀ (n : ℕ) s, n ≠ 0 → n • s ∈ Z → s ∈ Z := fun n s hn h => by
    rw [hZ, hpow, map_pow] at h
    exact (pow_eq_one_iff.1 h).resolve_right hn
  have htf : ∀ (n : ℤ) (x : X ⧸ Z), n ≠ 0 → n • x = 0 → x = 0 := fun n x hn hx => by
    obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective Z x
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hx
    rw [Submodule.Quotient.mk_eq_zero]
    refine hsat n.natAbs s (Int.natAbs_ne_zero.2 hn) ?_
    rcases Int.natAbs_eq n with h | h
    · rw [h, natCast_zsmul] at hx; exact hx
    · rw [h, neg_smul, natCast_zsmul, neg_mem_iff] at hx; exact hx
  have : Module.IsTorsionFree ℤ (X ⧸ Z) := Module.IsTorsionFree.of_smul_eq_zero fun n x h => or_iff_not_imp_left.2 fun hn => htf n x hn h
  have : Module.Free ℤ (X ⧸ Z) := Module.free_of_finite_type_torsion_free'
  let P : X ⧸ Z → Prop := fun x => ∃ s, Submodule.Quotient.mk s = x ∧ V.valuation (v (.ofAdd s)) < 1
  have hP0 : ¬ P 0 := by
    rintro ⟨s, hs, hlt⟩
    rw [Submodule.Quotient.mk_eq_zero, hZ] at hs
    exact hlt.ne hs
  have hPadd : ∀ x y, P x → P y → P (x + y) := by
    rintro _ _ ⟨s, rfl, hs⟩ ⟨t, rfl, ht⟩
    exact ⟨s + t, rfl, by rw [ofAdd_add, map_mul, map_mul]; exact (mul_le_of_le_one_right' ht.le).trans_lt hs⟩
  obtain ⟨y, hy⟩ := exists_addMonoidHom_pos hP0 hPadd (S.filter fun s => V.valuation (v (.ofAdd s)) < 1) Submodule.Quotient.mk
    fun s hs => ⟨s, rfl, (Finset.mem_filter.1 hs).2⟩
  refine ⟨y.comp Z.mkQ.toAddMonoidHom, fun s hs => ?_, fun s hs hlt => hy s (Finset.mem_filter.2 ⟨hs, hlt⟩)⟩
  change y (Submodule.Quotient.mk s) = 0
  rw [(Submodule.Quotient.mk_eq_zero Z).2 ((hZ s).2 hs), map_zero]

end GroupScheme
end AlgebraicGeometry
