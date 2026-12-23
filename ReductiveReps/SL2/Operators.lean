/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.SL2.Points
import ReductiveReps.SL2.Weights

/-!
# The operators of a module for a Frobenius kernel of `SL₂`

Let `ρ` be a comodule for the coordinate Hopf algebra of the Frobenius kernel of height `s`, and let `q = p ^ s`. The operators `Xₙ`, `Yₙ` are the
coefficients of `tⁿ` in the actions of the points `x(t)` and `y(t)`, where `t ^ q = 0`, and the projections to the weight spaces are the
coefficients of `zⁿ` in the action of `h(z)`, where `z ^ q = 1`.

* `SL2Frob.X_rel`, `SL2Frob.Y_rel`: `X_a X_b = C(a + b, a) X_{a+b}`, and likewise for `Y`;
* `SL2Frob.pf_mul`, `SL2Frob.pf_sum`: the projections to the weight spaces are orthogonal idempotents with sum `1`;
* `SL2Frob.X_pf`, `SL2Frob.Y_pf`: `Xₙ` raises the weight by `2n`, and `Yₙ` lowers it by `2n`.
-/

open TensorProduct SL2Family

universe u

namespace AlgebraicGeometry

namespace GroupScheme

/-! The auxiliary results are in the namespace `SL2Frob`. -/

namespace SL2Frob

open SL2

open Comodule

section functionals
variable {k R R' : Type*} [Field k] [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']

/-- The functional `x ⊗ y ↦ c(x) c'(y)`. -/
noncomputable def dd (c : R →ₗ[k] k) (c' : R' →ₗ[k] k) : R ⊗[k] R' →ₗ[k] k := LinearMap.mul' k k ∘ₗ TensorProduct.map c c'

theorem dd_tmul (c : R →ₗ[k] k) (c' : R' →ₗ[k] k) (x : R) (y : R') : dd c c' (x ⊗ₜ y) = c x * c' y := by simp [dd]

theorem dd_mul (c : R →ₗ[k] k) (c' : R' →ₗ[k] k) (x : R) (y : R') : dd c c' (x ⊗ₜ 1 * 1 ⊗ₜ y) = c x * c' y := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, dd_tmul]

theorem inl_pow (x : R) (n : ℕ) : (x ⊗ₜ[k] (1 : R')) ^ n = (x ^ n) ⊗ₜ 1 := by rw [Algebra.TensorProduct.tmul_pow, one_pow]

theorem inr_pow (y : R') (n : ℕ) : ((1 : R) ⊗ₜ[k] y) ^ n = 1 ⊗ₜ (y ^ n) := by rw [Algebra.TensorProduct.tmul_pow, one_pow]

theorem acR_dd {A V : Type*} [CommRing A] [HopfAlgebra k A] [AddCommGroup V] [Module k V] (ρ : Comodule k A V) (c : R →ₗ[k] k) (c' : R' →ₗ[k] k)
    (n : ℕ) (f g : ℕ → A →ₗ[k] k) (x : R) (y : R') :
    ρ.acR (dd c c') ((∑ i ∈ Finset.range n, sm (f i) ((x ⊗ₜ[k] (1 : R')) ^ i)) * ∑ j ∈ Finset.range n, sm (g j) (((1 : R) ⊗ₜ[k] y) ^ j)) =
      (∑ i ∈ Finset.range n, c (x ^ i) • ρ.ac (f i)) * ∑ j ∈ Finset.range n, c' (y ^ j) • ρ.ac (g j) := by
  rw [acR_sum₂, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [inl_pow, inr_pow, dd_mul, smul_mul_smul_comm]

end functionals

/-- `C(M, e)` depends only on `M` modulo `q` if `e < q = p ^ s`. -/
theorem choose_congr {k : Type*} [Field k] {p : ℕ} (hp : p.Prime) [CharP k p] {s e : ℕ} (he : e < p ^ s) {M N : ℕ}
    (h : (M : ℤ) ≡ N [ZMOD (p ^ s : ℕ)]) : (M.choose e : k) = N.choose e := by
  have h1 : ∀ M, ((M + p ^ s).choose e : k) = M.choose e := fun M => by
    rw [Nat.add_choose_eq, Nat.cast_sum, Finset.sum_eq_single (e, 0)]
    · simp
    · rintro ⟨i, j⟩ hij hne
      rw [Finset.mem_antidiagonal] at hij
      dsimp only at hij ⊢
      have hj : j ≠ 0 := by rintro rfl; exact hne (by rw [← hij, add_zero])
      rw [Nat.cast_mul, (CharP.cast_eq_zero_iff k p _).2 (hp.dvd_choose_pow hj (by omega)), mul_zero]
    · intro h; simp at h
  have h2 : ∀ r M, ((M + p ^ s * r).choose e : k) = M.choose e := fun r => by
    induction r with
    | zero => intro M; simp
    | succ r ih => intro M; rw [mul_add, mul_one, ← add_assoc, h1, ih]
  have h3 : ∀ {M N : ℕ}, M ≤ N → (M : ℤ) ≡ N [ZMOD (p ^ s : ℕ)] → (M.choose e : k) = N.choose e := fun {M N} hle h => by
    obtain ⟨r, hr⟩ := (Nat.modEq_iff_dvd' hle).1 (Int.natCast_modEq_iff.1 h)
    rw [← h2 r M, ← hr, Nat.add_sub_cancel' hle]
  rcases le_total M N with hle | hle
  · exact h3 hle h
  · exact (h3 hle h.symm).symm

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {s : ℕ}

omit [CharP k p] in
theorem xf_eq_zero {n : ℕ} (hn : p ^ s ≤ n) : xf k p s n = 0 := by
  rw [xf, c0, cf_eq_zero _ (ne0 k p s) (by rwa [deg0]), LinearMap.zero_comp]

omit [CharP k p] in
theorem yf_eq_zero {n : ℕ} (hn : p ^ s ≤ n) : yf k p s n = 0 := by
  rw [yf, c0, cf_eq_zero _ (ne0 k p s) (by rwa [deg0]), LinearMap.zero_comp]

variable {V : Type*} [AddCommGroup V] [Module k V] (ρ : Comodule k (FrobHopf k p s) V)

theorem ac_zero : ρ.ac 0 = 0 := by simpa using ac_smul ρ 0 0

theorem sum_c0 {n : ℕ} (hn : n < p ^ s) (f : ℕ → FrobHopf k p s →ₗ[k] k) :
    ∑ i ∈ Finset.range (p ^ s), c0 k p s n (AdjoinRoot.root _ ^ i) • ρ.ac (f i) = ρ.ac (f n) := by
  rw [Finset.sum_eq_single n, c0_pow hn, ite_eq_left rfl, one_smul]
  · intro i _ hi; rw [c0_pow hn, ite_eq_right hi.symm, zero_smul]
  · intro h; exact absurd (Finset.mem_range.2 hn) h

theorem sum_c1 (μ : ℤ) : ∑ i ∈ Finset.range (p ^ s), c1 k p s μ (AdjoinRoot.root _ ^ i) • ρ.ac (pf k p s i) = ρ.ac (pf k p s μ) := by
  have h : ρ.acR (c1 k p s μ) (lp (hp k _ (root1 k p s))) = ρ.ac (pf k p s μ) := rfl
  rw [← h, hp_eq_sum, acR_sum]

/-! ### The relations -/

/-- The relation for divided powers, from `x(t) x(u) = x(t + u)`. -/
theorem add_rel (f : ℕ → FrobHopf k p s →ₗ[k] k) (hz : ∀ n, p ^ s ≤ n → f n = 0)
    (h : (∑ i ∈ Finset.range (p ^ s), sm (f i) ((AdjoinRoot.root _ ⊗ₜ[k] (1 : T0 k p s) : T0 k p s ⊗[k] T0 k p s) ^ i)) *
      ∑ i ∈ Finset.range (p ^ s), sm (f i) (((1 : T0 k p s) ⊗ₜ[k] AdjoinRoot.root _ : T0 k p s ⊗[k] T0 k p s) ^ i) =
      ∑ i ∈ Finset.range (p ^ s), sm (f i) ((AdjoinRoot.root _ ⊗ₜ[k] (1 : T0 k p s) + (1 : T0 k p s) ⊗ₜ[k] AdjoinRoot.root _ :
        T0 k p s ⊗[k] T0 k p s) ^ i)) (a b : ℕ) :
    ρ.ac (f a) * ρ.ac (f b) = ((a + b).choose a : k) • ρ.ac (f (a + b)) := by
  rcases le_or_gt (p ^ s) a with ha | ha
  · rw [hz a ha, hz (a + b) (by omega), ac_zero, zero_mul, smul_zero]
  rcases le_or_gt (p ^ s) b with hb | hb
  · rw [hz b hb, hz (a + b) (by omega), ac_zero, mul_zero, smul_zero]
  have h1 := congrArg (ρ.acR (dd (c0 k p s a) (c0 k p s b))) h
  rw [acR_dd, sum_c0 ρ ha, sum_c0 ρ hb, acR_sum] at h1
  have hc : ∀ n, dd (c0 k p s a) (c0 k p s b) ((AdjoinRoot.root _ ⊗ₜ[k] (1 : T0 k p s) + (1 : T0 k p s) ⊗ₜ[k] AdjoinRoot.root _ :
      T0 k p s ⊗[k] T0 k p s) ^ n) = if n = a + b then ((a + b).choose a : k) else 0 := by
    intro n
    rw [add_pow, map_sum]
    have e : ∀ m, dd (c0 k p s a) (c0 k p s b) ((AdjoinRoot.root _ ⊗ₜ[k] (1 : T0 k p s) : T0 k p s ⊗[k] T0 k p s) ^ m *
        ((1 : T0 k p s) ⊗ₜ[k] AdjoinRoot.root _ : T0 k p s ⊗[k] T0 k p s) ^ (n - m) * (n.choose m : T0 k p s ⊗[k] T0 k p s)) =
        if a = m ∧ b = n - m then (n.choose m : k) else 0 := fun m => by
      rw [← nsmul_eq_mul', map_nsmul, inl_pow, inr_pow, dd_mul, c0_pow ha, c0_pow hb, nsmul_eq_mul]
      split_ifs <;> simp_all
    simp only [e]
    split_ifs with hn
    · rw [Finset.sum_eq_single a, ite_eq_left ⟨rfl, by omega⟩, hn]
      · intro m _ hm; exact ite_eq_right fun h => hm h.1.symm
      · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
    · refine Finset.sum_eq_zero fun m hm => ite_eq_right fun h => hn ?_
      rw [Finset.mem_range] at hm; omega
  simp only [hc] at h1
  rw [h1]
  rcases le_or_gt (p ^ s) (a + b) with hab | hab
  · rw [hz _ hab, ac_zero, smul_zero]
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [Finset.mem_range] at hn
    rw [ite_eq_right (by omega), zero_smul]
  · rw [Finset.sum_eq_single (a + b), ite_eq_left rfl]
    · intro n _ hn; rw [ite_eq_right hn, zero_smul]
    · intro h; exact absurd (Finset.mem_range.2 hab) h

omit [Fact p.Prime] [CharP k p] in
private theorem tz : (AdjoinRoot.root _ ⊗ₜ[k] (1 : T0 k p s) : T0 k p s ⊗[k] T0 k p s) ^ p ^ s = 0 := by rw [inl_pow, root0, zero_tmul]
omit [Fact p.Prime] [CharP k p] in
private theorem uz : ((1 : T0 k p s) ⊗ₜ[k] AdjoinRoot.root _ : T0 k p s ⊗[k] T0 k p s) ^ p ^ s = 0 := by rw [inr_pow, root0, tmul_zero]

theorem X_rel (a b : ℕ) : ρ.ac (xf k p s a) * ρ.ac (xf k p s b) = ((a + b).choose a : k) • ρ.ac (xf k p s (a + b)) := by
  refine add_rel ρ _ (fun n => xf_eq_zero) ?_ a b
  have h : (AdjoinRoot.root _ ⊗ₜ[k] (1 : T0 k p s) + (1 : T0 k p s) ⊗ₜ[k] AdjoinRoot.root _ : T0 k p s ⊗[k] T0 k p s) ^ p ^ s = 0 := by
    rw [add_pow_q (k := k) p s, tz, uz, add_zero]
  rw [← xp_eq_sum _ tz, ← xp_eq_sum _ uz, ← xp_eq_sum _ h, ← lp_mul, xp_mul]

theorem Y_rel (a b : ℕ) : ρ.ac (yf k p s a) * ρ.ac (yf k p s b) = ((a + b).choose a : k) • ρ.ac (yf k p s (a + b)) := by
  refine add_rel ρ _ (fun n => yf_eq_zero) ?_ a b
  have h : (AdjoinRoot.root _ ⊗ₜ[k] (1 : T0 k p s) + (1 : T0 k p s) ⊗ₜ[k] AdjoinRoot.root _ : T0 k p s ⊗[k] T0 k p s) ^ p ^ s = 0 := by
    rw [add_pow_q (k := k) p s, tz, uz, add_zero]
  rw [← yp_eq_sum _ tz, ← yp_eq_sum _ uz, ← yp_eq_sum _ h, ← lp_mul, yp_mul]

theorem acR_one : ρ.acR (LinearMap.id : k →ₗ[k] k) (lp 1) = 1 := ρ.ac_counit

theorem X_zero : ρ.ac (xf k p s 0) = 1 := by
  have h0 := zero_pow (M₀ := k) (q_pos p s).ne'
  rw [← acR_one ρ, ← xp_zero h0, xp_eq_sum, acR_sum, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_range.2 (q_pos p s)) h

theorem Y_zero : ρ.ac (yf k p s 0) = 1 := by
  have h0 := zero_pow (M₀ := k) (q_pos p s).ne'
  rw [← acR_one ρ, ← yp_zero h0, yp_eq_sum, acR_sum, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_range.2 (q_pos p s)) h

theorem pf_sum : ∑ i ∈ Finset.range (p ^ s), ρ.ac (pf k p s i) = 1 := by
  rw [← acR_one ρ, ← hp_one (p := p) (s := s) (one_pow _), hp_eq_sum, acR_sum]
  simp

theorem pf_mul (μ ν : ℤ) : ρ.ac (pf k p s μ) * ρ.ac (pf k p s ν) = if μ ≡ ν [ZMOD (p ^ s : ℕ)] then ρ.ac (pf k p s ν) else 0 := by
  have h1 : (AdjoinRoot.root _ ⊗ₜ[k] (1 : T1 k p s) : T1 k p s ⊗[k] T1 k p s) ^ p ^ s = 1 := by rw [inl_pow, root1]; rfl
  have h2 : ((1 : T1 k p s) ⊗ₜ[k] AdjoinRoot.root _ : T1 k p s ⊗[k] T1 k p s) ^ p ^ s = 1 := by rw [inr_pow, root1]; rfl
  have h := congrArg (fun g => ρ.acR (dd (c1 k p s μ) (c1 k p s ν)) (lp g)) (hp_mul (k := k) (p := p) (s := s) _ _ h1 h2 (by rw [mul_pow, h1, h2, one_mul]))
  rw [lp_mul, hp_eq_sum, hp_eq_sum, hp_eq_sum, acR_dd, sum_c1, sum_c1, acR_sum] at h
  rw [h]
  split_ifs with hm
  · rw [← sum_c1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, inl_pow, inr_pow, dd_mul, c1_congr hm, c1_pow]
    split_ifs <;> simp
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [mul_pow, inl_pow, inr_pow, dd_mul, c1_pow, c1_pow]
    by_cases hi : (i : ℤ) ≡ μ [ZMOD (p ^ s : ℕ)]
    · rw [ite_eq_right (c := (i : ℤ) ≡ ν [ZMOD (p ^ s : ℕ)]) fun h' => hm (hi.symm.trans h'), mul_zero, zero_smul]
    · rw [ite_eq_right hi, zero_mul, zero_smul]

theorem X_pf (n : ℕ) (a : ℤ) : ρ.ac (xf k p s n) * ρ.ac (pf k p s a) = ρ.ac (pf k p s (a + 2 * n)) * ρ.ac (xf k p s n) := by
  rcases le_or_gt (p ^ s) n with hn | hn
  · rw [xf_eq_zero hn, ac_zero, zero_mul, mul_zero]
  have h1 : (AdjoinRoot.root _ ⊗ₜ[k] (1 : T0 k p s) : T1 k p s ⊗[k] T0 k p s) ^ p ^ s = 1 := by rw [inl_pow, root1]; rfl
  have h2 : ((1 : T1 k p s) ⊗ₜ[k] AdjoinRoot.root _ : T1 k p s ⊗[k] T0 k p s) ^ p ^ s = 0 := by rw [inr_pow, root0, tmul_zero]
  have h := congrArg (fun g => ρ.acR (dd (c1 k p s (a + 2 * n)) (c0 k p s n)) (lp g))
    (hp_xp (k := k) (p := p) (s := s) _ _ h1 h2 (by rw [mul_pow, h2, mul_zero]))
  rw [lp_mul, lp_mul, hp_eq_sum, xp_eq_sum, xp_eq_sum, acR_dd, sum_c1, sum_c0 ρ hn, acR_sum₂] at h
  rw [h, Finset.sum_eq_single n, ← sum_c1 ρ a, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, ← pow_mul, mul_right_comm, ← pow_add, inl_pow, inr_pow, dd_mul, c0_pow hn, ite_eq_left rfl, mul_one, mul_smul_comm, c1_pow, c1_pow]
    congr 1
    refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    · have := h.add_right (2 * n : ℤ); push_cast; rwa [add_comm]
    · refine Int.ModEq.add_right_cancel' (2 * n : ℤ) ?_; push_cast at h; rwa [add_comm]
  · intro j _ hj
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [mul_pow, ← pow_mul, mul_right_comm, ← pow_add, inl_pow, inr_pow, dd_mul, c0_pow hn, ite_eq_right hj.symm, mul_zero, zero_smul]
  · intro h; exact absurd (Finset.mem_range.2 hn) h

theorem Y_pf (n : ℕ) (a : ℤ) : ρ.ac (yf k p s n) * ρ.ac (pf k p s a) = ρ.ac (pf k p s (a - 2 * n)) * ρ.ac (yf k p s n) := by
  rcases le_or_gt (p ^ s) n with hn | hn
  · rw [yf_eq_zero hn, ac_zero, zero_mul, mul_zero]
  have h1 : (AdjoinRoot.root _ ⊗ₜ[k] (1 : T0 k p s) : T1 k p s ⊗[k] T0 k p s) ^ p ^ s = 1 := by rw [inl_pow, root1]; rfl
  have h2 : ((1 : T1 k p s) ⊗ₜ[k] AdjoinRoot.root _ : T1 k p s ⊗[k] T0 k p s) ^ p ^ s = 0 := by rw [inr_pow, root0, tmul_zero]
  have h := congrArg (fun g => ρ.acR (dd (c1 k p s (a - 2 * n)) (c0 k p s n)) (lp g))
    (hp_yp (k := k) (p := p) (s := s) _ _ h1 h2 (by rw [mul_pow, h2, mul_zero]))
  rw [lp_mul, lp_mul, hp_eq_sum, yp_eq_sum, yp_eq_sum, acR_dd, sum_c1, sum_c0 ρ hn, acR_sum₂] at h
  have hM : ∀ i : ℕ, (((p ^ s - 1) * (2 * n) + i : ℕ) : ℤ) ≡ i - 2 * n [ZMOD (p ^ s : ℕ)] := fun i => by
    refine (Int.modEq_iff_dvd.2 ⟨2 * n, ?_⟩).symm
    push_cast [Nat.cast_sub (q_pos p s)]; ring
  rw [h, Finset.sum_eq_single n, ← sum_c1 ρ a, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_right_comm, ← pow_add, inl_pow, inr_pow, dd_mul, c0_pow hn, ite_eq_left rfl, mul_one, mul_smul_comm,
      c1_pow, c1_pow]
    congr 1
    refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    · exact (hM i).trans (h.sub_right _)
    · have := ((hM i).symm.trans h).add_right (2 * n : ℤ); rwa [sub_add_cancel, sub_add_cancel] at this
  · intro j _ hj
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_right_comm, ← pow_add, inl_pow, inr_pow, dd_mul, c0_pow hn, ite_eq_right hj.symm, mul_zero, zero_smul]
  · intro h; exact absurd (Finset.mem_range.2 hn) h

end SL2Frob

end GroupScheme

end AlgebraicGeometry
