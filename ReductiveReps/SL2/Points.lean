/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Foundations.SL2Frobenius
import ReductiveReps.SL2.Functionals

/-!
# Points of a Frobenius kernel of `SL₂`

Let `q = p ^ s`. The Frobenius kernel of height `s` has the points `x(t)`, `y(t)` for `t ^ q = 0` and `h(z)` for `z ^ q = 1`.

* `SL2Frob.xp`, `SL2Frob.yp`, `SL2Frob.hp`: these points, with the relations between them. The main one is `SL2Frob.xp_yp`:
  `x(t) y(u) = y(u / (1 + tu)) x(t (1 + tu)) h(1 + tu)`;
* `SL2Frob.xf`, `SL2Frob.yf`, `SL2Frob.pf`: the functionals on the coordinate algebra given by the coefficients of `tⁿ` and `z ^ μ`;
* `SL2Frob.xp_eq_sum`, `SL2Frob.yp_eq_sum`, `SL2Frob.hp_eq_sum`: the points are the sums of these functionals times `tⁿ` and `zⁿ`.
-/

open TensorProduct

universe u

namespace AlgebraicGeometry

namespace GroupScheme

/-! The auxiliary results are in the namespace `SL2Frob`. -/

namespace SL2Frob

open SL2

open Comodule

section points
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {s : ℕ} {R : Type*} [CommRing R] [Algebra k R]

omit [CharP k p] in
variable (p s) in
theorem q_pos : 0 < p ^ s := pow_pos (Fact.out : p.Prime).pos s

variable (k) in
/-- The point given by a matrix. -/
noncomputable def pt (a b c d : R) (h : a * d - b * c = 1) (ha : a ^ p ^ s = 1) (hb : b ^ p ^ s = 0) (hc : c ^ p ^ s = 0) (hd : d ^ p ^ s = 1) :
    WithConv (FrobHopf k p s →ₐ[k] R) :=
  WithConv.toConv (frobLift !![a, b; c, d] (by rw [Matrix.det_fin_two_of, h]) (by
    intro i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]))

omit [Fact p.Prime] [CharP k p] in
theorem pt_apply (a b c d : R) (h : a * d - b * c = 1) (ha : a ^ p ^ s = 1) (hb : b ^ p ^ s = 0) (hc : c ^ p ^ s = 0) (hd : d ^ p ^ s = 1)
    (i j : Fin 2) : pt k a b c d h ha hb hc hd (fcoord k p s i j) = !![a, b; c, d] i j :=
  frobLift_fcoord _ _ (by intro i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]) i j

omit [Fact p.Prime] [CharP k p] in
theorem pt_ext {f g : WithConv (FrobHopf k p s →ₐ[k] R)} (h : ∀ i j, f (fcoord k p s i j) = g (fcoord k p s i j)) : f = g :=
  WithConv.ofConv_injective (frob_algHom_ext h)

variable (k) in
/-- The point `x(t)`. -/
noncomputable def xp (t : R) (ht : t ^ p ^ s = 0) : WithConv (FrobHopf k p s →ₐ[k] R) :=
  pt k 1 t 0 1 (by ring) (one_pow _) ht (zero_pow (q_pos p s).ne') (one_pow _)

variable (k) in
/-- The point `y(t)`. -/
noncomputable def yp (t : R) (ht : t ^ p ^ s = 0) : WithConv (FrobHopf k p s →ₐ[k] R) :=
  pt k 1 0 t 1 (by ring) (one_pow _) (zero_pow (q_pos p s).ne') ht (one_pow _)

omit [CharP k p] in
theorem mul_inv_q {z : R} (hz : z ^ p ^ s = 1) : z * z ^ (p ^ s - 1) = 1 := by
  rw [← pow_succ', Nat.sub_add_cancel (q_pos p s), hz]

variable (k) in
/-- The point `h(z) = diag(z, z⁻¹)`. -/
noncomputable def hp (z : R) (hz : z ^ p ^ s = 1) : WithConv (FrobHopf k p s →ₐ[k] R) :=
  pt k z 0 0 (z ^ (p ^ s - 1)) (by rw [mul_inv_q hz]; ring) hz (zero_pow (q_pos p s).ne') (zero_pow (q_pos p s).ne')
    (by rw [← pow_mul, mul_comm, pow_mul, hz, one_pow])

theorem xp_mul (t u : R) (ht : t ^ p ^ s = 0) (hu : u ^ p ^ s = 0) (h : (t + u) ^ p ^ s = 0) :
    xp k t ht * xp k u hu = xp k (t + u) h := by
  refine pt_ext fun i j => ?_
  rw [frob_mul_apply]; simp only [xp, pt_apply]
  fin_cases i <;> fin_cases j <;> simp [add_comm]

theorem yp_mul (t u : R) (ht : t ^ p ^ s = 0) (hu : u ^ p ^ s = 0) (h : (t + u) ^ p ^ s = 0) :
    yp k t ht * yp k u hu = yp k (t + u) h := by
  refine pt_ext fun i j => ?_
  rw [frob_mul_apply]; simp only [yp, pt_apply]
  fin_cases i <;> fin_cases j <;> simp

theorem hp_mul (z w : R) (hz : z ^ p ^ s = 1) (hw : w ^ p ^ s = 1) (h : (z * w) ^ p ^ s = 1) :
    hp k z hz * hp k w hw = hp k (z * w) h := by
  refine pt_ext fun i j => ?_
  rw [frob_mul_apply]; simp only [hp, pt_apply]
  fin_cases i <;> fin_cases j <;> simp [mul_pow]

theorem xp_zero (h : (0 : R) ^ p ^ s = 0) : xp k (0 : R) h = (1 : WithConv (FrobHopf k p s →ₐ[k] R)) := by
  refine pt_ext fun i j => ?_
  rw [frob_one_apply]; simp only [xp, pt_apply]
  fin_cases i <;> fin_cases j <;> simp

theorem yp_zero (h : (0 : R) ^ p ^ s = 0) : yp k (0 : R) h = (1 : WithConv (FrobHopf k p s →ₐ[k] R)) := by
  refine pt_ext fun i j => ?_
  rw [frob_one_apply]; simp only [yp, pt_apply]
  fin_cases i <;> fin_cases j <;> simp

theorem hp_one (h : (1 : R) ^ p ^ s = 1) : hp k (1 : R) h = (1 : WithConv (FrobHopf k p s →ₐ[k] R)) := by
  refine pt_ext fun i j => ?_
  rw [frob_one_apply]; simp only [hp, pt_apply]
  fin_cases i <;> fin_cases j <;> simp

theorem hp_xp (z t : R) (hz : z ^ p ^ s = 1) (ht : t ^ p ^ s = 0) (h : (z ^ 2 * t) ^ p ^ s = 0) :
    hp k z hz * xp k t ht = xp k (z ^ 2 * t) h * hp k z hz := by
  have e := mul_inv_q hz
  refine pt_ext fun i j => ?_
  rw [frob_mul_apply, frob_mul_apply]; simp only [xp, hp, pt_apply]
  fin_cases i <;> fin_cases j <;> simp
  linear_combination (-z * t) * e

theorem hp_yp (z t : R) (hz : z ^ p ^ s = 1) (ht : t ^ p ^ s = 0) (h : ((z ^ (p ^ s - 1)) ^ 2 * t) ^ p ^ s = 0) :
    hp k z hz * yp k t ht = yp k ((z ^ (p ^ s - 1)) ^ 2 * t) h * hp k z hz := by
  have e := mul_inv_q hz
  refine pt_ext fun i j => ?_
  rw [frob_mul_apply, frob_mul_apply]; simp only [yp, hp, pt_apply]
  fin_cases i <;> fin_cases j <;> simp
  linear_combination (-z ^ (p ^ s - 1) * t) * e

theorem xp_yp (t u w : R) (hw : w = 1 + t * u) (ht : t ^ p ^ s = 0) (hu : u ^ p ^ s = 0) (hw' : w ^ p ^ s = 1)
    (h1 : (u * w ^ (p ^ s - 1)) ^ p ^ s = 0) (h2 : (t * w) ^ p ^ s = 0) :
    xp k t ht * yp k u hu = yp k (u * w ^ (p ^ s - 1)) h1 * xp k (t * w) h2 * hp k w hw' := by
  have e := mul_inv_q hw'
  refine pt_ext fun i j => ?_
  rw [frob_mul_apply, frob_mul_apply, frob_mul_apply, frob_mul_apply]; simp only [yp, xp, hp, pt_apply]
  fin_cases i <;> fin_cases j <;> simp
  · rw [hw]
  · linear_combination (-t) * e
  · linear_combination (-u) * e
  · linear_combination (-1 - t * u * w ^ (p ^ s - 1)) * e + w ^ (p ^ s - 1) * hw

end points

section
variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (s : ℕ)

open Polynomial

/-- `k[X] ⧸ (X ^ q)`. -/
abbrev T0 := AdjoinRoot (X ^ p ^ s : k[X])

/-- `k[X] ⧸ (X ^ q - 1)`. -/
abbrev T1 := AdjoinRoot (X ^ p ^ s - 1 : k[X])

omit [Fact p.Prime] [CharP k p] in
theorem monic0 : (X ^ p ^ s : k[X]).Monic := monic_X_pow _

omit [CharP k p] in
theorem monic1 : (X ^ p ^ s - 1 : k[X]).Monic := monic_X_pow_sub_C 1 (q_pos p s).ne'

omit [Fact p.Prime] [CharP k p] in
theorem deg0 : (X ^ p ^ s : k[X]).natDegree = p ^ s := natDegree_X_pow _

omit [Fact p.Prime] [CharP k p] in
theorem deg1 : (X ^ p ^ s - 1 : k[X]).natDegree = p ^ s := natDegree_X_pow_sub_C (a := (1 : k))

omit [CharP k p] in
theorem ne0 : (X ^ p ^ s : k[X]) ≠ 1 := fun h => by
  have := congrArg natDegree h; rw [deg0, natDegree_one] at this; exact (q_pos p s).ne' this

omit [CharP k p] in
theorem ne1 : (X ^ p ^ s - 1 : k[X]) ≠ 1 := fun h => by
  have := congrArg natDegree h; rw [deg1, natDegree_one] at this; exact (q_pos p s).ne' this

omit [Fact p.Prime] [CharP k p] in
theorem root0 : (AdjoinRoot.root (X ^ p ^ s : k[X])) ^ p ^ s = 0 := by
  rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]

omit [Fact p.Prime] [CharP k p] in
theorem root1 : (AdjoinRoot.root (X ^ p ^ s - 1 : k[X])) ^ p ^ s = 1 := by
  rw [← sub_eq_zero, ← AdjoinRoot.mk_X, ← map_pow, ← map_one (AdjoinRoot.mk _), ← map_sub, AdjoinRoot.mk_self]

/-- The coefficient of `tⁿ`. -/
noncomputable def c0 (n : ℕ) : T0 k p s →ₗ[k] k := cf (monic0 k p s) n

/-- The sum of the coefficients of `zⁿ` with `n ≡ μ` modulo `q`. -/
noncomputable def c1 (μ : ℤ) : T1 k p s →ₗ[k] k :=
  ∑ i ∈ Finset.range (p ^ s), if (i : ℤ) ≡ μ [ZMOD (p ^ s : ℕ)] then cf (monic1 k p s) i else 0

variable {k p s}

omit [Fact p.Prime] [CharP k p] in
theorem c0_pow {n : ℕ} (hn : n < p ^ s) (m : ℕ) : c0 k p s n (AdjoinRoot.root _ ^ m) = if n = m then 1 else 0 := by
  rcases lt_or_ge m (p ^ s) with h | h
  · exact cf_root_pow _ n (by rwa [deg0])
  · rw [ite_eq_right (by omega), ← Nat.add_sub_cancel' h, pow_add, root0, zero_mul, map_zero]

omit [CharP k p] in
theorem c1_pow (μ : ℤ) (m : ℕ) : c1 k p s μ (AdjoinRoot.root _ ^ m) = if (m : ℤ) ≡ μ [ZMOD (p ^ s : ℕ)] then 1 else 0 := by
  have hm := Nat.mod_lt m (q_pos p s)
  have h1 : (AdjoinRoot.root (X ^ p ^ s - 1 : k[X])) ^ m = AdjoinRoot.root _ ^ (m % p ^ s) := by
    conv_lhs => rw [← Nat.div_add_mod m (p ^ s), pow_add, pow_mul, root1, one_pow, one_mul]
  have h2 : ((m % p ^ s : ℕ) : ℤ) ≡ m [ZMOD (p ^ s : ℕ)] := Int.natCast_modEq_iff.2 (Nat.mod_modEq _ _)
  rw [h1, c1, LinearMap.sum_apply, Finset.sum_eq_single (m % p ^ s)]
  · by_cases h : (m : ℤ) ≡ μ [ZMOD (p ^ s : ℕ)]
    · rw [ite_eq_left (h2.trans h), ite_eq_left h, cf_root_pow _ _ (by rwa [deg1]), ite_eq_left rfl]
    · rw [ite_eq_right fun h' => h (h2.symm.trans h'), ite_eq_right h, LinearMap.zero_apply]
  · intro i _ hi
    split_ifs
    · rw [cf_root_pow _ _ (by rwa [deg1]), ite_eq_right hi]
    · rfl
  · intro h; exact absurd (Finset.mem_range.2 hm) h

omit [CharP k p] in
theorem c1_eq {i : ℕ} (hi : i < p ^ s) : c1 k p s i = cf (monic1 k p s) i := by
  rw [c1, Finset.sum_eq_single i, ite_eq_left (Int.ModEq.refl _)]
  · intro j hj hne
    refine ite_eq_right fun h => hne ?_
    exact Nat.ModEq.eq_of_lt_of_lt (Int.natCast_modEq_iff.1 h) (Finset.mem_range.1 hj) hi
  · intro h; exact absurd (Finset.mem_range.2 hi) h

omit [CharP k p] in
theorem c1_congr {μ ν : ℤ} (h : μ ≡ ν [ZMOD (p ^ s : ℕ)]) : c1 k p s μ = c1 k p s ν := by
  rw [c1, c1]
  exact Finset.sum_congr rfl fun i _ => if_congr ⟨fun h' => h'.trans h, fun h' => h'.trans h.symm⟩ rfl rfl

variable (k p s)

/-- The coefficient of `tⁿ` in `x(t)`. -/
noncomputable def xf (n : ℕ) : FrobHopf k p s →ₗ[k] k := c0 k p s n ∘ₗ (xp k _ (root0 k p s)).ofConv.toLinearMap

/-- The coefficient of `tⁿ` in `y(t)`. -/
noncomputable def yf (n : ℕ) : FrobHopf k p s →ₗ[k] k := c0 k p s n ∘ₗ (yp k _ (root0 k p s)).ofConv.toLinearMap

/-- The coefficient of `z ^ μ` in `h(z)`. -/
noncomputable def pf (μ : ℤ) : FrobHopf k p s →ₗ[k] k := c1 k p s μ ∘ₗ (hp k _ (root1 k p s)).ofConv.toLinearMap

variable {k p s} {R : Type*} [CommRing R] [Algebra k R]

/-- A point, as a linear map. -/
noncomputable def lp (g : WithConv (FrobHopf k p s →ₐ[k] R)) : WithConv (FrobHopf k p s →ₗ[k] R) := WithConv.toConv g.ofConv.toLinearMap

theorem lp_mul (f g : WithConv (FrobHopf k p s →ₐ[k] R)) : lp (f * g) = lp f * lp g := AlgHom.toLinearMap_convMul f g

theorem xp_eq_sum (t : R) (ht : t ^ p ^ s = 0) : lp (xp k t ht) = ∑ n ∈ Finset.range (p ^ s), sm (xf k p s n) (t ^ n) := by
  let L : T0 k p s →ₐ[k] R := AdjoinRoot.liftAlgHom _ (Algebra.ofId k R) t (by simp [ht])
  have hL : L (AdjoinRoot.root _) = t := AdjoinRoot.liftAlgHom_root ..
  have h : xp k t ht = WithConv.toConv (L.comp (xp k _ (root0 k p s)).ofConv) := by
    refine pt_ext fun i j => ?_
    change _ = L (xp k _ (root0 k p s) (fcoord k p s i j))
    simp only [xp, pt_apply]
    fin_cases i <;> fin_cases j <;> simp [hL]
  apply WithConv.ofConv_injective
  refine LinearMap.ext fun φ => ?_
  rw [WithConv.ofConv_sum, LinearMap.sum_apply, h]
  change L ((xp k _ (root0 k p s)).ofConv φ) = _
  conv_lhs => rw [eq_sum_cf (monic0 k p s) (ne0 k p s) ((xp k _ (root0 k p s)).ofConv φ), map_sum, deg0]
  exact Finset.sum_congr rfl fun n _ => by rw [map_smul, map_pow, hL]; rfl

theorem yp_eq_sum (t : R) (ht : t ^ p ^ s = 0) : lp (yp k t ht) = ∑ n ∈ Finset.range (p ^ s), sm (yf k p s n) (t ^ n) := by
  let L : T0 k p s →ₐ[k] R := AdjoinRoot.liftAlgHom _ (Algebra.ofId k R) t (by simp [ht])
  have hL : L (AdjoinRoot.root _) = t := AdjoinRoot.liftAlgHom_root ..
  have h : yp k t ht = WithConv.toConv (L.comp (yp k _ (root0 k p s)).ofConv) := by
    refine pt_ext fun i j => ?_
    change _ = L (yp k _ (root0 k p s) (fcoord k p s i j))
    simp only [yp, pt_apply]
    fin_cases i <;> fin_cases j <;> simp [hL]
  apply WithConv.ofConv_injective
  refine LinearMap.ext fun φ => ?_
  rw [WithConv.ofConv_sum, LinearMap.sum_apply, h]
  change L ((yp k _ (root0 k p s)).ofConv φ) = _
  conv_lhs => rw [eq_sum_cf (monic0 k p s) (ne0 k p s) ((yp k _ (root0 k p s)).ofConv φ), map_sum, deg0]
  exact Finset.sum_congr rfl fun n _ => by rw [map_smul, map_pow, hL]; rfl

theorem hp_eq_sum (z : R) (hz : z ^ p ^ s = 1) : lp (hp k z hz) = ∑ n ∈ Finset.range (p ^ s), sm (pf k p s n) (z ^ n) := by
  let L : T1 k p s →ₐ[k] R := AdjoinRoot.liftAlgHom _ (Algebra.ofId k R) z (by simp [hz])
  have hL : L (AdjoinRoot.root _) = z := AdjoinRoot.liftAlgHom_root ..
  have h : hp k z hz = WithConv.toConv (L.comp (hp k _ (root1 k p s)).ofConv) := by
    refine pt_ext fun i j => ?_
    change _ = L (hp k _ (root1 k p s) (fcoord k p s i j))
    simp only [hp, pt_apply]
    fin_cases i <;> fin_cases j <;> simp [hL]
  apply WithConv.ofConv_injective
  refine LinearMap.ext fun φ => ?_
  rw [WithConv.ofConv_sum, LinearMap.sum_apply, h]
  change L ((hp k _ (root1 k p s)).ofConv φ) = _
  conv_lhs => rw [eq_sum_cf (monic1 k p s) (ne1 k p s) ((hp k _ (root1 k p s)).ofConv φ), map_sum, deg1]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [map_smul, map_pow, hL, ← c1_eq (Finset.mem_range.1 hn)]; rfl

end

end SL2Frob

end GroupScheme

end AlgebraicGeometry
