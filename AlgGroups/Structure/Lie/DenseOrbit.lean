/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Borel.CoveringTheorem
import AlgGroups.Structure.Borel.ChevalleyQuotient
import AlgGroups.Structure.Kempf.KempfTheorem
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Orbits of vectors with small line stabiliser

Let `G = Spec A` be connected over `k = k̄`, acting linearly on `V` with `dim V = m`, and let `0 ≠ v ∈ V`.

* `algDim_add_one_le_stabLine`: `dim G + 1 ≤ dim Stab_G(kv) + m`.
* `eq_zero_of_forall_orbit_of_dim`: if equality holds, then a homogeneous polynomial which vanishes on the orbit `G v` is zero
  (the orbit of `kv` is dense in `ℙ(V)`).
-/

universe u

open CategoryTheory AlgebraicGeometry WithConv
open scoped TensorProduct

namespace AlgebraicGeometry
namespace GroupScheme


variable {k : Type u} [Field k] [IsAlgClosed k]

/-! ### The hyperplane `X_i = 1` -/

section Hyperplane

variable {m : ℕ}

omit [IsAlgClosed k] in
/-- `X_i - 1` generates a prime ideal. -/
lemma isPrime_span_X_sub_one (i : Fin m) : (Ideal.span {(MvPolynomial.X i - 1 : MvPolynomial (Fin m) k)}).IsPrime := by
  classical
  let f : MvPolynomial (Fin m) k →ₐ[k] MvPolynomial (Fin m) k := MvPolynomial.aeval fun j => if j = i then MvPolynomial.X j - 1 else MvPolynomial.X j
  let g : MvPolynomial (Fin m) k →ₐ[k] MvPolynomial (Fin m) k := MvPolynomial.aeval fun j => if j = i then MvPolynomial.X j + 1 else MvPolynomial.X j
  let e : MvPolynomial (Fin m) k ≃ₐ[k] MvPolynomial (Fin m) k := AlgEquiv.ofAlgHom f g
    (by ext j : 1; by_cases h : j = i <;> simp [f, g, h]) (by ext j : 1; by_cases h : j = i <;> simp [f, g, h])
  have hX : Prime (MvPolynomial.X i : MvPolynomial (Fin m) k) := MvPolynomial.prime_X
  have h1 : Prime (e (MvPolynomial.X i)) := (MulEquiv.prime_iff e.toMulEquiv).2 hX
  have h2 : e (MvPolynomial.X i) = MvPolynomial.X i - 1 := by simp [e, f]
  rw [h2] at h1
  exact (Ideal.span_singleton_prime h1.ne_zero).2 h1

/-- A homogeneous polynomial which is divisible by `X_i - 1` is zero. -/
lemma eq_zero_of_isHomogeneous_of_mem_span (i : Fin m) {q : MvPolynomial (Fin m) k} {n : ℕ} (hq : q.IsHomogeneous n)
    (h : q ∈ Ideal.span {(MvPolynomial.X i - 1 : MvPolynomial (Fin m) k)}) : q = 0 := by
  have hinf : Infinite k := IsAlgClosed.instInfinite
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 h
  set q := r * (MvPolynomial.X i - 1) with hqdef
  have h1 : ∀ x : Fin m → k, x i = 1 → MvPolynomial.eval x q = 0 := fun x hx => by simp [hqdef, hx]
  have h2 : ∀ x : Fin m → k, x i ≠ 0 → MvPolynomial.eval x q = 0 := fun x hx => by
    have h3 := h1 ((x i)⁻¹ • x) (by simp [hx])
    have h4 : MvPolynomial.eval ((x i)⁻¹ • x) q = (x i)⁻¹ ^ n * MvPolynomial.eval x q := by
      rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdn : ∑ j ∈ d.support, d j = n := by
        have := hq (MvPolynomial.mem_support_iff.1 hd)
        rwa [Finsupp.weight_apply, Finsupp.sum, Finset.sum_congr rfl (fun j _ => by simp : ∀ j ∈ d.support, d j • (1 : Fin m → ℕ) j = d j)] at this
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdn]
      ring
    rw [h4] at h3
    exact (mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ (inv_ne_zero hx))
  have h5 : q * MvPolynomial.X i = 0 := MvPolynomial.funext fun x => by
    by_cases hx : x i = 0
    · simp [hx]
    · rw [map_mul, h2 x hx, zero_mul, map_zero]
  exact (mul_eq_zero.1 h5).resolve_right (MvPolynomial.X_ne_zero i)

end Hyperplane

/-! ### The orbit of a line -/

section Orbit

variable {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A] {m : ℕ}

omit [IsAlgClosed k] [IsDomain A] [Algebra.FiniteType k A] in
private lemma exists_orbitCoord_ne_zero (ρ : Comodule k A (Fin m → k)) {v : Fin m → k} (hv : v ≠ 0) : ∃ i, orbitCoord ρ v i ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  refine ⟨i, fun h => hi ?_⟩
  have h1 := eval_orbitCoord ρ v 1 i
  rw [h, map_zero, map_one] at h1
  exact h1.symm

/-- The kernel of the chart map contains `X_i - 1`, and the dimension count. -/
private lemma chart_facts (ρ : Comodule k A (Fin m → k)) {v : Fin m → k} (hv : v ≠ 0) (i : Fin m) (hi : orbitCoord ρ v i ≠ 0) :
    ∃ I : Ideal (MvPolynomial (Fin m) k), I ≠ ⊤ ∧ Ideal.span {(MvPolynomial.X i - 1 : MvPolynomial (Fin m) k)} ≤ I ∧
      algDim (MvPolynomial (Fin m) k ⧸ I) + algDim (A ⧸ stabLineHopfIdeal A ρ v) = algDim A ∧
      ∀ (q : MvPolynomial (Fin m) k) (n : ℕ), q.IsHomogeneous n → (∀ g : WithConv (A →ₐ[k] k), MvPolynomial.eval (ρ.toAutHom g v) q = 0) → q ∈ I := by
  have hdim := algDim_orbitChart_add_stabLine ρ hv i hi
  dsimp only at hdim
  let Aloc := Localization.Away (orbitCoord ρ v i)
  have hdom : IsDomain Aloc := IsLocalization.isDomain_localization (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hi))
  let s : Aloc := IsLocalization.Away.invSelf (orbitCoord ρ v i)
  let φ : MvPolynomial (Fin m) k →ₐ[k] Aloc := MvPolynomial.aeval fun j => algebraMap A Aloc (orbitCoord ρ v j) * s
  have hφi : φ (MvPolynomial.X i) = 1 := by
    simp only [φ, MvPolynomial.aeval_X]
    exact IsLocalization.Away.mul_invSelf _
  refine ⟨RingHom.ker φ.toRingHom, RingHom.ker_ne_top _, ?_, ?_, ?_⟩
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    change φ _ = 0
    rw [map_sub, hφi, map_one, sub_self]
  · rw [← hdim]
    congr 1
    exact algDim_eq_of_ringEquiv (Ideal.quotientKerAlgEquivOfSurjective φ.rangeRestrict_surjective |>.toRingEquiv |> fun e =>
      (Ideal.quotEquivOfEq (by ext x; simp [RingHom.mem_ker, Subtype.ext_iff])).trans e)
  · intro q n hq h
    rw [RingHom.mem_ker]
    change φ q = 0
    have h1 : MvPolynomial.aeval (fun j => orbitCoord ρ v j) q = 0 := by
      refine (isNilpotent_of_forall_algHom_eq_zero (k := k) fun g => ?_).eq_zero
      have h2 := h (WithConv.toConv g)
      have h3 : (fun j => g (orbitCoord ρ v j)) = ρ.toAutHom (WithConv.toConv g) v := funext fun j => eval_orbitCoord ρ v (WithConv.toConv g) j
      rw [← h2, ← h3, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
      rfl
    have h3 : φ q = algebraMap A Aloc (MvPolynomial.aeval (fun j => orbitCoord ρ v j) q) * s ^ n := by
      rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdn : ∑ j ∈ d.support, d j = n := by
        have := hq (MvPolynomial.mem_support_iff.1 hd)
        rwa [Finsupp.weight_apply, Finsupp.sum, Finset.sum_congr rfl (fun j _ => by simp : ∀ j ∈ d.support, d j • (1 : Fin m → ℕ) j = d j)] at this
      rw [map_mul, map_prod]
      simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdn, map_pow]
      rw [← IsScalarTower.algebraMap_apply]
      ring
    rw [h3, h1, map_zero, zero_mul]

omit [IsAlgClosed k] in
private lemma algDim_hyperplane_lt (i : Fin m) : algDim (MvPolynomial (Fin m) k ⧸ Ideal.span {(MvPolynomial.X i - 1 : MvPolynomial (Fin m) k)}) < m := by
  have hp := isPrime_span_X_sub_one (k := k) i
  have h := algDim_quotient_lt_of_ne_bot (k := k) (I := Ideal.span {(MvPolynomial.X i - 1 : MvPolynomial (Fin m) k)}) (fun h0 => ?_) hp.ne_top
  · rwa [algDim_mvPolynomial] at h
  · have h1 : (MvPolynomial.X i - 1 : MvPolynomial (Fin m) k) ∈ (⊥ : Ideal _) := h0 ▸ Ideal.mem_span_singleton_self _
    rw [Ideal.mem_bot] at h1
    have := congrArg (MvPolynomial.eval (0 : Fin m → k)) h1
    simp at this

/-- `dim G + 1 ≤ dim Stab_G(kv) + dim V`. -/
theorem algDim_add_one_le_stabLine (ρ : Comodule k A (Fin m → k)) {v : Fin m → k} (hv : v ≠ 0) :
    algDim A + 1 ≤ algDim (A ⧸ stabLineHopfIdeal A ρ v) + m := by
  obtain ⟨i, hi⟩ := exists_orbitCoord_ne_zero ρ hv
  obtain ⟨I, hI, hle, hdim, -⟩ := chart_facts ρ hv i hi
  have h1 := algDim_quotient_mono (k := k) hle hI
  have h2 := algDim_hyperplane_lt (k := k) i
  omega

/-- If `dim Stab_G(kv) + dim V ≤ dim G + 1` then every homogeneous polynomial vanishing on `G v` is zero. -/
theorem eq_zero_of_forall_orbit_of_dim (ρ : Comodule k A (Fin m → k)) {v : Fin m → k} (hv : v ≠ 0)
    (hd : algDim (A ⧸ stabLineHopfIdeal A ρ v) + m ≤ algDim A + 1) {q : MvPolynomial (Fin m) k} {n : ℕ} (hq : q.IsHomogeneous n)
    (h : ∀ g : WithConv (A →ₐ[k] k), MvPolynomial.eval (ρ.toAutHom g v) q = 0) : q = 0 := by
  obtain ⟨i, hi⟩ := exists_orbitCoord_ne_zero ρ hv
  obtain ⟨I, hI, hle, hdim, hmem⟩ := chart_facts ρ hv i hi
  have h2 := algDim_hyperplane_lt (k := k) i
  have hp := isPrime_span_X_sub_one (k := k) i
  have hd' : IsDomain (MvPolynomial (Fin m) k ⧸ Ideal.span {(MvPolynomial.X i - 1 : MvPolynomial (Fin m) k)}) := (Ideal.Quotient.isDomain_iff_prime _).2 hp
  exact eq_zero_of_isHomogeneous_of_mem_span i hq (le_of_le_of_algDim_le (k := k) hle hI (by omega) (hmem q n hq h))

end Orbit

end GroupScheme
end AlgebraicGeometry
