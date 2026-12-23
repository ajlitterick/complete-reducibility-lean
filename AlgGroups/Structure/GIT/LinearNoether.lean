/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Noether normalisation by linear forms

* `exists_linear_normalisation`: let `w₁, …, w_N` be elements of an algebra `R` over an infinite field `k`. There are linear combinations `z₁, …, z_r` of the
  `wᵢ`, algebraically independent over `k`, such that in `R[X]` each `X wᵢ` is integral over `k[X, X z₁, …, X z_r]`. That is, `wᵢ` satisfies a monic equation
  over `k[z]` in which the coefficient of `T^(m-j)` has degree at most `j`.
-/

universe u v

open Polynomial

namespace LinearNoether

variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]

/-- The algebra `k[X, X^b z₁, …, X^b z_r] ⊆ R[X]`. -/
noncomputable def reesAlg (k : Type u) [Field k] {R : Type v} [CommRing R] [Algebra k R] (b : ℕ) {ι : Type*} (z : ι → R) : Subalgebra k R[X] :=
  Algebra.adjoin k (insert X (Set.range fun j => X ^ b * C (z j)))

theorem X_mem {b : ℕ} {ι : Type*} (z : ι → R) : (X : R[X]) ∈ reesAlg k b z := Algebra.subset_adjoin (Set.mem_insert _ _)

theorem gen_mem {b : ℕ} {ι : Type*} (z : ι → R) (j : ι) : X ^ b * C (z j) ∈ reesAlg k b z :=
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨j, rfl⟩)

/-- Leading coefficients of a homogeneous form at linear polynomials. -/
theorem coeff_aeval_linear {D : Type*} [CommRing D] [Algebra k D] {σ : Type*} [Fintype σ] (U : σ → D) (γ : σ → k) {f : MvPolynomial σ k} {e : ℕ}
    (hf : f.IsHomogeneous e) :
    (MvPolynomial.aeval (fun i => C (U i) + C (algebraMap k D (γ i)) * X) f).natDegree ≤ e ∧
      (MvPolynomial.aeval (fun i => C (U i) + C (algebraMap k D (γ i)) * X) f).coeff e = algebraMap k D (MvPolynomial.eval γ f) := by
  classical
  set L : σ → D[X] := fun i => C (U i) + C (algebraMap k D (γ i)) * X with hL
  have hL1 : ∀ i, (L i).natDegree ≤ 1 := fun i => natDegree_add_le_of_degree_le (by rw [natDegree_C]; exact zero_le_one) ((natDegree_C_mul_le _ _).trans natDegree_X_le)
  have hL2 : ∀ i, (L i).coeff 1 = algebraMap k D (γ i) := fun i => by simp [hL, coeff_C]
  have hpow : ∀ i (m : ℕ), (L i ^ m).natDegree ≤ m ∧ (L i ^ m).coeff m = algebraMap k D (γ i) ^ m := fun i m => by
    refine ⟨(natDegree_pow_le_of_le m (hL1 i)).trans (by rw [mul_one]), ?_⟩
    have := coeff_pow_of_natDegree_le (m := m) (hL1 i)
    rwa [mul_one, hL2] at this
  have hprod : ∀ (s : Finset σ) (m : σ → ℕ), (∏ i ∈ s, L i ^ m i).natDegree ≤ ∑ i ∈ s, m i ∧
      (∏ i ∈ s, L i ^ m i).coeff (∑ i ∈ s, m i) = ∏ i ∈ s, algebraMap k D (γ i) ^ m i := fun s m => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
      exact ⟨natDegree_mul_le_of_le (hpow i _).1 ih.1, by rw [coeff_mul_add_eq_of_natDegree_le (hpow i _).1 ih.1, (hpow i _).2, ih.2]⟩
  have hsum : MvPolynomial.aeval L f = ∑ m ∈ f.support, C (algebraMap k D (f.coeff m)) * ∏ i, L i ^ m i := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']; rfl
  have hdeg : ∀ m ∈ f.support, ∑ i, m i = e := fun m hm => by
    have := hf (MvPolynomial.mem_support_iff.1 hm)
    rwa [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Finset.sum_congr rfl fun i _ => by rw [Pi.one_apply, smul_eq_mul, mul_one]] at this
  constructor
  · rw [hsum]
    refine natDegree_sum_le_of_forall_le _ _ fun m hm => (natDegree_C_mul_le _ _).trans ?_
    rw [← hdeg m hm]; exact (hprod _ _).1
  · rw [hsum, finsetSum_coeff, MvPolynomial.eval_eq', map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [coeff_C_mul, ← hdeg m hm, (hprod _ _).2, map_mul, map_prod]
    simp only [map_pow]

theorem aeval_X_mul_C {σ : Type*} [Fintype σ] (w : σ → R) {f : MvPolynomial σ k} {e : ℕ} (hf : f.IsHomogeneous e) :
    MvPolynomial.aeval (fun i => X * C (w i)) f = X ^ e * C (MvPolynomial.aeval w f) := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h1 := hf (MvPolynomial.mem_support_iff.1 hm)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Finset.sum_congr rfl fun i _ => by rw [Pi.one_apply, smul_eq_mul, mul_one]] at h1
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h1, map_mul, map_prod, map_pow]
  rw [show algebraMap k R[X] (f.coeff m) = C (algebraMap k R (f.coeff m)) from rfl]
  ring

theorem eval_smul_of_isHomogeneous {σ : Type*} [Fintype σ] (t : k) (c : σ → k) {f : MvPolynomial σ k} {e : ℕ} (hf : f.IsHomogeneous e) :
    MvPolynomial.eval (fun i => t * c i) f = t ^ e * MvPolynomial.eval c f := by
  classical
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h1 := hf (MvPolynomial.mem_support_iff.1 hm)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Finset.sum_congr rfl fun i _ => by rw [Pi.one_apply, smul_eq_mul, mul_one]] at h1
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h1]
  ring

/-- If `X Wᵢ = Uᵢ + γᵢ u` with `X, Uᵢ ∈ D`, a polynomial relation between the `Wᵢ` whose top form does not vanish at `γ` makes `u` integral over `D`. -/
theorem isIntegral_of_relation {σ : Type*} [Fintype σ] (D : Subalgebra k R[X]) (hX : X ∈ D) (W : σ → R) (U : σ → D) (γ : σ → k) (u : R[X])
    (hU : ∀ i, (U i : R[X]) + algebraMap k R[X] (γ i) * u = X * C (W i)) (f : MvPolynomial σ k) (hf : MvPolynomial.aeval W f = 0)
    (hγ : MvPolynomial.eval γ (MvPolynomial.homogeneousComponent f.totalDegree f) ≠ 0) : IsIntegral D u := by
  set d := f.totalDegree
  let L : σ → D[X] := fun i => C (U i) + C (algebraMap k D (γ i)) * X
  let q : D[X] := ∑ e ∈ Finset.range (d + 1), C (⟨X, hX⟩ ^ (d - e)) * MvPolynomial.aeval L (MvPolynomial.homogeneousComponent e f)
  have hq1 : q.natDegree ≤ d := natDegree_sum_le_of_forall_le _ _ fun e he => (natDegree_C_mul_le _ _).trans
    ((coeff_aeval_linear U γ (MvPolynomial.homogeneousComponent_isHomogeneous e f)).1.trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 he)))
  have hq2 : q.coeff d = algebraMap k D (MvPolynomial.eval γ (MvPolynomial.homogeneousComponent d f)) := by
    rw [finsetSum_coeff, Finset.sum_eq_single_of_mem d (Finset.self_mem_range_succ d), Nat.sub_self, pow_zero, C_1, one_mul]
    · exact (coeff_aeval_linear U γ (MvPolynomial.homogeneousComponent_isHomogeneous d f)).2
    · intro e he hne
      have h1 : e < d := lt_of_le_of_ne (Nat.lt_succ_iff.1 (Finset.mem_range.1 he)) hne
      rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt ((coeff_aeval_linear U γ (MvPolynomial.homogeneousComponent_isHomogeneous e f)).1.trans_lt h1), mul_zero]
  have h1 : ∀ g : MvPolynomial σ k, aeval u (MvPolynomial.aeval L g) = MvPolynomial.aeval (fun i => X * C (W i)) g := by
    intro g
    have : ((aeval (R := D) u).restrictScalars k).comp (MvPolynomial.aeval L) = MvPolynomial.aeval fun i => X * C (W i) := by
      refine MvPolynomial.algHom_ext fun i => ?_
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X, ← hU i]
      simp only [L, AlgHom.restrictScalars_apply, map_add, map_mul, aeval_C, aeval_X]; rfl
    exact AlgHom.congr_fun this g
  have h2 : ∀ e ∈ Finset.range (d + 1), aeval u (C (⟨X, hX⟩ ^ (d - e)) * MvPolynomial.aeval L (MvPolynomial.homogeneousComponent e f)) =
      X ^ d * C (MvPolynomial.aeval W (MvPolynomial.homogeneousComponent e f)) := fun e he => by
    rw [map_mul, h1, aeval_X_mul_C W (MvPolynomial.homogeneousComponent_isHomogeneous e f), aeval_C, map_pow]
    change X ^ (d - e) * _ = _
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 he))]
  have hq3 : aeval u q = 0 := by
    rw [map_sum, Finset.sum_congr rfl h2, ← Finset.mul_sum, ← map_sum, ← map_sum, MvPolynomial.sum_homogeneousComponent, hf, C_0, mul_zero]
  refine ⟨C (algebraMap k D (MvPolynomial.eval γ (MvPolynomial.homogeneousComponent d f))⁻¹) * q,
    monic_of_natDegree_le_of_coeff_eq_one d ((natDegree_C_mul_le _ _).trans hq1) ?_, ?_⟩
  · rw [coeff_C_mul, hq2, ← map_mul, inv_mul_cancel₀ hγ, map_one]
  · change aeval u _ = 0
    rw [map_mul, hq3, mul_zero]

theorem isIntegral_of_mem {T : Type*} [CommRing T] [Algebra k T] (E : Subalgebra k T) {x : T} (hx : x ∈ E) : IsIntegral E x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : E))

/-- Transitivity of integrality for subalgebras generated by integral elements. -/
theorem isIntegral_of_adjoin {T : Type*} [CommRing T] [Algebra k T] (E : Subalgebra k T) (S : Set T) (hS : ∀ s ∈ S, IsIntegral E s) {x : T}
    (hx : IsIntegral (Algebra.adjoin k S) x) : IsIntegral E x := by
  have h1 : ∀ y ∈ Algebra.adjoin k S, y ∈ integralClosure E T := fun y hy => by
    have h2 : Algebra.adjoin k S ≤ (integralClosure E T).restrictScalars k := Algebra.adjoin_le hS
    exact h2 hy
  have h3 : IsIntegral (integralClosure E T) x := by
    obtain ⟨p, hp, hp0⟩ := hx
    refine ⟨p.map (((Algebra.adjoin k S).subtype : _ →+* T).codRestrict (integralClosure E T) fun y => h1 y y.2), hp.map _, ?_⟩
    rw [eval₂_map]
    exact hp0
  exact isIntegral_trans (A := integralClosure E T) x h3

theorem homogeneousComponent_totalDegree_ne_zero {σ : Type*} {f : MvPolynomial σ k} (hf : f ≠ 0) : MvPolynomial.homogeneousComponent f.totalDegree f ≠ 0 := by
  obtain ⟨m, hm, hmd⟩ := Finset.exists_mem_eq_sup f.support (MvPolynomial.support_nonempty.2 hf) fun s => s.sum fun _ e => e
  have h0 : m.degree = f.totalDegree := by rw [MvPolynomial.totalDegree, hmd, Finsupp.degree_apply]; rfl
  intro h
  have h1 := MvPolynomial.coeff_homogeneousComponent f.totalDegree f m
  rw [h, ite_eq_left h0] at h1
  replace h1 : (0 : k) = f.coeff m := h1
  exact MvPolynomial.mem_support_iff.1 hm h1.symm

theorem exists_eval_ne_zero_mul_X [Infinite k] {σ : Type*} {g : MvPolynomial σ k} (hg : g ≠ 0) (i : σ) : ∃ c : σ → k, MvPolynomial.eval c g ≠ 0 ∧ c i ≠ 0 := by
  have h1 : g * MvPolynomial.X i ≠ 0 := mul_ne_zero hg (MvPolynomial.X_ne_zero i)
  by_contra! h
  refine h1 (MvPolynomial.funext fun c => ?_)
  rw [map_mul, MvPolynomial.eval_X, map_zero]
  by_cases h2 : MvPolynomial.eval c g = 0
  · rw [h2, zero_mul]
  · rw [h c h2, mul_zero]

/-- **Noether normalisation by linear forms.** -/
theorem exists_linear_normalisation [Infinite k] [Nontrivial R] : ∀ (N : ℕ) (w : Fin N → R), ∃ (r : ℕ) (z : Fin r → R), AlgebraicIndependent k z ∧
    (∀ j, z j ∈ Submodule.span k (Set.range w)) ∧ ∀ i, IsIntegral (reesAlg k 1 z) (X * C (w i)) := by
  intro N
  induction N with
  | zero =>
    intro w
    exact ⟨0, w, algebraicIndependent_empty_type_iff.2 (algebraMap k R).injective, fun j => j.elim0, fun i => i.elim0⟩
  | succ N ih =>
    intro w
    by_cases hw : AlgebraicIndependent k w
    · refine ⟨N + 1, w, hw, fun j => Submodule.subset_span ⟨j, rfl⟩, fun i => ?_⟩
      have := gen_mem (k := k) (b := 1) w i
      rw [pow_one] at this
      exact isIntegral_of_mem _ this
    rw [algebraicIndependent_iff] at hw
    push Not at hw
    obtain ⟨f, hf, hf0⟩ := hw
    have hfd := homogeneousComponent_totalDegree_ne_zero hf0
    obtain ⟨c, hc, hcN⟩ := exists_eval_ne_zero_mul_X hfd (Fin.last N)
    let γ : Fin (N + 1) → k := fun i => (c (Fin.last N))⁻¹ * c i
    have hγ : MvPolynomial.eval γ (MvPolynomial.homogeneousComponent f.totalDegree f) ≠ 0 := by
      rw [eval_smul_of_isHomogeneous _ _ (MvPolynomial.homogeneousComponent_isHomogeneous _ f)]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hcN)) hc
    let w' : Fin N → R := fun i => w i.castSucc - γ i.castSucc • w (Fin.last N)
    obtain ⟨r, z, hz, hzw, hint⟩ := ih w'
    have hw' : ∀ i, w' i ∈ Submodule.span k (Set.range w) := fun i =>
      Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    refine ⟨r, z, hz, fun j => Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hw' i) (hzw j), ?_⟩
    let U : Fin (N + 1) → reesAlg k 1 w' := Fin.lastCases 0 fun i => ⟨_, gen_mem w' i⟩
    have hU : ∀ i, (U i : R[X]) + algebraMap k R[X] (γ i) * (X * C (w (Fin.last N))) = X * C (w i) := by
      intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [U, Fin.lastCases_last]
        rw [show γ (Fin.last N) = 1 from inv_mul_cancel₀ hcN, map_one, one_mul]; exact zero_add _
      · simp only [U, Fin.lastCases_castSucc]
        change X ^ 1 * C (w i.castSucc - γ i.castSucc • w (Fin.last N)) + C (algebraMap k R _) * _ = _
        rw [Algebra.smul_def, C_sub, C_mul]; ring
    have hDE : ∀ x : R[X], IsIntegral (reesAlg k 1 w') x → IsIntegral (reesAlg k 1 z) x := fun x hx =>
      isIntegral_of_adjoin _ _ (by
        rintro _ (rfl | ⟨i, rfl⟩)
        · exact isIntegral_of_mem _ (X_mem z)
        · change IsIntegral _ (X ^ 1 * C (w' i))
          rw [pow_one]; exact hint i) hx
    have hlast := hDE _ (isIntegral_of_relation (reesAlg k 1 w') (X_mem w') w U γ _ hU f hf hγ)
    intro i
    rw [← hU i]
    refine IsIntegral.add (hDE _ (isIntegral_of_mem _ (U i).2)) (IsIntegral.mul ?_ hlast)
    exact isIntegral_of_mem _ (Subalgebra.algebraMap_mem _ _)

end LinearNoether
