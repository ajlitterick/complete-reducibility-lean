/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Borel.BorelCover
import AlgGroups.Structure.Kempf.Nilpotent
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Nullstellensatz

/-!
# Every nilpotent element of `Lie G` lies in the nilradical of a Borel subalgebra

`G = Spec A` is a connected linear algebraic group over `k = k̄`, in any characteristic.

* `exists_eigenvector_eliminant`: elimination theory for the eigenvectors of a matrix in a closed cone.
* `eval_tangent_eq_zero`: polynomial identities between scalar multiples of `g - 1` pass to tangent vectors at a smooth point.
* `exists_Ad_mem_lieBorel`: `Lie G` is the union of the conjugates of `Lie B`, `B` a Borel subgroup.
* `isLocNil_map`, `eq_zero_of_isLocNil_of_isTorus`: homomorphisms preserve nilpotent elements; `Lie` of a torus has no nonzero nilpotent element.
* `nilpotentMemLieBorelRadical`: the named statement `NilpotentMemLieBorelRadical k A` (Borel, *Linear Algebraic Groups*, 14.25) holds.
* `exists_minWeight_pos_of_isLocNil`, `exists_minWeight_pos_of_isLocNil_disc`: a nonzero nilpotent `v` has
  `m(v, ν) > 0` for some cocharacter `ν`, for `G` connected and for `G` possibly disconnected.

Proof that `Lie G` is the union of the conjugates of `Lie B`. Let `B` be the scheme-theoretic stabiliser of a line `k u₀` of a representation `ρ` with closed orbit `G [u₀] ⊆ ℙ(V)`. The matrices
with an eigenvector in the cone over `G [u₀]` form a closed set, which contains `c (ρ(g) - 1)` for all `g` and `c`, since the conjugates of `B` cover `G`.
Taking leading terms along a curve through `1` with tangent vector `v`, it contains `dρ(v)`. If `ρ(h) u₀` is an eigenvector of `dρ(v)` then
`Ad(h⁻¹) v` stabilises `k u₀`, so it lies in `Lie B`.
-/

universe u

open CategoryTheory AlgebraicGeometry WithConv
open scoped TensorProduct

namespace AlgebraicGeometry
namespace GroupScheme

section Elimination

open MvPolynomial

/-- If `q` vanishes on the line through `u`, so does each homogeneous component of `q`. -/
lemma eval_homogeneousComponent_eq_zero {k σ : Type*} [Field k] [Infinite k] {q : MvPolynomial σ k} {u : σ → k}
    (h : ∀ c : k, eval (c • u) q = 0) (d : ℕ) : eval u (homogeneousComponent d q) = 0 := by
  classical
  have hom : ∀ (d : ℕ) (c : k), eval (c • u) (homogeneousComponent d q) = c ^ d * eval u (homogeneousComponent d q) := fun d c => by
    have h1 := (homogeneousComponent_isHomogeneous d q).aeval_smul c u
    simpa [aeval_eq_eval] using h1
  let P : Polynomial k := ∑ d ∈ Finset.range (q.totalDegree + 1), Polynomial.monomial d (eval u (homogeneousComponent d q))
  have hP : P = 0 := Polynomial.funext fun c => by
    rw [Polynomial.eval_zero, ← h c]
    conv_rhs => rw [← sum_homogeneousComponent q, map_sum]
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_monomial, hom, mul_comm]
  by_cases hd : d ∈ Finset.range (q.totalDegree + 1)
  · have := congrArg (fun p => p.coeff d) hP
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single d (fun b _ hb => by simp [hb]) (fun h => absurd hd h)] at this
    simpa using this
  · rw [homogeneousComponent_eq_zero, map_zero]
    simpa [Nat.lt_succ_iff] using hd

/-- The `2 × 2` minors of `(M u, u)`, as polynomials in `u`. -/
noncomputable def eigMinor {R : Type*} [CommRing R] {n : ℕ} (M : Fin n × Fin n → R) (q : Fin n × Fin n) : MvPolynomial (Fin n) R :=
  (∑ j, C (M (q.1, j)) * X j) * X q.2 - (∑ j, C (M (q.2, j)) * X j) * X q.1

lemma eval_eigMinor {R : Type*} [CommRing R] {n : ℕ} (M : Fin n × Fin n → R) (q : Fin n × Fin n) (u : Fin n → R) :
    eval u (eigMinor M q) = (∑ j, M (q.1, j) * u j) * u q.2 - (∑ j, M (q.2, j) * u j) * u q.1 := by
  simp [eigMinor]

lemma map_eigMinor {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ} (M : Fin n × Fin n → R) (q : Fin n × Fin n) :
    map f (eigMinor M q) = eigMinor (fun i => f (M i)) q := by
  simp [eigMinor]

/-- **Elimination.** Let `F` be a set of homogeneous polynomials over `k = k̄`. If no nonzero zero of `F` is an eigenvector of the matrix `M₀`, there is
a polynomial `p` in the matrix entries with `p(M₀) ≠ 0` that vanishes at every matrix having an eigenvector among the nonzero zeros of `F`. -/
theorem exists_eigenvector_eliminant {k : Type*} [Field k] [IsAlgClosed k] {n : ℕ} (F : Set (MvPolynomial (Fin n) k))
    (hF : ∀ f ∈ F, ∃ d ≥ 1, f.IsHomogeneous d) (M₀ : Fin n × Fin n → k)
    (h₀ : ∀ u : Fin n → k, (∀ f ∈ F, eval u f = 0) → (∀ q, eval u (eigMinor M₀ q) = 0) → u = 0) :
    ∃ p : MvPolynomial (Fin n × Fin n) k, eval M₀ p ≠ 0 ∧
      ∀ (M : Fin n × Fin n → k) (u : Fin n → k), u ≠ 0 → (∀ f ∈ F, eval u f = 0) → (∀ q, eval u (eigMinor M q) = 0) → eval M p = 0 := by
  classical
  let H : Ideal (MvPolynomial (Fin n) k) := Ideal.span F ⊔ Ideal.span (Set.range (eigMinor M₀))
  have hX : ∀ i, ∃ e, (X i : MvPolynomial (Fin n) k) ^ e ∈ H := fun i => by
    have : (X i : MvPolynomial (Fin n) k) ∈ MvPolynomial.vanishingIdeal k (zeroLocus k H) := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro u hu
      have hu' : ∀ f ∈ H, eval u f = 0 := fun f hf => by simpa [aeval_eq_eval] using (mem_zeroLocus_iff.1 hu) f hf
      rw [h₀ u (fun f hf => hu' f (Ideal.mem_sup_left (Ideal.subset_span hf)))
        (fun q => hu' _ (Ideal.mem_sup_right (Ideal.subset_span ⟨q, rfl⟩)))]
      simp
    rwa [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at this
  choose e he using hX
  let E := ∑ i, e i
  let D := n * E + 1
  let ι := {β : Fin n →₀ ℕ // β ∈ Finset.finsuppAntidiag Finset.univ D}
  let _ : Fintype ι := inferInstanceAs (Fintype {β : Fin n →₀ ℕ // β ∈ Finset.finsuppAntidiag Finset.univ D})
  have hι : ∀ β : ι, ∑ i, β.1 i = D := fun β => (Finset.mem_finsuppAntidiag.1 β.2).1
  have hmon : ∀ β : ι, (monomial β.1 (1 : k)) ∈ H := fun β => by
    obtain ⟨i, hi⟩ : ∃ i, E ≤ β.1 i := by
      by_contra! hcon
      have : ∑ i, β.1 i ≤ ∑ _i : Fin n, E := Finset.sum_le_sum fun i _ => (hcon i).le
      rw [hι] at this
      simp [D] at this
    have h1 : e i ≤ β.1 i := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hi
    have h2 : (monomial β.1 (1 : k)) = monomial (β.1 - Finsupp.single i (e i)) 1 * X i ^ e i := by
      rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, tsub_add_cancel_of_le]
      simpa using h1
    rw [h2]
    exact H.mul_mem_left _ (he i)
  have hdec : ∀ β : ι, ∃ a ∈ Ideal.span F, ∃ r : Fin n × Fin n → MvPolynomial (Fin n) k, a + ∑ q, r q * eigMinor M₀ q = monomial β.1 1 := fun β => by
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (hmon β)
    obtain ⟨r, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hb
    exact ⟨a, ha, r, hab⟩
  choose a ha r hr using hdec
  let Q (M : Fin n × Fin n → k) (β : ι) : MvPolynomial (Fin n) k := a β + ∑ q, r β q * eigMinor M q
  let QG (β : ι) : MvPolynomial (Fin n) (MvPolynomial (Fin n × Fin n) k) := map C (a β) + ∑ q, map C (r β q) * eigMinor X q
  have hQG : ∀ M β, map (eval M) (QG β) = Q M β := fun M β => by
    have hid : ∀ x : MvPolynomial (Fin n) k, map (eval M) (map (C : k →+* MvPolynomial (Fin n × Fin n) k) x) = x := fun x => by
      rw [map_map, show (eval M).comp C = RingHom.id k from RingHom.ext fun c => by simp, map_id]
    simp only [QG, Q, map_add, map_sum, map_mul, hid, map_eigMinor, eval_X]
  let S (M : Fin n × Fin n → k) : Matrix ι ι k := Matrix.of fun β γ => (Q M β).coeff γ.1
  let p := (Matrix.of fun β γ : ι => (QG β).coeff γ.1).det
  have hp : ∀ M, eval M p = (S M).det := fun M => by
    rw [RingHom.map_det]
    congr 1
    ext β γ
    simp [S, ← hQG, coeff_map]
  refine ⟨p, ?_, fun M u hu hFu hMu => ?_⟩
  · have : S M₀ = 1 := by
      ext β γ
      simp only [S, Q, hr, Matrix.of_apply, coeff_monomial, Matrix.one_apply]
      by_cases h : β = γ
      · simp [h]
      · rw [ite_eq_right h, ite_eq_right fun h' => h (Subtype.ext h'.symm)]
    rw [hp, this, Matrix.det_one]
    exact one_ne_zero
  · rw [hp]
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨fun γ => ∏ i, u i ^ γ.1 i, ?_, ?_⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
      intro h
      have h1 := congrFun h ⟨Finsupp.single i D, by simp [Finset.mem_finsuppAntidiag, Finsupp.single_apply]⟩
      rw [Pi.zero_apply, Finset.prod_eq_single i] at h1
      · simp only [Finsupp.single_eq_same] at h1
        exact hi (pow_eq_zero_iff (by simp [D]) |>.1 h1)
      · intro j _ hj
        simp [hj.symm]
      · simp
    · ext β
      have h1 : ∀ c : k, eval (c • u) (Q M β) = 0 := fun c => by
        have h2 : eval (c • u) (a β) = 0 := by
          have : Ideal.span F ≤ RingHom.ker (eval (c • u)) := Ideal.span_le.2 fun f hf => by
            obtain ⟨d, -, hd⟩ := hF f hf
            have h3 := hd.aeval_smul c u
            rw [SetLike.mem_coe, RingHom.mem_ker]
            simpa [aeval_eq_eval, hFu f hf] using h3
          exact this (ha β)
        have h4 : ∀ q, eval (c • u) (eigMinor M q) = 0 := fun q => by
          have h5 := hMu q
          rw [eval_eigMinor] at h5 ⊢
          have h6 : ∀ i, ∑ j, M (i, j) * (c • u) j = c * ∑ j, M (i, j) * u j := fun i => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by simp; ring
          rw [h6, h6, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
          linear_combination c ^ 2 * h5
        simp [Q, h2, h4]
      have h2 := eval_homogeneousComponent_eq_zero h1 D
      have h3 : eval u (homogeneousComponent D (Q M β)) = ∑ γ : ι, (Q M β).coeff γ.1 * ∏ i, u i ^ γ.1 i := by
        have hsub : (homogeneousComponent D (Q M β)).support ⊆ Finset.finsuppAntidiag Finset.univ D := fun γ hγ => by
          have := homogeneousComponent_isHomogeneous D (Q M β) (mem_support_iff.1 hγ)
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at this
          rw [Finset.mem_finsuppAntidiag]
          exact ⟨by simpa using this, Finset.subset_univ _⟩
        rw [eval_eq', Finset.sum_subset hsub fun γ _ hγ => by rw [notMem_support_iff.1 hγ, zero_mul], ← Finset.sum_coe_sort]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [coeff_homogeneousComponent, ite_eq_left]
        rw [Finsupp.degree_eq_sum]
        exact hι γ
      rw [h3] at h2
      simpa [Matrix.mulVec, dotProduct, S] using h2

end Elimination

section Tangent

open _root_.Polynomial

/-- A polynomial identity along a smooth point: if `p(c (g(m) - ε(m))) = 0` for all `k`-points `g` and scalars `c`, then `p(v(m)) = 0` for every tangent
vector `v` at `ε`. -/
theorem eval_tangent_eq_zero {k A σ : Type*} [Field k] [Infinite k] [CommRing A] [Algebra k A] [Algebra.FormallySmooth k A]
    (hA : ∀ a : A, (∀ φ : A →ₐ[k] k, φ a = 0) → a = 0) (δ : A →ₐ[k] DualNumber k) (m : σ → A) (p : MvPolynomial σ k)
    (hp : ∀ (φ : A →ₐ[k] k) (c : k), MvPolynomial.eval (c • fun i => φ (m i) - (δ (m i)).fst) p = 0) :
    MvPolynomial.eval (fun i => (δ (m i)).snd) p = 0 := by
  classical
  let x : σ → A := fun i => m i - algebraMap k A (δ (m i)).fst
  have hx : ∀ d, MvPolynomial.aeval x (MvPolynomial.homogeneousComponent d p) = 0 := fun d => hA _ fun φ => by
    have h1 := eval_homogeneousComponent_eq_zero (hp φ) d
    rw [← h1, ← MvPolynomial.aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 2
    ext i
    simp [x]
  rw [← MvPolynomial.sum_homogeneousComponent p, map_sum]
  refine Finset.sum_eq_zero fun d _ => ?_
  let J : Ideal k[X] := Ideal.span {(X : k[X]) ^ (d + 2)}
  let B := k[X] ⧸ J
  let t : B := Ideal.Quotient.mk J X
  have ht : t ^ (d + 2) = 0 := by
    rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  let I : Ideal B := Ideal.span {t ^ 2}
  have hI : IsNilpotent I := ⟨d + 2, by
    rw [Ideal.span_singleton_pow, ← pow_mul, mul_comm, pow_mul, ht, zero_pow two_ne_zero]; simp⟩
  let ε' : DualNumber k →ₐ[k] B ⧸ I := DualNumber.lift ⟨(Algebra.ofId k _, Ideal.Quotient.mk I t), by
    rw [← map_mul, ← pow_two]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), fun _ => (commute_iff_eq _ _).2 (mul_comm _ _)⟩
  obtain ⟨f, hf⟩ := Algebra.FormallySmooth.exists_lift I hI (ε'.comp δ)
  have h1 : ∀ i, ∃ y : k[X], f (x i) = t * Ideal.Quotient.mk J (C (δ (m i)).snd + X * y) := fun i => by
    have h2 : Ideal.Quotient.mk I (f (m i)) = ε' (δ (m i)) := AlgHom.congr_fun hf (m i)
    have h3 : ε' (δ (m i)) = Ideal.Quotient.mk I (algebraMap k B (δ (m i)).fst + algebraMap k B (δ (m i)).snd * t) := by
      rw [DualNumber.lift_apply_apply]
      simp [Algebra.ofId_apply]
    rw [h3, Ideal.Quotient.eq, Ideal.mem_span_singleton'] at h2
    obtain ⟨y, hy⟩ := h2
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨y, ?_⟩
    have h4 : (Ideal.Quotient.mk J (C (δ (m i)).snd) : B) = algebraMap k B (δ (m i)).snd := rfl
    simp only [x, map_sub, AlgHom.commutes, map_add, map_mul, h4]
    linear_combination -hy
  choose y hy using h1
  have h2 := congrArg f (hx d)
  rw [map_zero, ← AlgHom.comp_apply, MvPolynomial.comp_aeval] at h2
  have h3 : (fun i => f (x i)) = t • fun i => Ideal.Quotient.mk J (C (δ (m i)).snd + X * y i) := funext hy
  have h4 : ∀ q : MvPolynomial σ k, MvPolynomial.aeval (fun i => (Ideal.Quotient.mk J (C (δ (m i)).snd + X * y i) : B)) q =
      Ideal.Quotient.mk J (MvPolynomial.aeval (fun i => C (δ (m i)).snd + X * y i) q) := fun q => by
    have := AlgHom.congr_fun (MvPolynomial.comp_aeval (fun i => C (δ (m i)).snd + X * y i) (Ideal.Quotient.mkₐ k J)) q
    exact this.symm
  change MvPolynomial.aeval (fun i => f (x i)) _ = 0 at h2
  have hs : ∀ z : σ → B, MvPolynomial.aeval (t • z) (MvPolynomial.homogeneousComponent d p) =
      t ^ d * MvPolynomial.aeval z (MvPolynomial.homogeneousComponent d p) := fun z => by
    have := ((MvPolynomial.homogeneousComponent_isHomogeneous d p).map (algebraMap k B)).eval_smul t z
    rwa [MvPolynomial.eval_map, MvPolynomial.eval_map] at this
  rw [h3, hs, h4, ← map_pow, ← map_mul,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, pow_add] at h2
  have h5 := (mul_dvd_mul_iff_left (pow_ne_zero d (X_ne_zero (R := k)))).1 h2
  have h6 := X_dvd_iff.1 ((dvd_pow_self X two_ne_zero).trans h5)
  have h7 := AlgHom.congr_fun (MvPolynomial.comp_aeval (fun i => C (δ (m i)).snd + X * y i) (Polynomial.aeval (0 : k)))
    (MvPolynomial.homogeneousComponent d p)
  rw [AlgHom.comp_apply, Polynomial.aeval_def, Polynomial.eval₂_at_zero, h6, map_zero] at h7
  rw [← MvPolynomial.aeval_eq_eval, h7]
  congr 2
  ext i
  simp

end Tangent

section Conjugates

variable {k : Type u} [Field k]

section Coefficients

variable {A : Type u} [CommRing A] [HopfAlgebra k A] {n : ℕ} (ρ : Comodule k A (Fin n → k))

/-- The matrix coefficients of `ρ` in the standard basis. -/
private noncomputable abbrev coef (q : Fin n × Fin n) : A := ρ.matrixCoeff (Pi.basisFun k (Fin n)) q.1 q.2

/-- `dρ(Ad h D) = ρ(h) dρ(D) ρ(h⁻¹)` in matrix coefficients. -/
private lemma Ad_coef (h : WithConv (A →ₐ[k] k)) (D : PointDerivation k A) (i j : Fin n) :
    Ad h D (coef ρ (i, j)) = ∑ a, h.ofConv (coef ρ (i, a)) * ∑ b, D (coef ρ (a, b)) * h⁻¹.ofConv (coef ρ (b, j)) := by
  have hr : ∀ (g : WithConv (A →ₐ[k] k)) (i j : Fin n), rightTransAlgHom g (coef ρ (i, j)) = ∑ l, g.ofConv (coef ρ (l, j)) • coef ρ (i, l) :=
    fun g i j => by
      have h1 := congrArg (fun f => f (coef ρ (i, j))) (rightTransAlgHom_toLinearMap g)
      simp only [AlgHom.toLinearMap_apply, LinearMap.comp_apply] at h1
      rw [h1, ρ.comul_matrixCoeff]
      simp
  have hl : ∀ (g : WithConv (A →ₐ[k] k)) (i j : Fin n), leftTransAlgHom g (coef ρ (i, j)) = ∑ l, g.ofConv (coef ρ (i, l)) • coef ρ (l, j) :=
    fun g i j => by
      have h1 := congrArg (fun f => f (coef ρ (i, j))) (leftTransAlgHom_toLinearMap g)
      simp only [AlgHom.toLinearMap_apply, LinearMap.comp_apply] at h1
      rw [h1, ρ.comul_matrixCoeff]
      simp
  rw [Ad_apply, conjAlgEquiv_apply, hr]
  simp only [map_sum, map_smul, hl, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- If `ρ(h) u₀` is an eigenvector of `dρ(v)` then `u₀` is an eigenvector of `dρ(Ad(h⁻¹) v)`. -/
private lemma eigen_Ad_inv {v : PointDerivation k A} {h : WithConv (A →ₐ[k] k)} {u₀ : Fin n → k} {l : k}
    (hu : ∀ i, ∑ j, v (coef ρ (i, j)) * ρ.toAutHom h u₀ j = l * ρ.toAutHom h u₀ i) (i : Fin n) :
    ∑ j, Ad h⁻¹ v (coef ρ (i, j)) * u₀ j = l * u₀ i := by
  have h1 : ∀ j, Ad h⁻¹ v (coef ρ (i, j)) * u₀ j =
      ∑ a, h⁻¹.ofConv (coef ρ (i, a)) * ∑ b, v (coef ρ (a, b)) * (h.ofConv (coef ρ (b, j)) * u₀ j) := fun j => by
    rw [Ad_coef, inv_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_assoc, Finset.sum_mul]
    simp only [mul_assoc]
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ a, ∑ j, h⁻¹.ofConv (coef ρ (i, a)) * ∑ b, v (coef ρ (a, b)) * (h.ofConv (coef ρ (b, j)) * u₀ j) =
      l * (h⁻¹.ofConv (coef ρ (i, a)) * ρ.toAutHom h u₀ a) := fun a => by
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [← Finset.mul_sum]
    rw [mul_left_comm, ← hu a]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [toAutHom_apply_matrixCoeff ρ h u₀ b]
  simp only [h2]
  rw [← Finset.mul_sum, ← toAutHom_apply_matrixCoeff ρ h⁻¹ (ρ.toAutHom h u₀) i]
  congr 1
  change (ρ.toAutHom h⁻¹ * ρ.toAutHom h) u₀ i = _
  rw [← map_mul, inv_mul_cancel, map_one]
  rfl

end Coefficients

variable [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

/-- If every element of `G(k)` has an eigenvector in the closed cone over the orbit of `u₀`, so does every element of `Lie G`. -/
private lemma exists_eigenvector_tangent {n : ℕ} (ρ : Comodule k A (Fin n → k)) {u₀ : Fin n → k} (hu₀ : u₀ ≠ 0)
    (hO : IsProjectiveClosed { u | ∃ (c : k) (g : WithConv (A →ₐ[k] k)), c ≠ 0 ∧ u = c • ρ.toAutHom g u₀ })
    (hfix : ∀ g : WithConv (A →ₐ[k] k), ∃ (h : WithConv (A →ₐ[k] k)) (d : k), ρ.toAutHom g (ρ.toAutHom h u₀) = d • ρ.toAutHom h u₀)
    (v : PointDerivation k A) :
    ∃ (h : WithConv (A →ₐ[k] k)) (l : k), ∀ i, ∑ j, v (coef ρ (i, j)) * ρ.toAutHom h u₀ j = l * ρ.toAutHom h u₀ i := by
  classical
  obtain ⟨F, hF, hFO⟩ := isProjectiveClosed_exists_homogeneous hO
  let M₀ : Fin n × Fin n → k := fun q => v (coef ρ q)
  -- an eigenvector of `dρ(v)` in the cone over the orbit
  obtain ⟨u, hu, hFu, hMu⟩ : ∃ u, u ≠ 0 ∧ (∀ f ∈ F, MvPolynomial.eval u f = 0) ∧ ∀ q, MvPolynomial.eval u (eigMinor M₀ q) = 0 := by
    by_contra! hcon
    obtain ⟨p, hp₀, hp⟩ := exists_eigenvector_eliminant F hF M₀ fun u h1 h2 => by
      by_contra hu
      obtain ⟨q, hq⟩ := hcon u hu h1
      exact hq (h2 q)
    have _ : Algebra.Smooth k A := smooth_of_reduced_hopfAlgebra
    have h0 : ∀ a : A, (∀ φ : A →ₐ[k] k, φ a = 0) → a = 0 := fun a ha => (isNilpotent_of_forall_algHom_eq_zero ha).eq_zero
    have h1 := eval_tangent_eq_zero h0 v.toDualAlgHom (coef ρ) p fun φ c => by
      obtain ⟨h, d, hd'⟩ := hfix (toConv φ)
      have hne : ρ.toAutHom h u₀ ≠ 0 := fun h0 => hu₀ ((ρ.toAutHom h).injective (h0.trans (map_zero _).symm))
      refine hp _ (ρ.toAutHom h u₀) hne ((hFO _ hne).1 ⟨1, h, one_ne_zero, (one_smul _ _).symm⟩) fun q => ?_
      have h3 : ∀ i, ∑ j, (c • fun q => φ (coef ρ q) - (v.toDualAlgHom (coef ρ q)).fst) (i, j) * ρ.toAutHom h u₀ j =
          c * (d - 1) * ρ.toAutHom h u₀ i := fun i => by
        have h4 := congrFun hd' i
        rw [toAutHom_apply_matrixCoeff, Pi.smul_apply, smul_eq_mul] at h4
        have h5 : ∑ j, (v.toDualAlgHom (coef ρ (i, j))).fst * ρ.toAutHom h u₀ j = ρ.toAutHom h u₀ i := by
          simp [coef, ρ.counit_matrixCoeff]
        have h6 : ∀ j, (c • fun q => φ (coef ρ q) - (v.toDualAlgHom (coef ρ q)).fst) (i, j) * ρ.toAutHom h u₀ j =
            c * (φ (coef ρ (i, j)) * ρ.toAutHom h u₀ j) - c * ((v.toDualAlgHom (coef ρ (i, j))).fst * ρ.toAutHom h u₀ j) := fun j => by
          simp only [Pi.smul_apply, smul_eq_mul]; ring
        simp only [h6]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h5]
        have h7 : ∑ j, φ (coef ρ (i, j)) * ρ.toAutHom h u₀ j = d * ρ.toAutHom h u₀ i := h4
        rw [h7]; ring
      rw [eval_eigMinor, h3, h3]
      ring
    refine hp₀ ?_
    simpa [M₀] using h1
  obtain ⟨c, h, hc, rfl⟩ := (hFO u hu).2 hFu
  obtain ⟨l, hl⟩ : ∃ l, ρ.toAutHom h u₀ l ≠ 0 := Function.ne_iff.1 fun h0 => hu (by
    rw [h0]; exact smul_zero c)
  refine ⟨h, (∑ j, v (coef ρ (l, j)) * ρ.toAutHom h u₀ j) / ρ.toAutHom h u₀ l, fun i => ?_⟩
  have h1 := hMu (i, l)
  rw [eval_eigMinor] at h1
  have h2 : ∀ i, ∑ j, M₀ (i, j) * (c • ρ.toAutHom h u₀) j = c * ∑ j, v (coef ρ (i, j)) * ρ.toAutHom h u₀ j := fun i => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [M₀, Pi.smul_apply, smul_eq_mul]; ring
  change (∑ j, M₀ (i, j) * (c • ρ.toAutHom h u₀) j) * (c • ρ.toAutHom h u₀) l -
    (∑ j, M₀ (l, j) * (c • ρ.toAutHom h u₀) j) * (c • ρ.toAutHom h u₀) i = 0 at h1
  rw [h2, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at h1
  rw [div_mul_eq_mul_div, eq_div_iff hl]
  have h3 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  refine mul_left_cancel₀ h3 ?_
  linear_combination h1

/-- **`Lie G` is the union of the Lie algebras of the Borel subgroups**, for `G` connected, in any characteristic. -/
theorem exists_Ad_mem_lieBorel (I_B : Ideal A) (hB : IsBorelIdeal k A I_B) (v : PointDerivation k A) :
    ∃ h : WithConv (A →ₐ[k] k), Ad h⁻¹ v ∈ pointDerivationKill (k := k) I_B := by
  classical
  have _ : I_B.IsHopfIdeal k := hB.1
  obtain ⟨N, ρ₁, hsch, hk⟩ := chevalley_semi_invariant (k := k) (A := A) I_B
  let w₀ : Fin (N + 1) → k := Pi.single 0 1
  have hw₀ : w₀ ≠ 0 := fun h => one_ne_zero (α := k) (by simpa [w₀] using congrFun h 0)
  have hstab₁ : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A I_B g ↔ g ∈ stabLineSubgroup ρ₁ w₀ := fun g => by
    rw [hk g]
    refine ⟨fun ⟨c, hc⟩ => ⟨c, fun hc0 => ?_, hc⟩, fun ⟨c, _, hc⟩ => ⟨c, hc⟩⟩
    rw [hc0, zero_smul] at hc
    exact hw₀ ((ρ₁.toAutHom g).injective (hc.trans (map_zero _).symm))
  obtain ⟨mF, -, ρF, v₀, hv₀, hstab, hO⟩ := exists_closed_orbit_tensor_with_borel I_B hB ρ₁ w₀ hw₀ hstab₁
  have hu₀ : tensorVecFin v₀ w₀ ≠ 0 := tensorVecFin_ne_zero hv₀ hw₀
  have hco : ∀ (a a' : Fin mF) (b b' : Fin (N + 1)), coef (tensorComoduleFin ρF ρ₁) (finProdFinEquiv (a, b), finProdFinEquiv (a', b')) =
      ρF.matrixCoeff (Pi.basisFun k (Fin mF)) a a' * ρ₁.matrixCoeff (Pi.basisFun k (Fin (N + 1))) b b' := fun a a' b b' => by
    simp only [coef, tensorComoduleFin, comoduleOfMatrix_matrixCoeff, Matrix.of_apply, Equiv.symm_apply_apply]
  generalize tensorComoduleFin ρF ρ₁ = ρ at hstab hO hco
  generalize hu : tensorVecFin v₀ w₀ = u₀ at hstab hO hu₀
  obtain ⟨h, lam, heig⟩ := exists_eigenvector_tangent ρ hu₀ hO (fun g => by
    obtain ⟨h, hh⟩ := exists_conj_mem_borel I_B hB g
    obtain ⟨d, -, hd⟩ := (hstab _).1 hh
    refine ⟨h, d, ?_⟩
    have h2 := congrArg (ρ.toAutHom h) hd
    rw [map_smul] at h2
    rw [← h2]
    change (ρ.toAutHom g * ρ.toAutHom h) u₀ = (ρ.toAutHom h * ρ.toAutHom _) u₀
    rw [← map_mul, ← map_mul]
    congr 2
    group) v
  refine ⟨h, ?_⟩
  have hw := eigen_Ad_inv ρ heig
  generalize Ad h⁻¹ v = w at hw ⊢
  subst hu
  -- `w` stabilises the line `k w₀` of `ρ₁`
  obtain ⟨i₀, hi₀⟩ : ∃ i, v₀ i ≠ 0 := Function.ne_iff.1 hv₀
  have hzero : ∀ i : Fin (N + 1), i ≠ 0 → w (ρ₁.matrixCoeff (Pi.basisFun k (Fin (N + 1))) i 0) = 0 := fun i hi => by
    have h1 := hw (finProdFinEquiv (i₀, i))
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type] at h1
    simp only [hco, PointDerivation.apply_mul, ρF.counit_matrixCoeff, ρ₁.counit_matrixCoeff, tensorVecFin, Equiv.symm_apply_apply, w₀] at h1
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hi, ite_false, add_zero, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq] at h1
    exact (mul_eq_zero.1 h1).resolve_right hi₀
  have hkill := (hsch (DualNumber k) (toConv w.toDualAlgHom)).2 fun i hi => by
    ext
    · change (w.toDualAlgHom _).fst = _
      rw [PointDerivation.toDualAlgHom_fst, ρ₁.counit_matrixCoeff, ite_eq_right hi]; rfl
    · change (w.toDualAlgHom _).snd = _
      rw [PointDerivation.toDualAlgHom_snd, hzero i hi]; rfl
  intro a ha
  have h1 := congrArg TrivSqZeroExt.snd (hkill a ha)
  exact (w.toDualAlgHom_snd a).symm.trans h1

end Conjugates

section Nilpotent

variable {k : Type u} [Field k]

/-- Homomorphisms preserve nilpotent elements of Lie algebras. -/
theorem isLocNil_map {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B] (f : A →ₐc[k] B) {v : PointDerivation k B}
    (hv : IsLocNil v) : IsLocNil (PointDerivation.map f v) := by
  classical
  have h1 : ∀ a, invDeriv v (f a) = f (invDeriv (PointDerivation.map f v) a) := fun a => by
    let 𝓡 := Coalgebra.Repr.arbitrary k a
    rw [invDeriv_repr _ 𝓡, map_sum]
    refine (invDeriv_repr v (𝓡.induced f.toCoalgHom)).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_smul]
    rfl
  have h2 : ∀ (n : ℕ) (a : A), (invDeriv v ^ n) (f a) = f ((invDeriv (PointDerivation.map f v) ^ n) a) := fun n => by
    induction n with
    | zero => exact fun a => rfl
    | succ n ih => exact fun a => by rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, h1, ih]
  intro a
  obtain ⟨N, hN⟩ := hv (f a)
  refine ⟨N, fun n hn => ?_⟩
  have := hN n hn
  rwa [h2, CoalgHomClass.counit_comp_apply] at this

/-- The Lie algebra of a diagonalisable group has no nonzero nilpotent element. -/
theorem eq_zero_of_isLocNil_of_bialgEquiv {B M : Type u} [CommRing B] [HopfAlgebra k B] [AddCommGroup M] (e : B ≃ₐc[k] DiagHopf k M)
    {v : PointDerivation k B} (hv : IsLocNil v) : v = 0 := by
  have h1 : v.toLinearMap = 0 := by
    apply LinearMap.ext_on (span_groupLike_eq_top_of_bialgEquiv e)
    rintro _ ⟨x, rfl⟩
    have h2 : invDeriv v x.val = v x.val • x.val := by
      change TensorProduct.rid k B (v.toLinearMap.lTensor B (Coalgebra.comul (R := k) x.val)) = _
      rw [x.isGroupLikeElem_val.comul_eq_tmul_self]
      rfl
    have h3 : ∀ n : ℕ, (invDeriv v ^ n) x.val = v x.val ^ n • x.val := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, mul_apply_eq_comp, h2, map_smul, ih, smul_smul, pow_succ']
    obtain ⟨N, hN⟩ := hv x.val
    have h4 := hN N le_rfl
    rw [h3, map_smul, x.isGroupLikeElem_val.counit_eq_one, smul_eq_mul, mul_one] at h4
    exact eq_zero_of_pow_eq_zero h4
  ext a
  exact LinearMap.congr_fun h1 a

variable [IsAlgClosed k]

/-- The Lie algebra of a torus has no nonzero nilpotent element. -/
theorem eq_zero_of_isLocNil_of_isTorus {B : Type u} [CommRing B] [HopfAlgebra k B] (I : Ideal B) [I.IsHopfIdeal k]
    (hT : IsTorus k (Spec[k] (B ⧸ I))) {v : PointDerivation k (B ⧸ I)} (hv : IsLocNil v) : v = 0 := by
  obtain ⟨r, ⟨e⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus hT
  exact eq_zero_of_isLocNil_of_bialgEquiv e hv

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
/-- If `P_σ = G`, the weight-zero part of a nilpotent element is nilpotent. -/
private lemma isLocNil_pdWeightProj_zero_of_eq_bot {σ : Cocharacter k (Spec[k] A)} (hP : dynamicParabolicIdeal k A σ = ⊥)
    {v : PointDerivation k A} (hv : IsLocNil v) : IsLocNil (pdWeightProj σ 0 v) := by
  have h : PointDerivation.map (limitBialgHom σ hP) v = pdWeightProj σ 0 v := by
    ext a
    rw [pdWeightProj_apply, PointDerivation.map_apply, limitBialgHom_apply]
  rw [← h]
  exact isLocNil_map _ hv

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
/-- An element of `Lie G` killing the Hopf ideal `I` comes from `Lie (A ⧸ I)`. -/
private lemma exists_map_mk_eq (I : Ideal A) [I.IsHopfIdeal k] {v : PointDerivation k A} (hv : v ∈ pointDerivationKill (k := k) I) :
    ∃ w : PointDerivation k (A ⧸ I), PointDerivation.map (Bialgebra.Quotient.mkBialgHom (R := k) I) w = v :=
  ⟨(pointDerivationQuotEquiv (k := k) I).symm ⟨v, hv⟩, congrArg Subtype.val ((pointDerivationQuotEquiv (k := k) I).apply_symm_apply ⟨v, hv⟩)⟩

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
private lemma dynamicParabolicIdeal_cocharRestrict_self {c : Cocharacter k (Spec[k] A)} (I : Ideal A) [I.IsHopfIdeal k]
    (hI : dynamicParabolicIdeal k A c = I) (hc : CocharFactorsThrough I c) :
    dynamicParabolicIdeal k (A ⧸ I) (cocharRestrict I c hc) = ⊥ := by
  rw [← map_mk_dynamicParabolicIdeal I c hc, hI]
  exact Ideal.map_quotient_self I

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
private lemma map_mk_pdWeightProj {c : Cocharacter k (Spec[k] A)} (I : Ideal A) [I.IsHopfIdeal k]
    (hc : CocharFactorsThrough I c) (w : PointDerivation k (A ⧸ I)) :
    PointDerivation.map (Bialgebra.Quotient.mkBialgHom (R := k) I) (pdWeightProj (k := k) (A := A ⧸ I) (cocharRestrict I c hc) 0 w) =
      pdWeightProj c 0 (PointDerivation.map (Bialgebra.Quotient.mkBialgHom (R := k) I) w) := by
  ext a
  rw [PointDerivation.map_apply, pdWeightProj_apply, pdWeightProj_apply, PointDerivation.map_apply]
  exact congrArg w (dynCoeff_cocharRestrict I c hc 0 a)

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
/-- The weight-zero part of a nilpotent element of `Lie P_G(c)` is nilpotent. -/
private lemma isLocNil_pdWeightProj_zero {c : Cocharacter k (Spec[k] A)} (I : Ideal A) [I.IsHopfIdeal k]
    (hI : dynamicParabolicIdeal k A c = I) (hc : CocharFactorsThrough I c) {v : PointDerivation k A} (hv : IsLocNil v)
    (hP : v ∈ pointDerivationKill (k := k) I) : IsLocNil (pdWeightProj c 0 v) := by
  obtain ⟨w, rfl⟩ := exists_map_mk_eq I hP
  rw [← map_mk_pdWeightProj I hc, isLocNil_map_iff]
  exact isLocNil_pdWeightProj_zero_of_eq_bot (dynamicParabolicIdeal_cocharRestrict_self I hI hc) ((isLocNil_map_iff I w).1 hv)

omit [Algebra.FiniteType k A] [IsDomain A] in
/-- If `L_G(c)` is a torus, a nilpotent element of `Lie P_G(c)` lies in `Lie U_G(c)`. -/
theorem mem_lieUnipotent_of_isLocNil {c : Cocharacter k (Spec[k] A)}
    (hL : IsTorus k (Spec[k] (A ⧸ dynamicLeviIdeal k A c))) {v : PointDerivation k A} (hv : IsLocNil v)
    (hP : v ∈ pointDerivationKill (k := k) (dynamicParabolicIdeal k A c)) : v ∈ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c) := by
  have hnil := isLocNil_pdWeightProj_zero _ rfl (cocharFactorsThrough_dynamicParabolicIdeal c) hv hP
  rw [mem_pointDerivationKill_dynamicUnipotent_iff]
  rw [mem_pointDerivationKill_dynamicParabolic_iff] at hP
  intro n hn
  rcases hn.lt_or_eq with hn | rfl
  · exact hP n hn
  obtain ⟨w, hw⟩ := exists_map_mk_eq (dynamicLeviIdeal k A c)
    ((mem_pointDerivationKill_dynamicLevi_iff c (pdWeightProj c 0 v)).2 fun m hm => by rw [pdWeightProj_comp, ite_eq_right hm])
  rw [← hw] at hnil ⊢
  rw [eq_zero_of_isLocNil_of_isTorus _ hL ((isLocNil_map_iff _ w).1 hnil), map_zero]

variable (k A) in
/-- **Nilpotent elements lie in nilradicals of Borel subalgebras** (Borel, *Linear Algebraic Groups*, 14.25), proved: for `G` connected reductive over
`k = k̄`, every nilpotent element of `Lie G` lies in `Lie R_u(B)` for some Borel subgroup `B`. -/
theorem nilpotentMemLieBorelRadical : NilpotentMemLieBorelRadical k A := fun hred v hv => by
  obtain ⟨I, hT⟩ := exists_isMaxTorusIdeal (k := k) A
  have := hT.isHopfIdeal
  have := hT.isDomain
  obtain ⟨y, hy⟩ := exists_isRegularCochar I hT.isTorus
  obtain ⟨c, hc, hcy⟩ := exists_cocharLatticeOf_eq I hT.isTorus y
  have hreg : IsRegularCochar I hT.isTorus (cocharLatticeOf I c hc) := hcy ▸ hy
  have hB := isBorelIdeal_dynamicParabolicIdeal_of_isRegularCochar I hred hT c hc hreg
  have hL : IsTorus k (Spec[k] (A ⧸ dynamicLeviIdeal k A c)) :=
    isTorus_quotient_of_eq (dynamicLeviIdeal_eq_of_isRegularCochar I hred hT c hc hreg).symm hT.isTorus
  obtain ⟨h, hh⟩ := exists_Ad_mem_lieBorel _ hB v
  have hn : IsLocNil (Ad h⁻¹ v) := isLocNil_map (conjBialgEquiv h⁻¹).toBialgHom hv
  have h1 := mem_lieUnipotent_of_isLocNil hL hn hh
  have h2 : v ∈ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A (cocharConj h c)) := by
    rw [pointDerivationKill_dynamicUnipotentIdeal_cocharConj]
    exact ⟨_, h1, Ad_apply_Ad_inv h v⟩
  have hB' : IsBorelIdeal k A (dynamicParabolicIdeal k A (cocharConj h c)) := by
    rw [dynamicParabolicIdeal_cocharConj]
    exact hB.comap_bialgEquiv (conjBialgEquiv h)
  refine ⟨_, hB'.1, hB', ?_⟩
  rwa [unipotentRadicalIdealOf_dynamicParabolicIdeal hred]

end Nilpotent

section Unstable

open scoped MonObj

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

/-- Every Borel subgroup of a connected reductive group is `P_c` for some cocharacter `c`. -/
private lemma exists_dynamicParabolicIdeal_eq_of_isBorelIdeal
    (hred : IsReductive k (Spec[k] A)) {I_B : Ideal A}
    (hB : IsBorelIdeal k A I_B) :
    ∃ c : Cocharacter k (Spec[k] A), dynamicParabolicIdeal k A c = I_B := by
  obtain ⟨I, hT⟩ := exists_isMaxTorusIdeal (k := k) A
  have := hT.isHopfIdeal
  have := hT.isDomain
  obtain ⟨y, hy⟩ := exists_isRegularCochar I hT.isTorus
  obtain ⟨c, hc, hcy⟩ := exists_cocharLatticeOf_eq I hT.isTorus y
  obtain ⟨g, hg⟩ := borelIdeals_conjugate
    (isBorelIdeal_dynamicParabolicIdeal_of_isRegularCochar I hred hT c hc (hcy ▸ hy)) hB
  exact ⟨cocharConj g c, (dynamicParabolicIdeal_cocharConj g c).trans hg⟩

/-- A nonzero nilpotent `v ∈ Lie G` has `m(v, ν) > 0` for some `ν` (from Borel 14.25). -/
lemma exists_minWeight_pos_of_isLocNil
    (hred : IsReductive k (Spec[k] A)) {v : PointDerivation k A} (hv : v ≠ 0)
    (hnil : IsLocNil v) :
    ∃ ν : Cocharacter k (Spec[k] A), 0 < minWeight ν v := by
  obtain ⟨I_B, _, hB, hvB⟩ := nilpotentMemLieBorelRadical k A hred v hnil
  obtain ⟨c, rfl⟩ := exists_dynamicParabolicIdeal_eq_of_isBorelIdeal hred hB
  rw [unipotentRadicalIdealOf_dynamicParabolicIdeal hred c] at hvB
  exact ⟨c, minWeight_pos_of_mem_lieUnipotent hv hvB⟩

end Unstable

section Disconnected

open scoped MonObj

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

/-- A nonzero nilpotent `v ∈ Lie G` has `m(v, ν) > 0` for some `ν` (from Borel 14.25 for `G°`). -/
lemma exists_minWeight_pos_of_isLocNil_disc
    (hred : IsReductive k (Spec[k] A)) {v : PointDerivation k A} (hv : v ≠ 0)
    (hnil : IsLocNil v) :
    ∃ ν : Cocharacter k (Spec[k] A), 0 < minWeight ν v := by
  have _ : _root_.IsReduced A := isReduced_of_isReductive hred
  obtain ⟨v₀, rfl⟩ : ∃ w, PointDerivation.map
      (Bialgebra.Quotient.mkBialgHom (R := k) (identityComponentIdeal k A)) w = v :=
    (bijective_subgroupLieMap_identityComponentIdeal k A).2 v
  have hv₀ : v₀ ≠ 0 := by rintro rfl; exact hv (map_zero _)
  -- Stated separately: inline, unifying the structures on the quotient ring is very slow.
  have hred₀ := isReductive_quotient_identityComponentIdeal hred
  have hnil₀ : IsLocNil v₀ := (isLocNil_map_iff _ v₀).1 hnil
  obtain ⟨ν, hν⟩ := exists_minWeight_pos_of_isLocNil hred₀ hv₀ hnil₀
  refine ⟨Cocharacter.map k (ofBialgHom
    (Bialgebra.Quotient.mkBialgHom (R := k) (identityComponentIdeal k A))) ν, hν.trans_eq ?_⟩
  unfold minWeight
  congr 1
  ext n
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← pdWeightProj_map]
  exact (map_ne_zero_iff _ (subgroupLieMap_injective (identityComponentIdeal k A))).symm

end Disconnected

end GroupScheme
end AlgebraicGeometry
