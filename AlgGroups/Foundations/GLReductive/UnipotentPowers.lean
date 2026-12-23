/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Foundations.Linear
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.LinearAlgebra.Matrix.CharP

/-!
# Powers of unipotent matrices

Here a square matrix `g` is called unipotent if `g - 1` is nilpotent.

* `isNilpotent_sub_one_of_unitriangular`: an upper unitriangular matrix is unipotent.
* `exists_pow_char_pow_eq_one_of_isNilpotent_sub_one`,
  `isNilpotent_sub_one_of_pow_char_pow_eq_one`: in characteristic `p`, the unipotent elements of
  `GL_n(k)` are exactly the elements of `p`-power order.
* `isNilpotent_sub_one_of_pow_apply_eq_eval`: in characteristic `0`, a matrix `y` such that every
  entry of `y ^ j` is a polynomial function of `j` is unipotent.
* `GLHopf.exists_polynomial_eval_pow`: in characteristic `0`, for `g` unipotent, every regular
  function on `GL_m` evaluated at `g ^ j` is a polynomial function of `j`.
-/

open scoped Matrix fwdDiff

namespace AlgebraicGeometry

namespace GroupScheme

universe u

/-- An upper unitriangular matrix over a commutative ring is unipotent. -/
theorem isNilpotent_sub_one_of_unitriangular {m : ℕ} {A : Type*} [CommRing A]
    (M : Matrix (Fin m) (Fin m) A) (hlow : ∀ i j : Fin m, j < i → M i j = 0)
    (hdiag : ∀ i : Fin m, M i i = 1) : IsNilpotent (M - 1) := by
  have key : ∀ r : ℕ, ∀ i j : Fin m, ¬ (i.val + r ≤ j.val) → ((M - 1) ^ r) i j = 0 := by
    intro r
    induction r with
    | zero =>
      intro i j h
      simp only [pow_zero, Matrix.one_apply]
      rw [ite_eq_right]
      intro hij
      subst hij
      exact h (by simp)
    | succ r ih =>
      intro i j h
      rw [pow_succ, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : i.val + r ≤ k.val
      · have hjk : j.val ≤ k.val := by omega
        have h0 : (M - 1) k j = 0 := by
          rcases lt_or_eq_of_le hjk with hlt | heq
          · have hlt' : j < k := hlt
            simp [Matrix.sub_apply, hlow k j hlt', ne_of_gt hlt']
          · have : k = j := Fin.ext heq.symm
            subst this
            simp [hdiag]
        rw [h0, mul_zero]
      · rw [ih i k hk, zero_mul]
  refine ⟨m, ?_⟩
  ext i j
  exact key m i j (by have := j.isLt; omega)

/-- In characteristic `p`, if `g - 1` is nilpotent then `g ^ (p ^ r) = 1` for suitable `r`. -/
theorem exists_pow_char_pow_eq_one_of_isNilpotent_sub_one {n k : Type*} [Fintype n]
    [DecidableEq n] [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (g : Matrix.GeneralLinearGroup n k)
    (hg : IsNilpotent ((g : Matrix n n k) - 1)) : ∃ r : ℕ, g ^ (p ^ r) = 1 := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨N, hN⟩ := hg
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  refine ⟨N, ?_⟩
  have hle : N ≤ p ^ N := (Nat.lt_pow_self hp).le
  have h0 : ((g : Matrix n n k) - 1) ^ (p ^ N) = 0 := by
    rw [← Nat.sub_add_cancel hle, pow_add, hN, mul_zero]
  rw [sub_pow_char_pow_of_commute _ _ (Commute.one_right _), one_pow, sub_eq_zero] at h0
  ext1
  simpa using h0

/-- In characteristic `p`, an element of `GL_n(k)` of `p`-power order is unipotent. -/
theorem isNilpotent_sub_one_of_pow_char_pow_eq_one {n k : Type*} [Fintype n] [DecidableEq n]
    [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (g : Matrix.GeneralLinearGroup n k) (r : ℕ)
    (hg : g ^ (p ^ r) = 1) : IsNilpotent ((g : Matrix n n k) - 1) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact ⟨0, Subsingleton.elim _ _⟩
  refine ⟨p ^ r, ?_⟩
  rw [sub_pow_char_pow_of_commute _ _ (Commute.one_right _), one_pow, sub_eq_zero]
  simpa using congrArg (fun u : Matrix.GeneralLinearGroup n k => (u : Matrix n n k)) hg

/-- In characteristic `0`, if every entry of `y ^ j` is a polynomial function of `j : ℕ`, then `y`
is unipotent. (The `M`-th forward difference of a polynomial of degree `< M` vanishes.) -/
theorem isNilpotent_sub_one_of_pow_apply_eq_eval {n k : Type*} [Fintype n] [DecidableEq n]
    [Field k] [CharZero k] (y : Matrix n n k)
    (h : ∀ a b : n, ∃ p : Polynomial k, ∀ j : ℕ, (y ^ j) a b = p.eval (j : k)) :
    IsNilpotent (y - 1) := by
  choose p hp using h
  set M : ℕ := Finset.univ.sup (fun ab : n × n => (p ab.1 ab.2).natDegree) + 1 with hM
  refine ⟨M, ?_⟩
  ext a b
  have hdeg : (p a b).natDegree < M :=
    Nat.lt_succ_of_le (Finset.le_sup (f := fun ab : n × n => (p ab.1 ab.2).natDegree)
      (Finset.mem_univ (a, b)))
  have h1 : (y - 1) ^ M = ∑ i ∈ Finset.range (M + 1),
      (((-1 : ℤ) ^ (M - i) * M.choose i : ℤ)) • y ^ i := by
    rw [sub_eq_add_neg, (Commute.one_right y).neg_right.add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ((-1 : Matrix n n k) ^ (M - i) * (M.choose i : Matrix n n k)) =
        ((((-1 : ℤ) ^ (M - i) * M.choose i : ℤ)) : Matrix n n k) := by
      push_cast; rfl
    rw [mul_assoc, this, ← Int.cast_comm, zsmul_eq_mul]
  have h2 : Δ_[(1 : k)]^[M] (p a b).eval 0 = 0 :=
    congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hdeg) 0
  rw [fwdDiff_iter_eq_sum_shift] at h2
  rw [h1, Matrix.sum_apply]
  simp only [Matrix.smul_apply, Matrix.zero_apply, hp]
  rw [← h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

/-- A unipotent matrix over a field has determinant `1`. -/
theorem det_eq_one_of_isNilpotent_sub_one {n k : Type*} [Fintype n] [DecidableEq n] [Field k]
    (g : Matrix n n k) (hg : IsNilpotent (g - 1)) : g.det = 1 := by
  have h1 := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hg
  have h2 : (g - 1).charpoly = Polynomial.X ^ Fintype.card n := sub_eq_zero.mp h1.eq_zero
  have h3 := Matrix.eval_charpoly (g - 1) (-1)
  rw [h2] at h3
  have h4 : Matrix.scalar n (-1 : k) - (g - 1) = -g := by
    ext i j
    by_cases h : i = j
    · simp [h, Matrix.scalar_apply]; ring
    · simp [h, Matrix.scalar_apply]
  rw [h4, Matrix.det_neg] at h3
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at h3
  have hne : ((-1 : k) ^ Fintype.card n) ≠ 0 := pow_ne_zero _ (by simp)
  exact mul_left_cancel₀ hne (by rw [← h3, mul_one])

section Poly

variable {k : Type u} [Field k] {m : Type} [Fintype m] [DecidableEq m]

/-- The `k`-point of `GL_m` given by `g ^ j`, as an algebra homomorphism on `GLHopf k m`. -/
noncomputable def evalPow (g : Matrix.GeneralLinearGroup m k) (j : ℕ) : GLHopf k m →ₐ[k] k :=
  ((GLHopf.pointsEquiv k k m).symm (g ^ j)).ofConv

lemma evalPow_glX (g : Matrix.GeneralLinearGroup m k) (j : ℕ) (a b : m) :
    evalPow g j (glX k m a b) = ((g : Matrix m m k) ^ j) a b := by
  simp [GLHopf.pointsEquiv, evalPow]

lemma evalPow_det (g : Matrix.GeneralLinearGroup m k) (hdet : (g : Matrix m m k).det = 1)
    (j : ℕ) : evalPow g j (matToGL k m (detPoly k m)) = 1 := by
  rw [← glGenericMatrix_det]
  have h1 : (evalPow g j).toRingHom.mapMatrix (glGenericMatrix k m) = (g : Matrix m m k) ^ j := by
    ext a b
    exact evalPow_glX g j a b
  have h2 := RingHom.map_det (evalPow g j).toRingHom (glGenericMatrix k m)
  rw [h1, Matrix.det_pow, hdet, one_pow] at h2
  exact h2

variable [CharZero k]

/-- For unipotent `g`, every entry of `g ^ j` is a polynomial function of `j`. -/
lemma exists_polynomial_pow_apply (g : Matrix m m k) (hg : IsNilpotent (g - 1)) (a b : m) :
    ∃ P : Polynomial k, ∀ j : ℕ, (g ^ j) a b = P.eval (j : k) := by
  obtain ⟨Nn, hN⟩ := hg
  set N : Matrix m m k := g - 1 with hNdef
  refine ⟨∑ i ∈ Finset.range Nn,
    Polynomial.C (((i.factorial : k))⁻¹ * (N ^ i) a b) * descPochhammer k i, fun j => ?_⟩
  have h1 : g ^ j = ∑ i ∈ Finset.range (j + 1), N ^ i * (j.choose i : Matrix m m k) := by
    have : g = N + 1 := by rw [hNdef, sub_add_cancel]
    rw [this, (Commute.one_right N).add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_pow, mul_one]
  have h2 : (g ^ j) a b = ∑ i ∈ Finset.range (j + 1), (N ^ i) a b * (j.choose i : k) := by
    rw [h1, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← nsmul_eq_mul', Matrix.smul_apply, nsmul_eq_mul, mul_comm]
  have h3 : ∑ i ∈ Finset.range (j + 1), (N ^ i) a b * (j.choose i : k) =
      ∑ i ∈ Finset.range Nn, (N ^ i) a b * (j.choose i : k) := by
    have hA : ∑ i ∈ Finset.range (j + 1), (N ^ i) a b * (j.choose i : k) =
        ∑ i ∈ Finset.range (j + 1 + Nn), (N ^ i) a b * (j.choose i : k) := by
      refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) ?_
      intro i _ hi
      have : j < i := by simpa using hi
      simp [Nat.choose_eq_zero_of_lt this]
    have hB : ∑ i ∈ Finset.range Nn, (N ^ i) a b * (j.choose i : k) =
        ∑ i ∈ Finset.range (j + 1 + Nn), (N ^ i) a b * (j.choose i : k) := by
      refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) ?_
      intro i _ hi
      have : Nn ≤ i := by simpa using hi
      rw [pow_eq_zero_of_le this hN]
      simp
    rw [hA, hB]
  rw [h2, h3, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose]
  have hf : (i.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  push_cast
  field_simp

end Poly

/-- In characteristic `0`, for unipotent `g ∈ GL_m(k)`, every regular function on `GL_m`
evaluated at `g ^ j` is a polynomial function of `j : ℕ`. -/
theorem GLHopf.exists_polynomial_eval_pow (k : Type u) [Field k] [CharZero k] (m : Type)
    [Fintype m] [DecidableEq m] (g : Matrix.GeneralLinearGroup m k)
    (hg : IsNilpotent ((g : Matrix m m k) - 1)) (f : GLHopf k m) :
    ∃ p : Polynomial k, ∀ j : ℕ,
      ((GLHopf.pointsEquiv k k m).symm (g ^ j)).ofConv f = p.eval (j : k) := by
  have hdet : (g : Matrix m m k).det = 1 := det_eq_one_of_isNilpotent_sub_one _ hg
  let S : Subalgebra k (GLHopf k m) :=
    { carrier := {f | ∃ p : Polynomial k, ∀ j : ℕ, evalPow g j f = p.eval (j : k)}
      mul_mem' := by
        rintro x y ⟨p, hp⟩ ⟨q, hq⟩
        exact ⟨p * q, fun j => by rw [map_mul, hp, hq, Polynomial.eval_mul]⟩
      one_mem' := ⟨1, fun j => by simp⟩
      add_mem' := by
        rintro x y ⟨p, hp⟩ ⟨q, hq⟩
        exact ⟨p + q, fun j => by rw [map_add, hp, hq, Polynomial.eval_add]⟩
      zero_mem' := ⟨0, fun j => by simp⟩
      algebraMap_mem' := fun c => ⟨Polynomial.C c, fun j => by simp⟩ }
  have hX : ∀ a b : m, glX k m a b ∈ S := by
    intro a b
    obtain ⟨P, hP⟩ := exists_polynomial_pow_apply (g : Matrix m m k) hg a b
    refine ⟨P, fun j => ?_⟩
    rw [evalPow_glX]
    exact hP j
  have hMat : ∀ q : MatBialg k m, matToGL k m q ∈ S := by
    intro q
    let ψ : MatBialg k m →ₐ[k] S := MvPolynomial.aeval fun p => ⟨glX k m p.1 p.2, hX p.1 p.2⟩
    have hψ : S.val.comp ψ = matToGL k m :=
      MvPolynomial.algHom_ext (fun ⟨a, b⟩ => by
        simp only [AlgHom.comp_apply, ψ, MvPolynomial.aeval_X]
        rfl)
    have := (ψ q).2
    rwa [show ((ψ q : S) : GLHopf k m) = matToGL k m q from congrArg (fun F => F q) hψ] at this
  obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj (Submonoid.powers (detPoly k m)) f
  obtain ⟨t, ht⟩ := s.2
  obtain ⟨p, hp⟩ := hMat a
  refine ⟨p, fun j => ?_⟩
  have h5 : evalPow g j (algebraMap (MatBialg k m) (GLHopf k m) (s : MatBialg k m)) = 1 := by
    rw [← ht]
    simp only [map_pow]
    rw [show algebraMap (MatBialg k m) (GLHopf k m) (detPoly k m) = matToGL k m (detPoly k m) from
      rfl, evalPow_det g hdet j, one_pow]
  have h6 := congrArg (evalPow g j) h
  rw [map_mul, h5, mul_one] at h6
  exact h6.trans (hp j)

end GroupScheme

end AlgebraicGeometry
