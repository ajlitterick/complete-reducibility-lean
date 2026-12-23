/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Transporter.Exp
import AlgGroups.Structure.Transporter.Mult
import AlgGroups.Structure.RootSubgroups.Coordinate
import AlgGroups.Foundations.AffineFixedPoint

/-!
# Lifting `J`-fixed tangent vectors

Let `char k = p > 0`, let `H = Spec (A ⧸ I)` be a reduced closed subgroup through which `λ`
factors, `J ≤ L_λ(k) ∩ H(k)`, and let `v ∈ Lie(U_H(λ))^J` have `λ`-weight `s > 0`. Then
`v ∈ Lie(C_G(J)_red)` if `Lie H` has no `λ`-weight `js` with `j ≥ p` (case `h < ps`), or if it has
none with `j > p`, the weight `ps` has multiplicity at most `1`, and `J = Z · ⁅J, J⁆` with `Z`
commutative and `p`-divisible and `⁅J, J⁆` perfect (case `h = ps`; this holds for `J` connected
reductive).

The truncated exponential `a ↦ ∑_{j<p} ε(D_vʲ a)/j. Xʲ` is multiplicative modulo `X^p` only. In
graded coordinates `X₁, …, X_d` on `U_H(λ)` (of `λ`-weights `wᵢ`), the curve
`ψ_a : Xᵢ ↦ aᵢ X^{wᵢ/s}` (with `aᵢ = 0` unless `s ∣ wᵢ`), where `aᵢ = ε(D_v^{jᵢ} zᵢ)/jᵢ!` whenever
`wᵢ = jᵢ s` with `jᵢ < p`, agrees with the truncated exponential modulo `X^p`. Images of
weighted-homogeneous polynomials of degree `wᵢ` only involve `X^m` with `m s = wᵢ`, so `ψ_a` is
`J`-invariant on the coordinates of weight `< ps`, and the curve lemma applies once it is
invariant on the coordinate of weight `ps`, if any. There the top coefficient `t` is free; `J`
acts on it by affine maps `t ↦ α_g t + β_g`, and a common fixed point
(`Subgroup.IsDivisibleAbelianMulPerfect.exists_affine_fixed`) gives a `J`-invariant curve.

## Main results

* `mem_lieCentraliserRed_of_weight_gap`.
* `mem_lieCentraliserRed_of_top_weight`.
-/

open CategoryTheory AlgebraicGeometry WithConv TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

open CommutingCocharacters

/-! ### `λ`-homogeneous elements and the weight shift of `D_v` -/

section DynHom

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  (c : Cocharacter k (Spec[k] A))

/-- `x` is `λ`-homogeneous of weight `n`. -/
private def IsDynHom (n : ℤ) (x : A) : Prop := ∀ m, m ≠ n → dynCoeff k c m x = 0

variable {c}

private lemma IsDynHom.dynCoeff_self {n : ℤ} {x : A} (h : IsDynHom c n x) : dynCoeff k c n x = x := by
  classical
  conv_rhs => rw [← sum_dynSupport_dynCoeff c x]
  by_cases hn : n ∈ dynSupport c x
  · rw [Finset.sum_eq_single n (fun m _ hm => h m hm) (fun h' => absurd hn h')]
  · rw [Finset.sum_eq_zero (fun m hm => h m (by rintro rfl; exact hn hm)),
      dynCoeff_eq_zero_of_notMem hn]

private lemma IsDynHom.counit_eq_zero {n : ℤ} {x : A} (h : IsDynHom c n x) (hn : n ≠ 0) :
    Coalgebra.counit (R := k) x = 0 := by
  have := counit_dynCoeff k c 0 x
  rw [ite_eq_left rfl, h 0 (Ne.symm hn), map_zero] at this
  exact this.symm

/-- `D_v` lowers the `λ`-weight by exactly the weight `s` of `v`. -/
private lemma dynCoeff_invDeriv_dynCoeff_of_mem {v : PointDerivation k A} {s : ℤ}
    (hv : v ∈ dynWeightSpace c s) {m n : ℤ} (hmn : m ≠ n - s) (a : A) :
    dynCoeff k c m (invDeriv v (dynCoeff k c n a)) = 0 := by
  classical
  let 𝓡 := Coalgebra.Repr.arbitrary k a
  rw [invDeriv_eq_rid, comul_dynCoeff c n a 𝓡]
  simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
  rw [← dynCoeffLin_apply c, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [map_smul, dynCoeffLin_apply, dynCoeff_dynCoeff]
  split_ifs with h
  · subst h
    have := congrArg (fun D : PointDerivation k A => D (𝓡.right i))
      (pdWeightProj_of_mem_dynWeightSpace hv (n - m))
    simp only [pdWeightProj_apply, ite_eq_right (show n - m ≠ s by omega)] at this
    change v (dynCoeff k c (n - m) (𝓡.right i)) • _ = _
    rw [this]
    simp
  · simp

private lemma IsDynHom.shift {v : PointDerivation k A} {s : ℤ} (hv : v ∈ dynWeightSpace c s)
    {n : ℤ} {x : A} (h : IsDynHom c n x) : IsDynHom c (n - s) (invDeriv v x) := fun m hm => by
  rw [← h.dynCoeff_self]
  exact dynCoeff_invDeriv_dynCoeff_of_mem hv hm x

private lemma IsDynHom.shift_pow {v : PointDerivation k A} {s : ℤ} (hv : v ∈ dynWeightSpace c s)
    {n : ℤ} {x : A} (h : IsDynHom c n x) (j : ℕ) :
    IsDynHom c (n - j * s) ((invDeriv v ^ j) x) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp]
    have := IsDynHom.shift hv ih
    convert this using 1
    push_cast
    ring

end DynHom

/-! ### `D_v` preserves Hopf ideals killed by `v` -/

section HopfIdeal

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

private lemma invDeriv_mem {I : Ideal A} [I.IsHopfIdeal k] {v : PointDerivation k A}
    (hv : ∀ a ∈ I, v a = 0) {a : A} (ha : a ∈ I) : invDeriv v a ∈ I := by
  set J := I.restrictScalars k
  have hcoi : TensorProduct.map J.mkQ J.mkQ (Coalgebra.comul (R := k) a) = 0 :=
    Submodule.IsCoideal.map_mkQ_comul_eq_zero (I := J) ha
  let vbar : (A ⧸ J) →ₗ[k] k := J.liftQ v.toLinearMap (fun x hx => hv x hx)
  have key : ∀ t : A ⊗[k] A, J.mkQ (TensorProduct.rid k A (LinearMap.lTensor A v.toLinearMap t)) =
      TensorProduct.rid k (A ⧸ J) (vbar.lTensor (A ⧸ J) (TensorProduct.map J.mkQ J.mkQ t)) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, TensorProduct.map_tmul,
        LinearMap.map_smul]
      rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  have h1 := key (Coalgebra.comul (R := k) a)
  rw [hcoi, map_zero, map_zero, ← invDeriv_eq_rid] at h1
  exact (Submodule.Quotient.mk_eq_zero J).mp h1

private lemma counit_invDeriv_pow_eq_zero {I : Ideal A} [I.IsHopfIdeal k] {v : PointDerivation k A}
    (hv : ∀ a ∈ I, v a = 0) (j : ℕ) {a : A} (ha : a ∈ I) :
    Coalgebra.counit (R := k) ((invDeriv v ^ j) a) = 0 := by
  have : (invDeriv v ^ j) a ∈ I := by
    induction j with
    | zero => simpa using ha
    | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact invDeriv_mem hv ih
  exact (inferInstance : I.IsHopfIdeal k).counit_eq_zero this

end HopfIdeal

/-! ### The truncated exponential -/

section Trunc

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

private lemma expCoeff_add (v : PointDerivation k A) (n : ℕ) (a b : A) :
    expCoeff v n (a + b) = expCoeff v n a + expCoeff v n b := by
  simp only [expCoeff, map_add, add_div]

private lemma expCoeff_sub (v : PointDerivation k A) (n : ℕ) (a b : A) :
    expCoeff v n (a - b) = expCoeff v n a - expCoeff v n b := by
  simp only [expCoeff, map_sub, sub_div]

private lemma expCoeff_algebraMap (v : PointDerivation k A) (n : ℕ) (r : k) :
    expCoeff v n (algebraMap k A r) = if n = 0 then r else 0 := by
  have h := expCoeff_one v n
  rw [Algebra.algebraMap_eq_smul_one]
  simp only [expCoeff, map_smul, smul_eq_mul, mul_div_assoc] at h ⊢
  rw [h]
  split_ifs <;> simp

/-- The Leibniz rule for the truncated exponential, valid while `n!` is invertible. -/
private lemma expCoeff_mul_of_factorial_ne_zero (v : PointDerivation k A) {n : ℕ}
    (hn : (n.factorial : k) ≠ 0) (a b : A) :
    expCoeff v n (a * b) =
      ∑ m ∈ Finset.range (n + 1), expCoeff v m a * expCoeff v (n - m) b := by
  rw [expCoeff, invDeriv_pow_mul, map_sum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [map_nsmul, ← Bialgebra.counitAlgHom_apply, map_mul, Bialgebra.counitAlgHom_apply,
    Bialgebra.counitAlgHom_apply, expCoeff, expCoeff, nsmul_eq_mul]
  have h := Nat.choose_mul_factorial_mul_factorial hmn
  have h' : (n.choose m : k) * m.factorial * (n - m).factorial = n.factorial := by
    have := congrArg (Nat.cast : ℕ → k) h
    push_cast at this
    exact this
  rw [← h'] at hn ⊢
  have h1 : (m.factorial : k) ≠ 0 := fun h0 => hn (by rw [h0]; ring)
  have h2 : ((n - m).factorial : k) ≠ 0 := fun h0 => hn (by rw [h0]; ring)
  have h3 : (n.choose m : k) ≠ 0 := fun h0 => hn (by rw [h0]; ring)
  field_simp

end Trunc

/-! ### Polynomials supported on multiples of `s` -/

section PolyGood

variable {k : Type*} [Field k]

/-- Every monomial `X^m` occurring in `f` has `m s = n`. -/
private def PolyGood (s n : ℕ) (f : Polynomial k) : Prop := ∀ m, f.coeff m ≠ 0 → m * s = n

variable {s : ℕ}

private lemma polyGood_zero (n : ℕ) : PolyGood s n (0 : Polynomial k) := fun m h => by simp at h

private lemma polyGood_one : PolyGood s 0 (1 : Polynomial k) := fun m h => by
  rw [Polynomial.coeff_one] at h
  split_ifs at h with hm
  · subst hm; simp
  · exact absurd rfl h

private lemma PolyGood.add {n : ℕ} {f g : Polynomial k} (hf : PolyGood s n f) (hg : PolyGood s n g) :
    PolyGood s n (f + g) := fun m h => by
  rw [Polynomial.coeff_add] at h
  by_cases h1 : f.coeff m = 0
  · rw [h1, zero_add] at h; exact hg m h
  · exact hf m h1

private lemma PolyGood.mul {n n' : ℕ} {f g : Polynomial k} (hf : PolyGood s n f) (hg : PolyGood s n' g) :
    PolyGood s (n + n') (f * g) := fun m h => by
  rw [Polynomial.coeff_mul] at h
  obtain ⟨⟨i, j⟩, hij, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Finset.mem_antidiagonal] at hij
  have h1 := hf i (left_ne_zero_of_mul hne)
  have h2 := hg j (right_ne_zero_of_mul hne)
  rw [← hij, add_mul, h1, h2]

private lemma PolyGood.C_mul {n : ℕ} {f : Polynomial k} (hf : PolyGood s n f) (r : k) :
    PolyGood s n (Polynomial.C r * f) := fun m h => by
  rw [Polynomial.coeff_C_mul] at h
  exact hf m (right_ne_zero_of_mul h)

private lemma PolyGood.pow {n : ℕ} {f : Polynomial k} (hf : PolyGood s n f) (e : ℕ) :
    PolyGood s (e * n) (f ^ e) := by
  induction e with
  | zero => simpa using polyGood_one
  | succ e ih =>
    rw [pow_succ, add_mul, one_mul]
    exact ih.mul hf

private lemma polyGood_prod {ι : Type*} (t : Finset ι) (f : ι → Polynomial k) (n : ι → ℕ)
    (h : ∀ i ∈ t, PolyGood s (n i) (f i)) : PolyGood s (∑ i ∈ t, n i) (∏ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using polyGood_one
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma polyGood_sum {ι : Type*} (t : Finset ι) (f : ι → Polynomial k) {n : ℕ}
    (h : ∀ i ∈ t, PolyGood s n (f i)) : PolyGood s n (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using polyGood_zero n
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Substituting `Xᵢ ↦ fᵢ` with `fᵢ` good of degree `wᵢ` sends weighted-homogeneous polynomials
of degree `n` to good polynomials of degree `n`. -/
private lemma polyGood_aeval {σ : Type*} (w : σ → ℕ) (f : σ → Polynomial k)
    (hf : ∀ i, PolyGood s (w i) (f i)) {q : MvPolynomial σ k} {n : ℕ}
    (hq : q.IsWeightedHomogeneous w n) : PolyGood s n (MvPolynomial.aeval f q) := by
  classical
  rw [q.as_sum, map_sum]
  refine polyGood_sum _ _ fun d hd => ?_
  have hdn : Finsupp.weight w d = n := hq (MvPolynomial.mem_support_iff.mp hd)
  rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq, ← hdn, Finsupp.weight_apply]
  refine PolyGood.C_mul ?_ _
  exact polyGood_prod _ _ _ fun i _ => by simpa [smul_eq_mul] using (hf i).pow (d i)

end PolyGood

/-! ### The chart and the `λ`-grading -/

section Chart

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  {c : Cocharacter k (Spec[k] A)} {I : Ideal A}

local notation "I_Q" => dynamicUnipotentIdeal k A c

/-- The chart takes `γₙ` to the weighted-homogeneous component of degree `n`. -/
private lemma UnipotentChart.P_mk_dynCoeff (χ : UnipotentChart c I) (n : ℕ) (a : A) :
    χ.P (Ideal.Quotient.mk I_Q (dynCoeff k c n a)) =
      MvPolynomial.weightedHomogeneousComponent χ.w n (χ.P (Ideal.Quotient.mk I_Q a)) := by
  classical
  have hmem : ∀ m : ℕ, Ideal.Quotient.mk I_Q (dynCoeff k c m a) ∈ uniGradeSubmodule c m :=
    fun m => ⟨Ideal.Quotient.mk I_Q a, uniGrade_mk c m a⟩
  conv_rhs => rw [← sum_dynSupport_dynCoeff c a]
  rw [map_sum, map_sum, map_sum, Finset.sum_eq_single (n : ℤ)]
  · exact ((χ.graded n _ (hmem n)).weightedHomogeneousComponent_same).symm
  · intro m _ hm
    rcases lt_or_ge m 0 with hneg | hpos
    · have : Ideal.Quotient.mk I_Q (dynCoeff k c m a) = 0 := by
        rw [← uniGrade_mk, uniGrade_of_neg c hneg, LinearMap.zero_apply]
      rw [this, map_zero, map_zero]
    · obtain ⟨m', rfl⟩ := Int.eq_ofNat_of_zero_le hpos
      exact (χ.graded m' _ (hmem m')).weightedHomogeneousComponent_ne n
        (fun h => hm (by rw [h]))
  · intro hn
    rw [dynCoeff_eq_zero_of_notMem hn, map_zero, map_zero, map_zero]

/-- The coordinate derivation `a ↦ ∂ᵢ P(a)` at `0`. -/
private noncomputable def UnipotentChart.coordDeriv (χ : UnipotentChart c I) (i : Fin χ.d) :
    PointDerivation k A where
  toLinearMap := (MvPolynomial.lcoeff k (Finsupp.single i 1)).comp
    (χ.P.toLinearMap.comp (Ideal.Quotient.mkₐ k I_Q).toLinearMap)
  leibniz a b := by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, MvPolynomial.lcoeff_apply,
      map_mul, coeff_single_one_mul, χ.counit, Ideal.Quotient.mkₐ_eq_mk,
      Bialgebra.Quotient.counit_mk]

private lemma UnipotentChart.coordDeriv_apply (χ : UnipotentChart c I) (i : Fin χ.d) (a : A) :
    χ.coordDeriv i a = (χ.P (Ideal.Quotient.mk I_Q a)).coeff (Finsupp.single i 1) := rfl

private lemma UnipotentChart.coordDeriv_mem (χ : UnipotentChart c I) (i : Fin χ.d) :
    χ.coordDeriv i ∈ dynWeightSpace c (χ.w i) ⊓ pointDerivationKill (k := k) I := by
  classical
  refine ⟨(mem_dynWeightSpace_iff _ _ _).mpr ?_, fun x hx => ?_⟩
  · ext a
    rw [pdWeightProj_apply, χ.coordDeriv_apply, χ.coordDeriv_apply]
    rw [show ((χ.w i : ℕ) : ℤ) = ((χ.w i : ℕ) : ℤ) from rfl, χ.P_mk_dynCoeff,
      MvPolynomial.coeff_weightedHomogeneousComponent, ite_eq_left]
    simp [Finsupp.weight_apply]
  · rw [χ.coordDeriv_apply, (χ.ker_iff x).mpr (Ideal.mem_sup_left hx)]
    simp

/-- Lifts `zᵢ ∈ A` of the coordinates `Xᵢ`, homogeneous of weight `wᵢ`. -/
private lemma UnipotentChart.exists_homogeneous_lift (χ : UnipotentChart c I) :
    ∃ z : Fin χ.d → A, (∀ i, χ.P (Ideal.Quotient.mk I_Q (z i)) = MvPolynomial.X i) ∧
      ∀ i, dynCoeff k c (χ.w i) (z i) = z i := by
  have hz0 : ∀ i, ∃ z : A, χ.P (Ideal.Quotient.mk I_Q z) = MvPolynomial.X i ∧
      dynCoeff k c (χ.w i) z = z := by
    intro i
    obtain ⟨b, hb⟩ := χ.surj (MvPolynomial.X i)
    obtain ⟨z0, rfl⟩ := Ideal.Quotient.mk_surjective b
    refine ⟨dynCoeff k c (χ.w i) z0, ?_, by rw [dynCoeff_dynCoeff, ite_eq_left rfl]⟩
    rw [χ.P_mk_dynCoeff, hb]
    exact (MvPolynomial.isWeightedHomogeneous_X k χ.w i).weightedHomogeneousComponent_same
  choose z hzX hzH using hz0
  exact ⟨z, hzX, hzH⟩

private lemma UnipotentChart.coordDeriv_self (χ : UnipotentChart c I) {z : Fin χ.d → A}
    (hzX : ∀ i, χ.P (Ideal.Quotient.mk I_Q (z i)) = MvPolynomial.X i) (i : Fin χ.d) :
    χ.coordDeriv i (z i) = 1 := by
  rw [χ.coordDeriv_apply, hzX, MvPolynomial.coeff_X, ite_eq_left rfl]

private lemma UnipotentChart.coordDeriv_of_ne (χ : UnipotentChart c I) {z : Fin χ.d → A}
    (hzX : ∀ i, χ.P (Ideal.Quotient.mk I_Q (z i)) = MvPolynomial.X i) {i j : Fin χ.d}
    (hij : i ≠ j) : χ.coordDeriv i (z j) = 0 := by
  rw [χ.coordDeriv_apply, hzX, MvPolynomial.coeff_X, ite_eq_right]
  intro h
  exact hij ((Finsupp.single_left_inj one_ne_zero).mp h)

/-- No coordinate has a weight `n` that does not occur in `Lie H`. -/
private lemma UnipotentChart.weight_ne_of_eq_bot (χ : UnipotentChart c I) {z : Fin χ.d → A}
    (hzX : ∀ i, χ.P (Ideal.Quotient.mk I_Q (z i)) = MvPolynomial.X i) {n : ℕ}
    (h : dynWeightSpace c (n : ℤ) ⊓ pointDerivationKill (k := k) I = ⊥) (i : Fin χ.d) :
    χ.w i ≠ n := by
  intro hi
  have hmem := χ.coordDeriv_mem i
  rw [hi, h] at hmem
  have h1 := χ.coordDeriv_self hzX i
  rw [(Submodule.mem_bot k).mp hmem] at h1
  exact zero_ne_one h1

/-- If the weight `n` has multiplicity `≤ 1` in `Lie H`, at most one coordinate has weight `n`. -/
private lemma UnipotentChart.eq_of_rank_le_one (χ : UnipotentChart c I) {z : Fin χ.d → A}
    (hzX : ∀ i, χ.P (Ideal.Quotient.mk I_Q (z i)) = MvPolynomial.X i) {n : ℕ}
    (h : Module.rank k ↥(dynWeightSpace c (n : ℤ) ⊓ pointDerivationKill (k := k) I) ≤ 1)
    {i j : Fin χ.d} (hi : χ.w i = n) (hj : χ.w j = n) : i = j := by
  by_contra hij
  obtain ⟨v₀, -, hle⟩ := (rank_submodule_le_one_iff _).mp h
  have hmi := χ.coordDeriv_mem i
  have hmj := χ.coordDeriv_mem j
  rw [hi] at hmi
  rw [hj] at hmj
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hle hmi)
  obtain ⟨r', hr'⟩ := Submodule.mem_span_singleton.mp (hle hmj)
  have h1 := χ.coordDeriv_self hzX i
  have h2 := χ.coordDeriv_of_ne hzX hij
  have h3 := χ.coordDeriv_of_ne hzX (Ne.symm hij)
  have h4 := χ.coordDeriv_self hzX j
  rw [← hr, PointDerivation.smul_apply] at h1 h2
  rw [← hr', PointDerivation.smul_apply] at h3 h4
  have : (1 : k) = 0 := by
    linear_combination (-(r' * v₀ (z j))) * h1 - h4 + (r' * v₀ (z i)) * h2
  exact one_ne_zero this

end Chart

/-! ### The curve `Xᵢ ↦ aᵢ X^{wᵢ/s}` -/

section Curve

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  {c : Cocharacter k (Spec[k] A)} {I : Ideal A}

local notation "I_Q" => dynamicUnipotentIdeal k A c

/-- The coordinates `aᵢ X^{wᵢ/s}` of the curve. -/
private noncomputable def UnipotentChart.curveCoeff (χ : UnipotentChart c I) (s : ℕ)
    (a : Fin χ.d → k) (i : Fin χ.d) : Polynomial k :=
  Polynomial.C (a i) * Polynomial.X ^ (χ.w i / s)

/-- The curve `ψ_a : k[U_H(λ)] → k[X]` with `Xᵢ ↦ aᵢ X^{wᵢ/s}`. -/
private noncomputable def UnipotentChart.curve (χ : UnipotentChart c I) (s : ℕ)
    (a : Fin χ.d → k) : A →ₐ[k] Polynomial k :=
  (MvPolynomial.aeval (χ.curveCoeff s a)).comp (χ.P.comp (Ideal.Quotient.mkₐ k I_Q))

private lemma UnipotentChart.curve_apply (χ : UnipotentChart c I) (s : ℕ) (a : Fin χ.d → k)
    (x : A) :
    χ.curve s a x = MvPolynomial.aeval (χ.curveCoeff s a) (χ.P (Ideal.Quotient.mk I_Q x)) := rfl

private lemma UnipotentChart.curve_eq_zero (χ : UnipotentChart c I) (s : ℕ) (a : Fin χ.d → k)
    {x : A} (hx : x ∈ I ⊔ I_Q) : χ.curve s a x = 0 := by
  rw [χ.curve_apply, (χ.ker_iff x).mpr hx, map_zero]

private lemma UnipotentChart.sub_aeval_mem (χ : UnipotentChart c I) {z : Fin χ.d → A}
    (hzX : ∀ i, χ.P (Ideal.Quotient.mk I_Q (z i)) = MvPolynomial.X i) (x : A) :
    x - MvPolynomial.aeval z (χ.P (Ideal.Quotient.mk I_Q x)) ∈ I ⊔ I_Q := by
  rw [← χ.ker_iff, map_sub, map_sub, χ.P_mk_aeval hzX, sub_self]

private lemma UnipotentChart.curve_aeval (χ : UnipotentChart c I) {z : Fin χ.d → A}
    (hzX : ∀ i, χ.P (Ideal.Quotient.mk I_Q (z i)) = MvPolynomial.X i) (s : ℕ) (a : Fin χ.d → k)
    (q : MvPolynomial (Fin χ.d) k) :
    χ.curve s a (MvPolynomial.aeval z q) = MvPolynomial.aeval (χ.curveCoeff s a) q := by
  rw [χ.curve_apply, χ.P_mk_aeval hzX]

private lemma UnipotentChart.curve_z (χ : UnipotentChart c I) {z : Fin χ.d → A}
    (hzX : ∀ i, χ.P (Ideal.Quotient.mk I_Q (z i)) = MvPolynomial.X i) (s : ℕ) (a : Fin χ.d → k)
    (i : Fin χ.d) : χ.curve s a (z i) = χ.curveCoeff s a i := by
  simpa using χ.curve_aeval hzX s a (MvPolynomial.X i)

/-- Algebra maps killing `I ⊔ I_Q` are determined by their values on the lifts `zᵢ`. -/
private lemma UnipotentChart.algHom_ext (χ : UnipotentChart c I) {z : Fin χ.d → A}
    (hzX : ∀ i, χ.P (Ideal.Quotient.mk I_Q (z i)) = MvPolynomial.X i) {B : Type*} [CommRing B]
    [Algebra k B] {φ φ' : A →ₐ[k] B} (hφ : ∀ x ∈ I ⊔ I_Q, φ x = 0)
    (hφ' : ∀ x ∈ I ⊔ I_Q, φ' x = 0) (h : ∀ i, φ (z i) = φ' (z i)) : φ = φ' := by
  have hfull : φ.comp (MvPolynomial.aeval z) = φ'.comp (MvPolynomial.aeval z) :=
    MvPolynomial.algHom_ext fun i => by simpa using h i
  ext x
  have e1 : φ x = φ (MvPolynomial.aeval z (χ.P (Ideal.Quotient.mk I_Q x))) := by
    rw [← sub_eq_zero, ← map_sub, hφ _ (χ.sub_aeval_mem hzX x)]
  have e2 : φ' x = φ' (MvPolynomial.aeval z (χ.P (Ideal.Quotient.mk I_Q x))) := by
    rw [← sub_eq_zero, ← map_sub, hφ' _ (χ.sub_aeval_mem hzX x)]
  rw [e1, e2]
  exact AlgHom.congr_fun hfull _

private lemma UnipotentChart.polyGood_curveCoeff (χ : UnipotentChart c I) {s : ℕ}
    {a : Fin χ.d → k} (ha0 : ∀ i, ¬ s ∣ χ.w i → a i = 0) (i : Fin χ.d) :
    PolyGood s (χ.w i) (χ.curveCoeff s a i) := by
  intro m hm
  simp only [UnipotentChart.curveCoeff, Polynomial.coeff_C_mul_X_pow] at hm
  split_ifs at hm with hmi
  · subst hmi
    have : s ∣ χ.w i := by
      by_contra hd
      exact hm (ha0 i hd)
    exact Nat.div_mul_cancel this
  · exact absurd rfl hm

private lemma UnipotentChart.polyGood_curve (χ : UnipotentChart c I) {s : ℕ}
    {a : Fin χ.d → k} (ha0 : ∀ i, ¬ s ∣ χ.w i → a i = 0) {y : A} {n : ℕ}
    (hy : (χ.P (Ideal.Quotient.mk I_Q y)).IsWeightedHomogeneous χ.w n) :
    PolyGood s n (χ.curve s a y) :=
  polyGood_aeval χ.w _ (χ.polyGood_curveCoeff ha0) hy

/-- The curve passes through `1`. -/
private lemma UnipotentChart.curve_coeff_zero (χ : UnipotentChart c I) {s : ℕ} (hs : 0 < s)
    {a : Fin χ.d → k} (ha0 : ∀ i, ¬ s ∣ χ.w i → a i = 0) (x : A) :
    (χ.curve s a x).coeff 0 = Coalgebra.counit (R := k) x := by
  have hcc : (Polynomial.constantCoeff (R := k)).comp
      (MvPolynomial.aeval (χ.curveCoeff s a)).toRingHom = MvPolynomial.constantCoeff := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_X, MvPolynomial.constantCoeff_X, UnipotentChart.curveCoeff, map_mul,
        map_pow, Polynomial.constantCoeff_apply, Polynomial.coeff_X_zero]
      by_cases hd : s ∣ χ.w i
      · have : χ.w i / s ≠ 0 := by
          have := χ.pos i
          intro h0
          rw [Nat.div_eq_zero_iff] at h0
          rcases h0 with h0 | h0
          · omega
          · exact absurd (Nat.le_of_dvd (χ.pos i) hd) (by omega)
        simp [zero_pow this]
      · simp [ha0 i hd]
  have h1 := RingHom.congr_fun hcc (χ.P (Ideal.Quotient.mk I_Q x))
  simp only [RingHom.comp_apply, Polynomial.constantCoeff_apply] at h1
  have h2 := χ.counit (Ideal.Quotient.mk I_Q x)
  rw [Bialgebra.Quotient.counit_mk] at h2
  rw [χ.curve_apply, ← h2]
  exact h1

/-- **The curve agrees with the truncated exponential below degree `p`**, provided its
coefficients `aᵢ` are those of the truncated exponential on the coordinates of weight `< ps`. -/
private lemma UnipotentChart.expCoeff_eq_curve_coeff (χ : UnipotentChart c I) (p : ℕ) [CharP k p]
    (hp : 0 < p) [I.IsHopfIdeal k] {z : Fin χ.d → A}
    (hzX : ∀ i, χ.P (Ideal.Quotient.mk I_Q (z i)) = MvPolynomial.X i)
    (hzH : ∀ i, dynCoeff k c (χ.w i) (z i) = z i) {s : ℕ} (hs : 0 < s) {v : PointDerivation k A}
    (hvU : v ∈ pointDerivationKill (k := k) (I ⊔ I_Q)) (hvs : v ∈ dynWeightSpace c s)
    {a : Fin χ.d → k} (ha0 : ∀ i, ¬ s ∣ χ.w i → a i = 0)
    (haexp : ∀ i, s ∣ χ.w i → χ.w i < p * s → a i = expCoeff v (χ.w i / s) (z i))
    (x : A) {m : ℕ} (hm : m < p) : expCoeff v m x = (χ.curve s a x).coeff m := by
  have : NeZero p := ⟨hp.ne'⟩
  have hpr : p.Prime := (CharP.char_is_prime_of_pos k p).out
  have hfact : ∀ m < p, (m.factorial : k) ≠ 0 := by
    intro m hm h0
    rw [CharP.cast_eq_zero_iff k p] at h0
    exact absurd ((hpr.dvd_factorial).mp h0) (by omega)
  -- the truncated exponential kills `I ⊔ I_Q`
  have hexpker : ∀ m, ∀ x ∈ I ⊔ I_Q, expCoeff v m x = 0 := by
    intro m x hx
    obtain ⟨y, hy, y', hy', rfl⟩ := Submodule.mem_sup.mp hx
    rw [expCoeff_add, expCoeff, expCoeff,
      counit_invDeriv_pow_eq_zero (fun b hb => hvU b (Ideal.mem_sup_left hb)) m hy,
      counit_invDeriv_pow_eq_zero (fun b hb => hvU b (Ideal.mem_sup_right hb)) m hy']
    simp
  -- values on the generators
  have hgen : ∀ i, ∀ m < p, expCoeff v m (z i) = (χ.curveCoeff s a i).coeff m := by
    intro i m hmp
    simp only [UnipotentChart.curveCoeff, Polynomial.coeff_C_mul_X_pow]
    have hhom : IsDynHom c (χ.w i) (z i) := fun m hm => by
      rw [← hzH i, dynCoeff_dynCoeff, ite_eq_right hm]
    by_cases hms : m * s = χ.w i
    · have hdiv : s ∣ χ.w i := ⟨m, by rw [← hms, mul_comm]⟩
      have hm : m = χ.w i / s := by rw [← hms, Nat.mul_div_cancel _ hs]
      have hlt : χ.w i < p * s := by rw [← hms]; exact Nat.mul_lt_mul_of_pos_right hmp hs
      rw [ite_eq_left hm, haexp i hdiv hlt, ← hm]
    · have h0 : expCoeff v m (z i) = 0 := by
        rw [expCoeff, (IsDynHom.shift_pow hvs hhom m).counit_eq_zero (by exact_mod_cast
          (show (χ.w i : ℤ) - m * s ≠ 0 by
            intro h; apply hms; exact_mod_cast (by linarith : (m : ℤ) * s = χ.w i))), zero_div]
      rw [h0]
      split_ifs with hm
      · by_cases hdiv : s ∣ χ.w i
        · exact absurd (by rw [hm, Nat.div_mul_cancel hdiv]) hms
        · rw [ha0 i hdiv]
      · rfl
  have key : ∀ q : MvPolynomial (Fin χ.d) k, ∀ m < p, expCoeff v m (MvPolynomial.aeval z q) =
      (MvPolynomial.aeval (χ.curveCoeff s a) q).coeff m := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C r =>
      intro m _
      rw [MvPolynomial.aeval_C, expCoeff_algebraMap, MvPolynomial.aeval_C,
        Polynomial.algebraMap_eq, Polynomial.coeff_C]
    | add q₁ q₂ h₁ h₂ =>
      intro m hm
      rw [map_add, map_add, expCoeff_add, Polynomial.coeff_add, h₁ m hm, h₂ m hm]
    | mul_X q i h =>
      intro m hm
      rw [map_mul, map_mul, expCoeff_mul_of_factorial_ne_zero v (hfact m hm),
        Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j l =>
          (MvPolynomial.aeval (χ.curveCoeff s a) q).coeff j *
            (MvPolynomial.aeval (χ.curveCoeff s a) (MvPolynomial.X i)).coeff l)]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j < p := by have := Finset.mem_range.mp hj; omega
      have hl : m - j < p := by omega
      rw [h j hjm, MvPolynomial.aeval_X, hgen i _ hl, MvPolynomial.aeval_X]
  have e1 : expCoeff v m x =
      expCoeff v m (MvPolynomial.aeval z (χ.P (Ideal.Quotient.mk I_Q x))) := by
    have := hexpker m _ (χ.sub_aeval_mem hzX x)
    rwa [expCoeff_sub, sub_eq_zero] at this
  rw [e1, key _ m hm, χ.curve_apply]

private lemma UnipotentChart.isWeightedHomogeneous_conj (χ : UnipotentChart c I)
    {z : Fin χ.d → A} (hzH : ∀ i, dynCoeff k c (χ.w i) (z i) = z i)
    {g : WithConv (A →ₐ[k] k)} (hgL : g ∈ leviSubgroup k k c) (i : Fin χ.d) :
    (χ.P (Ideal.Quotient.mk I_Q (conjAlgEquiv g (z i)))).IsWeightedHomogeneous χ.w (χ.w i) := by
  refine χ.graded _ _ ⟨Ideal.Quotient.mk I_Q (conjAlgEquiv g (z i)), ?_⟩
  rw [uniGrade_mk, dynCoeff_conjAlgEquiv hgL, hzH]

private lemma conjAlgEquiv_mem_sup [I.IsHopfIdeal k] {g : WithConv (A →ₐ[k] k)}
    (hgL : g ∈ leviSubgroup k k c) (hgI : ∀ a ∈ I, g.ofConv a = 0) {y : A} (hy : y ∈ I ⊔ I_Q) :
    conjAlgEquiv g y ∈ I ⊔ I_Q := by
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hy
  rw [map_add]
  exact Ideal.add_mem _ (Ideal.mem_sup_left (conjAlgEquiv_mem I hgI hy₁))
    (Ideal.mem_sup_right (conjAlgEquiv_mem_dynamicUnipotentIdeal hgL hy₂))

/-- **`J`-invariance on a coordinate of weight not of the form `ms` with `m ≥ p`**: both sides
agree with the truncated exponential below degree `p` and vanish from degree `p` on. -/
private lemma UnipotentChart.curve_conj_z [IsAlgClosed k] [Algebra.FiniteType k A]
    [_root_.IsReduced A] (χ : UnipotentChart c I) (p : ℕ)
    [CharP k p]
    (hp : 0 < p) [I.IsHopfIdeal k] {z : Fin χ.d → A}
    (hzX : ∀ i, χ.P (Ideal.Quotient.mk I_Q (z i)) = MvPolynomial.X i)
    (hzH : ∀ i, dynCoeff k c (χ.w i) (z i) = z i) {s : ℕ} (hs : 0 < s) {v : PointDerivation k A}
    (hvU : v ∈ pointDerivationKill (k := k) (I ⊔ I_Q)) (hvs : v ∈ dynWeightSpace c s)
    {a : Fin χ.d → k} (ha0 : ∀ i, ¬ s ∣ χ.w i → a i = 0)
    (haexp : ∀ i, s ∣ χ.w i → χ.w i < p * s → a i = expCoeff v (χ.w i / s) (z i))
    {g : WithConv (A →ₐ[k] k)} (hgL : g ∈ leviSubgroup k k c) (hgv : Ad g v = v) {i : Fin χ.d}
    (hlow : ∀ m, p ≤ m → m * s ≠ χ.w i) :
    χ.curve s a (conjAlgEquiv g (z i)) = χ.curve s a (z i) := by
  have hhigh : ∀ y, (χ.P (Ideal.Quotient.mk I_Q y)).IsWeightedHomogeneous χ.w (χ.w i) →
      ∀ m, p ≤ m → (χ.curve s a y).coeff m = 0 := by
    intro y hy m hm
    by_contra hne
    exact hlow m hm (χ.polyGood_curve ha0 hy m hne)
  ext m
  by_cases hm : m < p
  · rw [← χ.expCoeff_eq_curve_coeff p hp hzX hzH hs hvU hvs ha0 haexp _ hm,
      ← χ.expCoeff_eq_curve_coeff p hp hzX hzH hs hvU hvs ha0 haexp _ hm, expCoeff, expCoeff,
      counit_invDeriv_pow_conj hgv]
  · push Not at hm
    have hzi : (χ.P (Ideal.Quotient.mk I_Q (z i))).IsWeightedHomogeneous χ.w (χ.w i) := by
      rw [hzX]; exact MvPolynomial.isWeightedHomogeneous_X k χ.w i
    rw [hhigh _ (χ.isWeightedHomogeneous_conj hzH hgL i) m hm, hhigh _ hzi m hm]

/-- A good polynomial of degree `ps` is a multiple of `X^p`. -/
private lemma eq_C_mul_X_pow_of_polyGood {s p : ℕ} (hs : 0 < s) {f : Polynomial k}
    (hf : PolyGood s (p * s) f) : f = Polynomial.C (f.coeff p) * Polynomial.X ^ p := by
  ext m
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hm
  · rw [hm]
  · by_contra hne
    exact hm (Nat.eq_of_mul_eq_mul_right hs (hf m hne))

/-- **Changing the top coefficient.** If `X_{i₀}` has weight `ps`, the only monomial of weight
`ps` involving `X_{i₀}` is `X_{i₀}` itself; so changing `a_{i₀}` from `0` to `t` changes the
`X^p`-coefficient of the image of a weighted-homogeneous `q` of degree `ps` by `t` times the
`X_{i₀}`-coefficient of `q`. -/
private lemma UnipotentChart.coeff_aeval_update (χ : UnipotentChart c I) {s p : ℕ}
    {a : Fin χ.d → k} {i₀ : Fin χ.d} (ha : a i₀ = 0) (hi₀ : χ.w i₀ = p * s) (hs : 0 < s) (t : k)
    {q : MvPolynomial (Fin χ.d) k} (hq : q.IsWeightedHomogeneous χ.w (p * s)) :
    (MvPolynomial.aeval (χ.curveCoeff s (Function.update a i₀ t)) q).coeff p =
      (MvPolynomial.aeval (χ.curveCoeff s a) q).coeff p + t * q.coeff (Finsupp.single i₀ 1) := by
  classical
  have _ : Finsupp.NonTorsionWeight ℕ χ.w := Finsupp.nonTorsionWeight_of ℕ χ.w (fun i => (χ.pos i).ne')
  have hi₀s : χ.w i₀ / s = p := by rw [hi₀, Nat.mul_div_cancel _ hs]
  conv_lhs => rw [q.as_sum]
  conv_rhs => rw [q.as_sum]
  simp only [map_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdw : Finsupp.weight χ.w d = p * s := hq (MvPolynomial.mem_support_iff.mp hd)
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]
  by_cases hd0 : d i₀ = 0
  · have hne : d ≠ Finsupp.single i₀ 1 := by
      rintro rfl; simp at hd0
    rw [ite_eq_right hne.symm, mul_zero, add_zero]
    congr 2
    congr 1
    refine Finsupp.prod_congr fun i hi => ?_
    have hii : i ≠ i₀ := by rintro rfl; exact (Finsupp.mem_support_iff.mp hi) hd0
    simp only [UnipotentChart.curveCoeff, Function.update_of_ne hii]
  · have hsub := Finsupp.weight_sub_single_add (w := χ.w) hd0
    rw [hdw, hi₀] at hsub
    have h0 : d - Finsupp.single i₀ 1 = 0 :=
      (Finsupp.weight_eq_zero_iff_eq_zero χ.w).mp (by omega)
    have hd1 : d = Finsupp.single i₀ 1 := by
      rw [← Finsupp.sub_add_single_one_cancel hd0, h0, zero_add]
    subst hd1
    rw [ite_eq_left rfl, Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
    simp only [UnipotentChart.curveCoeff, Function.update_self, ha, pow_one, hi₀s, map_zero,
      zero_mul, mul_zero, Polynomial.coeff_zero, zero_add, Polynomial.algebraMap_eq]
    rw [← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
    ring

end Curve

/-! ### The lift -/

section Lift

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [_root_.IsReduced A]
  (c : Cocharacter k (Spec[k] A))

local notation "I_Q" => dynamicUnipotentIdeal k A c

/-- **The curve lemma in coordinates.** Let `ψ_a` be the curve `Xᵢ ↦ aᵢ X^{wᵢ/s}`, where `aᵢ` is
the truncated exponential of `v` on each coordinate of weight `< ps`, and suppose no coordinate
has weight `ms` with `m > p`. If `ψ_a` is `J`-invariant on the coordinates of weight `ps`, then
`v ∈ Lie(C_G(J)_red)`. -/
private lemma UnipotentChart.mem_lieCentraliserRed_of_curve {I : Ideal A} (χ : UnipotentChart c I)
    (p : ℕ) [CharP k p] (hp : 0 < p) [I.IsHopfIdeal k] (J : Subgroup (WithConv (A →ₐ[k] k)))
    (hJ : J ≤ leviSubgroup k k c) (hJI : ∀ g ∈ J, ∀ a ∈ I, g.ofConv a = 0) {z : Fin χ.d → A}
    (hzX : ∀ i, χ.P (Ideal.Quotient.mk I_Q (z i)) = MvPolynomial.X i)
    (hzH : ∀ i, dynCoeff k c (χ.w i) (z i) = z i) {s : ℕ} (hs : 0 < s) {v : PointDerivation k A}
    (hvJ : v ∈ lieFixed J) (hvU : v ∈ pointDerivationKill (k := k) (I ⊔ I_Q))
    (hvs : v ∈ dynWeightSpace c s) {a : Fin χ.d → k} (ha0 : ∀ i, ¬ s ∣ χ.w i → a i = 0)
    (haexp : ∀ i, s ∣ χ.w i → χ.w i < p * s → a i = expCoeff v (χ.w i / s) (z i))
    (hle : ∀ i, s ∣ χ.w i → χ.w i ≤ p * s)
    (htop : ∀ g ∈ J, ∀ i, χ.w i = p * s →
      χ.curve s a (conjAlgEquiv g (z i)) = χ.curve s a (z i)) :
    v ∈ lieCentraliserRed J := by
  have : NeZero p := ⟨hp.ne'⟩
  have hpr : p.Prime := (CharP.char_is_prime_of_pos k p).out
  have hinv : ∀ g ∈ J, ∀ x, χ.curve s a (conjAlgEquiv g x) = χ.curve s a x := by
    intro g hg x
    have hgL := hJ hg
    have h := χ.algHom_ext hzX (φ := (χ.curve s a).comp (conjAlgEquiv g).toAlgHom)
      (φ' := χ.curve s a)
      (fun y hy => χ.curve_eq_zero s a (conjAlgEquiv_mem_sup hgL (hJI g hg) hy))
      (fun y hy => χ.curve_eq_zero s a hy) (fun i => ?_)
    · exact AlgHom.congr_fun h x
    by_cases hi : χ.w i = p * s
    · exact htop g hg i hi
    · refine χ.curve_conj_z p hp hzX hzH hs hvU hvs ha0 haexp hgL (hvJ g hg) fun m hm hms => ?_
      have hdiv : s ∣ χ.w i := ⟨m, by rw [← hms, mul_comm]⟩
      have h1 := hle i hdiv
      rw [← hms] at h1 hi
      have : m ≤ p := Nat.le_of_mul_le_mul_right h1 hs
      exact hi (by rw [show m = p by omega])
  have hmem := curveTangent_mem_lieCentraliserRed J (χ.curve s a) (χ.curve_coeff_zero hs ha0) hinv
  convert hmem using 1
  ext x
  rw [curveTangent_apply, ← χ.expCoeff_eq_curve_coeff p hp hzX hzH hs hvU hvs ha0 haexp x
    (by have := hpr.two_le; omega), expCoeff, pow_one, counit_invDeriv]
  simp

/-- **Lifting small-weight fixed tangent vectors**.
Let `char k = p > 0`, `H = Spec (A ⧸ I)` a reduced closed subgroup through which `λ` factors, and
`J ≤ L_λ(k) ∩ H(k)`. If `v ∈ Lie(U_H(λ))^J` has `λ`-weight `s > 0` and `Lie H` has no `λ`-weight
`js` with `j ≥ p`, then `v ∈ Lie(C_G(J)_red)`. -/
theorem mem_lieCentraliserRed_of_weight_gap (p : ℕ) [CharP k p] (hp : 0 < p) (I : Ideal A)
    [I.IsHopfIdeal k] [_root_.IsReduced (A ⧸ I)] (hc : CocharFactorsThrough I c)
    (J : Subgroup (WithConv (A →ₐ[k] k))) (hJ : J ≤ leviSubgroup k k c)
    (hJI : ∀ g ∈ J, ∀ a ∈ I, g.ofConv a = 0) (s : ℕ) (hs : 0 < s) {v : PointDerivation k A}
    (hv : v ∈ lieFixed J ⊓ pointDerivationKill (k := k) (I ⊔ I_Q) ⊓ dynWeightSpace c s)
    (hgap : ∀ j : ℕ, p ≤ j →
      dynWeightSpace c ((j * s : ℕ) : ℤ) ⊓ pointDerivationKill (k := k) I = ⊥) :
    v ∈ lieCentraliserRed J := by
  classical
  obtain ⟨⟨hvJ, hvU⟩, hvs⟩ := hv
  obtain ⟨χ⟩ := nonempty_unipotentChart c I hc
  obtain ⟨z, hzX, hzH⟩ := χ.exists_homogeneous_lift
  -- the coordinate weights divisible by `s` are `< ps`
  have hwp : ∀ i, s ∣ χ.w i → χ.w i / s < p := by
    intro i hdiv
    by_contra hge
    push Not at hge
    exact χ.weight_ne_of_eq_bot hzX (hgap _ hge) i (Nat.div_mul_cancel hdiv).symm
  refine χ.mem_lieCentraliserRed_of_curve c p hp J hJ hJI hzX hzH hs hvJ hvU hvs
    (a := fun i => if s ∣ χ.w i then expCoeff v (χ.w i / s) (z i) else 0)
    (fun i hi => ite_eq_right hi) (fun i hi _ => ite_eq_left hi) (fun i hi => ?_) (fun g _ i hi => ?_)
  · have := hwp i hi
    calc χ.w i = χ.w i / s * s := (Nat.div_mul_cancel hi).symm
      _ ≤ p * s := Nat.mul_le_mul_right _ this.le
  · exfalso
    have := hwp i ⟨p, by rw [hi, mul_comm]⟩
    rw [hi, Nat.mul_div_cancel _ hs] at this
    exact lt_irrefl _ this

/-- **Lifting fixed tangent vectors of top weight**. Let
`char k = p > 0`, `H = Spec (A ⧸ I)` a reduced closed subgroup through which `λ` factors, and
`J ≤ L_λ(k) ∩ H(k)` with `J = Z · ⁅J, J⁆` for a commutative `p`-divisible `Z ≤ J` and perfect
`⁅J, J⁆` (true for `J` connected reductive, with `Z = Z(J)°(k)`). If `v ∈ Lie(U_H(λ))^J` has
`λ`-weight `s > 0`, `Lie H` has no `λ`-weight `js` with `j > p`, and the weight `ps` has
multiplicity at most `1` in `Lie H`, then `v ∈ Lie(C_G(J)_red)`.

The curve of the case `h < ps` is completed by a top coefficient `t X^p` on the coordinate of
weight `ps`; `J` acts on `t` by affine maps, and a common fixed point
(`Subgroup.IsDivisibleAbelianMulPerfect.exists_affine_fixed`) gives a `J`-invariant curve. -/
theorem mem_lieCentraliserRed_of_top_weight (p : ℕ) [CharP k p] (hp : 0 < p) (I : Ideal A)
    [I.IsHopfIdeal k] [_root_.IsReduced (A ⧸ I)] (hc : CocharFactorsThrough I c)
    (J : Subgroup (WithConv (A →ₐ[k] k))) (hJ : J ≤ leviSubgroup k k c)
    (hJI : ∀ g ∈ J, ∀ a ∈ I, g.ofConv a = 0) (hJp : J.IsDivisibleAbelianMulPerfect p) (s : ℕ)
    (hs : 0 < s) {v : PointDerivation k A}
    (hv : v ∈ lieFixed J ⊓ pointDerivationKill (k := k) (I ⊔ I_Q) ⊓ dynWeightSpace c s)
    (hgap : ∀ j : ℕ, p < j →
      dynWeightSpace c ((j * s : ℕ) : ℤ) ⊓ pointDerivationKill (k := k) I = ⊥)
    (hrank : Module.rank k
      ↥(dynWeightSpace c ((p * s : ℕ) : ℤ) ⊓ pointDerivationKill (k := k) I) ≤ 1) :
    v ∈ lieCentraliserRed J := by
  classical
  obtain ⟨⟨hvJ, hvU⟩, hvs⟩ := hv
  obtain ⟨χ⟩ := nonempty_unipotentChart c I hc
  obtain ⟨z, hzX, hzH⟩ := χ.exists_homogeneous_lift
  have hle : ∀ i, s ∣ χ.w i → χ.w i ≤ p * s := by
    intro i hdiv
    by_contra hgt
    push Not at hgt
    have hj : p < χ.w i / s := by
      by_contra h'
      push Not at h'
      have := Nat.mul_le_mul_right s h'
      rw [Nat.div_mul_cancel hdiv] at this
      omega
    exact χ.weight_ne_of_eq_bot hzX (hgap _ hj) i (Nat.div_mul_cancel hdiv).symm
  have huniq : ∀ i j, χ.w i = p * s → χ.w j = p * s → i = j := fun i j hi hj =>
    χ.eq_of_rank_le_one hzX hrank hi hj
  -- the coefficients below the top weight
  set a₀ : Fin χ.d → k := fun i =>
    if s ∣ χ.w i ∧ χ.w i < p * s then expCoeff v (χ.w i / s) (z i) else 0 with ha₀
  have ha₀0 : ∀ i, ¬ s ∣ χ.w i → a₀ i = 0 := fun i hi => ite_eq_right (fun h => hi h.1)
  have ha₀exp : ∀ i, s ∣ χ.w i → χ.w i < p * s → a₀ i = expCoeff v (χ.w i / s) (z i) :=
    fun i hi hi' => ite_eq_left ⟨hi, hi'⟩
  by_cases htopex : ∃ i₀, χ.w i₀ = p * s
  swap
  · push Not at htopex
    exact χ.mem_lieCentraliserRed_of_curve c p hp J hJ hJI hzX hzH hs hvJ hvU hvs ha₀0 ha₀exp
      hle fun g _ i hi => absurd hi (htopex i)
  obtain ⟨i₀, hi₀⟩ := htopex
  have hi₀s : χ.w i₀ / s = p := by rw [hi₀, Nat.mul_div_cancel _ hs]
  have ha₀i₀ : a₀ i₀ = 0 := ite_eq_right (fun h => lt_irrefl _ (hi₀ ▸ h.2))
  -- the family of curves with top coefficient `t`
  set a : k → Fin χ.d → k := fun t => Function.update a₀ i₀ t with ha
  have ha0 : ∀ t i, ¬ s ∣ χ.w i → a t i = 0 := by
    intro t i hi
    have hii : i ≠ i₀ := by rintro rfl; exact hi ⟨p, by rw [hi₀, mul_comm]⟩
    simp only [ha, Function.update_of_ne hii]
    exact ha₀0 i hi
  have haexp : ∀ t i, s ∣ χ.w i → χ.w i < p * s → a t i = expCoeff v (χ.w i / s) (z i) := by
    intro t i hi hi'
    have hii : i ≠ i₀ := by rintro rfl; exact lt_irrefl _ (hi₀ ▸ hi')
    simp only [ha, Function.update_of_ne hii]
    exact ha₀exp i hi hi'
  have hlow : ∀ i, i ≠ i₀ → ∀ m, p ≤ m → m * s ≠ χ.w i := by
    intro i hii m hm hms
    have h1 := hle i ⟨m, by rw [← hms, mul_comm]⟩
    rw [← hms] at h1
    have : m ≤ p := Nat.le_of_mul_le_mul_right h1 hs
    exact hii (huniq i i₀ (by rw [← hms, show m = p by omega]) hi₀)
  have hcoeff : ∀ t i, i ≠ i₀ → χ.curveCoeff s (a t) i = χ.curveCoeff s a₀ i := by
    intro t i hii
    simp only [UnipotentChart.curveCoeff, ha, Function.update_of_ne hii]
  have hcoeff₀ : ∀ t, χ.curveCoeff s (a t) i₀ = Polynomial.C t * Polynomial.X ^ p := by
    intro t
    simp only [UnipotentChart.curveCoeff, ha, Function.update_self, hi₀s]
  -- the action of `J` on the top coefficient
  set α : WithConv (A →ₐ[k] k) → k := fun g =>
    (χ.P (Ideal.Quotient.mk I_Q (conjAlgEquiv g (z i₀)))).coeff (Finsupp.single i₀ 1) with hα
  set β : WithConv (A →ₐ[k] k) → k := fun g =>
    (χ.curve s a₀ (conjAlgEquiv g (z i₀))).coeff p with hβ
  set e : WithConv (A →ₐ[k] k) → k → k := fun g t => α g * t + β g with he
  have hform : ∀ g ∈ J, ∀ t, χ.curve s (a t) (conjAlgEquiv g (z i₀)) =
      Polynomial.C (e g t) * Polynomial.X ^ p := by
    intro g hg t
    have hq := χ.isWeightedHomogeneous_conj hzH (hJ hg) i₀
    rw [hi₀] at hq
    rw [eq_C_mul_X_pow_of_polyGood hs (χ.polyGood_curve (ha0 t) hq), χ.curve_apply,
      χ.coeff_aeval_update ha₀i₀ hi₀ hs t hq, ← χ.curve_apply]
    simp only [he, hα, hβ]
    ring_nf
  have hcomp : ∀ g ∈ J, ∀ t,
      (χ.curve s (a t)).comp (conjAlgEquiv g).toAlgHom = χ.curve s (a (e g t)) := by
    intro g hg t
    refine χ.algHom_ext hzX
      (fun y hy => χ.curve_eq_zero s (a t) (conjAlgEquiv_mem_sup (hJ hg) (hJI g hg) hy))
      (fun y hy => χ.curve_eq_zero s (a (e g t)) hy) fun i => ?_
    show χ.curve s (a t) (conjAlgEquiv g (z i)) = _
    by_cases hii : i = i₀
    · subst hii
      rw [hform g hg t, χ.curve_z hzX, hcoeff₀]
    · rw [χ.curve_conj_z p hp hzX hzH hs hvU hvs (ha0 t) (haexp t) (hJ hg) (hvJ g hg)
        (hlow i hii), χ.curve_z hzX, χ.curve_z hzX, hcoeff t i hii, hcoeff _ i hii]
  have hcoeffp : ∀ x y : k, Polynomial.C x * Polynomial.X ^ p = Polynomial.C y * Polynomial.X ^ p →
      x = y := by
    intro x y h
    have := congrArg (fun f : Polynomial k => f.coeff p) h
    simpa using this
  have he1 : ∀ t, e 1 t = t := by
    intro t
    apply hcoeffp
    rw [← hform 1 J.one_mem t, conjAlgEquiv_one', χ.curve_z hzX, hcoeff₀]
  have hmul : ∀ g ∈ J, ∀ h ∈ J, ∀ t, e (g * h) t = e g (e h t) := by
    intro g hg h hh t
    apply hcoeffp
    rw [← hform _ (J.mul_mem hg hh) t, ← hform g hg, conjAlgEquiv_mul_eq_trans,
      AlgEquiv.trans_apply, ← hcomp h hh t]
    rfl
  obtain ⟨t, ht⟩ := hJp.exists_affine_fixed e he1 hmul fun g _ => ⟨α g, β g, fun _ => rfl⟩
  refine χ.mem_lieCentraliserRed_of_curve c p hp J hJ hJI hzX hzH hs hvJ hvU hvs (ha0 t)
    (haexp t) hle fun g hg i hi => ?_
  obtain rfl := huniq i i₀ hi hi₀
  rw [hform g hg t, ht g hg, χ.curve_z hzX, hcoeff₀]

end Lift

end AlgebraicGeometry.GroupScheme
