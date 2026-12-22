import AlgGroups.Structure.Lie.Curve
import AlgGroups.Structure.SolvableTori
import AlgGroups.Structure.RootSubgroups.Graded

/-!
# The exponential curve of a tangent vector (characteristic `0`)

For a tangent vector `v ∈ Lie G` let `D_v = (id ⊗ v) ∘ Δ : A → A` be the associated invariant
derivation. If `D_v` is locally nilpotent at `1` (for each `a`, `ε(D_vⁿ a) = 0` for `n ≫ 0`)
and `char k = 0`, then `ψ(a) = ∑ₙ ε(D_vⁿ a) Xⁿ / n!` is an algebra map `A → k[X]`, a curve through
`1` with tangent vector `v`. If `v` is fixed by `J ≤ G(k)` then `D_v` commutes with conjugation
by `J`, so `ψ` is `J`-invariant and the curve lemma puts `v` in `Lie(C_G(J)_red)`.

## Main results

* `invDeriv`, `invDeriv_mul`: `D_v` is a derivation.
* `invDeriv_pow_mul`: the Leibniz rule for `D_vⁿ`.
* `expAlgHom`: the exponential curve.
* `mem_lieCentralizerRed_of_isLocNil` (characteristic `0`: a fixed vector with locally nilpotent invariant derivation lies in `Lie(C_G(J)_red)`).
-/

open CategoryTheory AlgebraicGeometry WithConv Polynomial TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

section InvDeriv

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

/-- The invariant derivation `D_v = (id ⊗ v) ∘ Δ` attached to a tangent vector `v`. -/
noncomputable def invDeriv (v : PointDerivation k A) : A →ₗ[k] A :=
  (toConv (LinearMap.id : A →ₗ[k] A) * toConv (Algebra.linearMap k A ∘ₗ v.toLinearMap)).ofConv

lemma invDeriv_repr (v : PointDerivation k A) {a : A} {ι : Type*}
    (𝓡 : Coalgebra.Repr k a ι) : invDeriv v a = ∑ i ∈ 𝓡.index, v (𝓡.right i) • 𝓡.left i := by
  have := 𝓡.convMul_apply (toConv (LinearMap.id : A →ₗ[k] A))
    (toConv (Algebra.linearMap k A ∘ₗ v.toLinearMap))
  refine this.trans (Finset.sum_congr rfl fun i _ => ?_)
  change 𝓡.left i * algebraMap k A (v (𝓡.right i)) = _
  rw [Algebra.smul_def, mul_comm]

lemma sum_counit_right_smul {a : A} {ι : Type*} (𝓡 : Coalgebra.Repr k a ι) :
    ∑ i ∈ 𝓡.index, Coalgebra.counit (R := k) (𝓡.right i) • 𝓡.left i = a := by
  have := congrArg (TensorProduct.rid k A) (Coalgebra.sum_tmul_counit_eq 𝓡)
  rw [map_sum] at this
  simpa only [TensorProduct.rid_tmul, one_smul] using this

/-- `D_v` is a derivation. -/
lemma invDeriv_mul (v : PointDerivation k A) (a b : A) :
    invDeriv v (a * b) = a * invDeriv v b + invDeriv v a * b := by
  classical
  let 𝓡a := Coalgebra.Repr.arbitrary k a
  let 𝓡b := Coalgebra.Repr.arbitrary k b
  rw [invDeriv_repr v (𝓡a.mul 𝓡b), invDeriv_repr v 𝓡b, invDeriv_repr v 𝓡a]
  have e1 := sum_counit_right_smul 𝓡a
  have e2 := sum_counit_right_smul 𝓡b
  calc _ = (∑ i ∈ 𝓡a.index, Coalgebra.counit (R := k) (𝓡a.right i) • 𝓡a.left i) *
          (∑ j ∈ 𝓡b.index, v (𝓡b.right j) • 𝓡b.left j) +
        (∑ i ∈ 𝓡a.index, v (𝓡a.right i) • 𝓡a.left i) *
          (∑ j ∈ 𝓡b.index, Coalgebra.counit (R := k) (𝓡b.right j) • 𝓡b.left j) := by
        simp only [Coalgebra.Repr.mul_index, Coalgebra.Repr.mul_left, Coalgebra.Repr.mul_right,
          PointDerivation.apply_mul, add_smul, Finset.sum_add_distrib, Finset.sum_mul_sum,
          Finset.sum_product, smul_mul_smul_comm]
    _ = _ := by rw [e1, e2]

lemma counit_invDeriv (v : PointDerivation k A) (a : A) :
    Coalgebra.counit (R := k) (invDeriv v a) = v a := by
  classical
  let 𝓡 := Coalgebra.Repr.arbitrary k a
  rw [invDeriv_repr v 𝓡]
  conv_rhs => rw [← Coalgebra.sum_counit_smul 𝓡]
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

lemma invDeriv_one (v : PointDerivation k A) : invDeriv v 1 = 0 := by
  have h := invDeriv_mul v 1 1
  simp only [mul_one, one_mul] at h
  exact left_eq_add.mp h

/-- The Leibniz rule for `D_vⁿ`. -/
lemma invDeriv_pow_mul (v : PointDerivation k A) (n : ℕ) (a b : A) :
    (invDeriv v ^ n) (a * b) =
      ∑ m ∈ Finset.range (n + 1), n.choose m • ((invDeriv v ^ m) a * (invDeriv v ^ (n - m)) b) := by
  set D := invDeriv v
  set L : Module.End k (A ⊗[k] A) := D.rTensor A
  set R : Module.End k (A ⊗[k] A) := D.lTensor A
  have key : D ∘ₗ LinearMap.mul' k A = LinearMap.mul' k A ∘ₗ (L + R) := by
    apply TensorProduct.ext'
    intro x y
    simp [L, R, D, invDeriv_mul, add_comm]
  have hpow : ∀ n : ℕ, (D ^ n) ∘ₗ LinearMap.mul' k A = LinearMap.mul' k A ∘ₗ (L + R) ^ n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.comp_assoc,
        ih, ← LinearMap.comp_assoc, key, LinearMap.comp_assoc]
  have hc : Commute L R := by
    change L * R = R * L
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.rTensor_comp_lTensor,
      LinearMap.lTensor_comp_rTensor]
  have := congrArg (fun f => f (a ⊗ₜ b)) (hpow n)
  simp only [LinearMap.comp_apply, LinearMap.mul'_apply] at this
  rw [this, hc.add_pow, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, natCast_apply_eq_smul, map_nsmul, map_nsmul,
    map_nsmul, LinearMap.rTensor_pow, LinearMap.lTensor_pow]
  simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearMap.mul'_apply]

end InvDeriv

section Exp

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

/-- The `n`-th coefficient `ε(D_vⁿ a) / n!` of the exponential curve. -/
noncomputable def expCoeff (v : PointDerivation k A) (n : ℕ) (a : A) : k :=
  Coalgebra.counit (R := k) ((invDeriv v ^ n) a) / n.factorial

/-- `D_v` is locally nilpotent at the identity. -/
def IsLocNil (v : PointDerivation k A) : Prop :=
  ∀ a : A, ∃ N : ℕ, ∀ n ≥ N, Coalgebra.counit (R := k) ((invDeriv v ^ n) a) = 0

/-- The exponential curve `a ↦ ∑ₙ ε(D_vⁿ a) Xⁿ / n!`, as a function. -/
noncomputable def expPoly (v : PointDerivation k A) (h : IsLocNil v) (a : A) : k[X] :=
  ∑ n ∈ Finset.range (Classical.choose (h a)), Polynomial.monomial n (expCoeff v n a)

lemma coeff_expPoly (v : PointDerivation k A) (h : IsLocNil v) (a : A) (n : ℕ) :
    (expPoly v h a).coeff n = expCoeff v n a := by
  classical
  rw [expPoly, Polynomial.finsetSum_coeff]
  by_cases hn : n < Classical.choose (h a)
  · rw [Finset.sum_eq_single n (fun b _ hb => by rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right hb.symm])
      (fun h' => absurd (Finset.mem_range.2 hn) h'), Polynomial.coeff_monomial, Finsupp.single_apply,
      ite_eq_left rfl]
  · rw [Finset.sum_eq_zero (fun b hb => by
      rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right]
      rintro rfl
      exact hn (Finset.mem_range.1 hb))]
    have := Classical.choose_spec (h a) n (by omega)
    simp [expCoeff, this]

lemma expCoeff_one (v : PointDerivation k A) (n : ℕ) :
    expCoeff v n 1 = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [expCoeff]
  | succ n => simp [expCoeff, pow_succ, invDeriv_one]

lemma expCoeff_mul [CharZero k] (v : PointDerivation k A) (n : ℕ) (a b : A) :
    expCoeff v n (a * b) =
      ∑ m ∈ Finset.range (n + 1), expCoeff v m a * expCoeff v (n - m) b := by
  rw [expCoeff, invDeriv_pow_mul, map_sum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [map_nsmul, ← Bialgebra.counitAlgHom_apply, map_mul, Bialgebra.counitAlgHom_apply,
    Bialgebra.counitAlgHom_apply, expCoeff, expCoeff, nsmul_eq_mul]
  have h := Nat.choose_mul_factorial_mul_factorial hmn
  have h' : (n.choose m : k) * m.factorial * (n - m).factorial = n.factorial := by
    exact_mod_cast h
  rw [← h']
  have : (m.factorial : k) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have : ((n - m).factorial : k) ≠ 0 := by exact_mod_cast (n - m).factorial_ne_zero
  have : (n.choose m : k) ≠ 0 := by exact_mod_cast (Nat.choose_pos hmn).ne'
  field_simp

/-- The exponential curve of a locally nilpotent tangent vector (characteristic `0`). -/
noncomputable def expAlgHom [CharZero k] (v : PointDerivation k A) (h : IsLocNil v) :
    A →ₐ[k] k[X] :=
  AlgHom.ofLinearMap
    { toFun := expPoly v h
      map_add' a b := by
        ext n
        simp only [coeff_expPoly, Polynomial.coeff_add, expCoeff, map_add, add_div]
      map_smul' r a := by
        ext n
        simp only [coeff_expPoly, AddMonoidAlgebra.coeff_smul_apply, expCoeff, map_smul, smul_eq_mul,
          RingHom.id_apply, mul_div_assoc] }
    (by
      ext n
      simp only [LinearMap.coe_mk, AddHom.coe_mk, coeff_expPoly, expCoeff_one,
        Polynomial.coeff_one])
    (fun a b => by
      ext n
      simp only [LinearMap.coe_mk, AddHom.coe_mk, coeff_expPoly, Polynomial.coeff_mul,
        expCoeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => expCoeff v i a * expCoeff v j b)])

lemma coeff_expAlgHom [CharZero k] (v : PointDerivation k A) (h : IsLocNil v) (a : A) (n : ℕ) :
    (expAlgHom v h a).coeff n = expCoeff v n a :=
  coeff_expPoly v h a n

lemma coeff_zero_expAlgHom [CharZero k] (v : PointDerivation k A) (h : IsLocNil v) (a : A) :
    (expAlgHom v h a).coeff 0 = Coalgebra.counit (R := k) a := by
  simp [coeff_expAlgHom, expCoeff]

end Exp

section LocNil

open CommutingCocharacters

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))

lemma invDeriv_eq_rid (v : PointDerivation k A) (a : A) :
    invDeriv v a =
      TensorProduct.rid k A (LinearMap.lTensor A v.toLinearMap (Coalgebra.comul (R := k) a)) := by
  classical
  let 𝓡 := Coalgebra.Repr.arbitrary k a
  rw [invDeriv_repr v 𝓡, ← 𝓡.eq, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp
  rfl

/-- `D_v` strictly lowers the `λ`-weight when `v` has only positive `λ`-weights. -/
lemma dynCoeff_invDeriv_dynCoeff {v : PointDerivation k A}
    (hv : ∀ q : ℤ, q ≤ 0 → pdWeightProj c q v = 0) {m n : ℤ} (hmn : n ≤ m) (a : A) :
    dynCoeff k c m (invDeriv v (dynCoeff k c n a)) = 0 := by
  classical
  let 𝓡 := Coalgebra.Repr.arbitrary k a
  rw [invDeriv_eq_rid, comul_dynCoeff c n a 𝓡]
  simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
  rw [← dynCoeffLin_apply c, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [map_smul, dynCoeffLin_apply, dynCoeff_dynCoeff]
  split_ifs with h
  · subst h
    have := congrArg (fun D : PointDerivation k A => D (𝓡.right i)) (hv (n - m) (by omega))
    simp only [pdWeightProj_apply] at this
    change v (dynCoeff k c (n - m) (𝓡.right i)) • _ = _
    rw [this]
    simp
  · simp

lemma dynCoeff_invDeriv_of {v : PointDerivation k A}
    (hv : ∀ q : ℤ, q ≤ 0 → pdWeightProj c q v = 0) {N : ℤ} {x : A}
    (hx : ∀ m, N ≤ m → dynCoeff k c m x = 0) :
    ∀ m, N - 1 ≤ m → dynCoeff k c m (invDeriv v x) = 0 := by
  intro m hm
  rw [← sum_dynSupport_dynCoeff c x, map_sum, ← dynCoeffLin_apply c, map_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  by_cases hn : n ≤ m
  · exact dynCoeff_invDeriv_dynCoeff c hv hn x
  · rw [hx n (by omega)]
    simp [dynCoeff_zero_elt]

lemma dynCoeff_invDeriv_pow_of {v : PointDerivation k A}
    (hv : ∀ q : ℤ, q ≤ 0 → pdWeightProj c q v = 0) {N : ℤ} {x : A}
    (hx : ∀ m, N ≤ m → dynCoeff k c m x = 0) (j : ℕ) :
    ∀ m, N - j ≤ m → dynCoeff k c m ((invDeriv v ^ j) x) = 0 := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    intro m hm
    rw [pow_succ', mul_apply_eq_comp]
    exact dynCoeff_invDeriv_of c hv ih m (by push_cast at hm; omega)

/-- **(a)** A tangent vector of `Q_λ = U_G(λ)` has a locally nilpotent invariant derivation. -/
theorem isLocNil_of_mem_pointDerivationKill {v : PointDerivation k A}
    (hv : v ∈ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c)) : IsLocNil v := by
  rw [mem_pointDerivationKill_dynamicUnipotent_iff] at hv
  intro a
  obtain ⟨B, hB⟩ := (dynSupport c a).bddAbove
  have hx : ∀ m, B + 1 ≤ m → dynCoeff k c m a = 0 := fun m hm =>
    dynCoeff_eq_zero_of_notMem fun h => by have := hB h; omega
  refine ⟨B.toNat + 1, fun n hn => ?_⟩
  have h0 := dynCoeff_invDeriv_pow_of c hv hx n 0 (by omega)
  have := counit_dynCoeff k c 0 ((invDeriv v ^ n) a)
  rw [h0, ite_eq_left rfl, map_zero] at this
  exact this.symm

end LocNil

section Conj

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [_root_.IsReduced A]

/-- If `Ad g v = v` then `D_v` commutes with conjugation by `g`. -/
lemma invDeriv_conj {v : PointDerivation k A} {g : WithConv (A →ₐ[k] k)} (hg : Ad g v = v)
    (a : A) : invDeriv v (conjAlgEquiv g a) = conjAlgEquiv g (invDeriv v a) := by
  classical
  let 𝓡 := Coalgebra.Repr.arbitrary k a
  have hc : ∀ x, ((conjBialgEquiv g).toBialgHom.toCoalgHom : A →ₗc[k] A) x = conjAlgEquiv g x := fun _ => rfl
  have e : invDeriv v (conjAlgEquiv g a) = _ := invDeriv_repr v (𝓡.induced ((conjBialgEquiv g).toBialgHom.toCoalgHom))
  rw [e, invDeriv_repr v 𝓡, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Coalgebra.Repr.induced_left, Coalgebra.Repr.induced_right, Function.comp_apply,
    hc, map_smul]
  rw [← Ad_apply, hg]

lemma counit_invDeriv_pow_conj {v : PointDerivation k A} {g : WithConv (A →ₐ[k] k)}
    (hg : Ad g v = v) (n : ℕ) (a : A) :
    Coalgebra.counit (R := k) ((invDeriv v ^ n) (conjAlgEquiv g a)) =
      Coalgebra.counit (R := k) ((invDeriv v ^ n) a) := by
  have : ∀ n : ℕ, (invDeriv v ^ n) (conjAlgEquiv g a) = conjAlgEquiv g ((invDeriv v ^ n) a) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, invDeriv_conj hg]
  rw [this, counit_conjAlgEquiv]

/-- **Characteristic `0`.** A `J`-fixed tangent vector `v` whose invariant derivation is
locally nilpotent at `1` lies in `Lie(C_G(J)_red)`. -/
theorem mem_lieCentralizerRed_of_isLocNil [CharZero k] {J : Subgroup (WithConv (A →ₐ[k] k))}
    {v : PointDerivation k A} (hv : v ∈ lieFixed J) (h : IsLocNil v) :
    v ∈ lieCentralizerRed J := by
  have hJ : ∀ g ∈ J, ∀ a, expAlgHom v h (conjAlgEquiv g a) = expAlgHom v h a := by
    intro g hg a
    ext n
    rw [coeff_expAlgHom, coeff_expAlgHom, expCoeff, expCoeff, counit_invDeriv_pow_conj (hv g hg)]
  have hmem := curveTangent_mem_lieCentralizerRed J (expAlgHom v h)
    (coeff_zero_expAlgHom v h) hJ
  convert hmem using 1
  ext a
  rw [curveTangent_apply, coeff_expAlgHom, expCoeff, pow_one, counit_invDeriv]
  simp

/-- **Characteristic `0`.** A `J`-fixed tangent vector of `Q_λ` lies in
`Lie(C_G(J)_red)`. -/
theorem mem_lieCentralizerRed_of_mem_unipotent [CharZero k]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) {J : Subgroup (WithConv (A →ₐ[k] k))}
    {v : PointDerivation k A} (hv : v ∈ lieFixed J)
    (hQ : v ∈ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c)) :
    v ∈ lieCentralizerRed J :=
  mem_lieCentralizerRed_of_isLocNil hv (isLocNil_of_mem_pointDerivationKill c hQ)

/-- The same, with the characteristic hypothesis phrased as `ringChar k = 0`. -/
theorem mem_lieCentralizerRed_of_mem_unipotent_of_ringChar_eq_zero (hk : ringChar k = 0)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) {J : Subgroup (WithConv (A →ₐ[k] k))}
    {v : PointDerivation k A} (hv : v ∈ lieFixed J)
    (hQ : v ∈ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c)) :
    v ∈ lieCentralizerRed J := by
  have : CharP k 0 := ringChar.eq_iff.mp hk
  haveI : CharZero k := CharP.charP_to_charZero k
  exact mem_lieCentralizerRed_of_mem_unipotent c hv hQ

end Conj

end AlgebraicGeometry.GroupScheme

