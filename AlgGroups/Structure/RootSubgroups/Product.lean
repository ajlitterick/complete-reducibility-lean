import AlgGroups.Structure.RootSubgroups.Coordinate
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Root subgroups: the product map `∏ U_α → U_G(λ)` (S2)

`k` is an algebraically closed field, `G = Spec A` a connected reductive group and
`T = Spec (A ⧸ I)` a maximal torus. Let `λ` be a cocharacter of `G` factoring through `T` and
`α_1, …, α_N` roots with `⟨α_i, λ⟩ > 0` (in any order).

## Main statements

* (S2.a) `dynamicUnipotentIdeal_le_rootSubgroupIdeal`: `U_α ≤ U_G(λ)` when `⟨α, λ⟩ > 0`.
* `rootPtGen`: the `R`-valued root point `x_α(x)`, for any commutative `k`-algebra `R` and `x ∈ R`.
* `torusConv_mul_rootPtGen_mul_inv`: `t x_α(x) t⁻¹ = x_α(α(t) x)` for `t ∈ T(k)`, `R`-valued.
* (S2.b) `prodPt`: the `k[X_1, …, X_N]`-point `x_{α_1}(X_1) ⋯ x_{α_N}(X_N)` of `G`, and
  `prodComorph : k[U_G(λ)] →ₐ[k] k[X_1, …, X_N]`, the comorphism of the multiplication map
  `U_{α_1} × ⋯ × U_{α_N} → U_G(λ)`.
* `prodPt_comp_conjAlgEquiv`: `T(k)`-equivariance of the multiplication map, where `t ∈ T(k)` acts
  on `k[X_1, …, X_N]` by `X_i ↦ α_i(t) X_i`.
* (S2.c) `prodComorph_mem_weightedHomogeneousSubmodule`: `μ*` sends the degree-`n` part of the
  `λ`-grading (`uniGradeSubmodule`) to weighted-homogeneous polynomials of degree `n`, `X_i` of
  weight `⟨α_i, λ⟩` (`posWeight`). Proved from equivariance at `t = λ(lam)`, `lam ∈ kˣ`, via
  `mem_weightedHomogeneousSubmodule_of_aeval_scale`.

S2.d (`μ*` is an isomorphism on cotangent spaces) and S2.e (`μ*` bijective) are in `ProductIso`.
-/

universe u

open CategoryTheory AlgebraicGeometry
open scoped MonObj

namespace AlgebraicGeometry

namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

section KillsMul

variable {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- The `T`-points of `G` killing a Hopf ideal form a subgroup of `G(T)`. -/
noncomputable def killsSubgroupGen (J : Ideal A) [J.IsHopfIdeal k] (T : Type u) [CommRing T]
    [Algebra k T] : Subgroup (WithConv (A →ₐ[k] T)) :=
  ((ClosedSubgroupScheme.ofHopfIdeal k A J).pointsSubgroup ((Spec ↧T).asOver (Spec ↧k))).comap
    (Spec.mapMulEquiv (R := k) (S := A) (T := T)).toMonoidHom

omit [IsAlgClosed k] in
lemma mem_killsSubgroupGen_iff (J : Ideal A) [J.IsHopfIdeal k] {T : Type u} [CommRing T]
    [Algebra k T] (g : WithConv (A →ₐ[k] T)) :
    g ∈ killsSubgroupGen J T ↔ KillsIdeal k A J g :=
  mem_pointsSubgroup_ofHopfIdeal_mapMulEquiv_iff k A J T g

end KillsMul

section WeightedScale

open MvPolynomial

variable {K σ : Type*} [Field K]

/-- The scaling `X_i ↦ lam ^ w_i X_i` multiplies a monomial by `lam ^ weight`. -/
lemma aeval_scale_monomial (lam : K) (w : σ → ℕ) (d : σ →₀ ℕ) (a : K) :
    aeval (fun i => lam ^ w i • (X i : MvPolynomial σ K)) (monomial d a) =
      monomial d (lam ^ Finsupp.weight w d * a) := by
  rw [aeval_monomial, monomial_eq, Finsupp.weight_apply, Finsupp.prod, Finsupp.prod,
    Finsupp.sum]
  simp_rw [smul_eq_C_mul, mul_pow, Finset.prod_mul_distrib, ← map_pow C, ← map_prod C,
    MvPolynomial.algebraMap_eq, ← mul_assoc, ← map_mul C, ← Finset.prod_pow_eq_pow_sum, smul_eq_mul,
    ← pow_mul, mul_comm (w _), mul_comm a]

lemma coeff_aeval_scale (lam : K) (w : σ → ℕ) (p : MvPolynomial σ K) (d : σ →₀ ℕ) :
    (aeval (fun i => lam ^ w i • (X i : MvPolynomial σ K)) p).coeff d =
      lam ^ Finsupp.weight w d * p.coeff d := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  simp_rw [aeval_scale_monomial, _root_.MvPolynomial.coeff_sum, _root_.MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, mul_zero]

/-- A polynomial with `p(lam^{w_1} X_1, …) = lam ^ n p` for all `lam ≠ 0` (over an infinite
field) is weighted homogeneous of degree `n`. -/
lemma mem_weightedHomogeneousSubmodule_of_aeval_scale [Infinite K] (w : σ → ℕ) (n : ℕ)
    (p : MvPolynomial σ K)
    (h : ∀ lam : Kˣ, aeval (fun i => (lam : K) ^ w i • (X i : MvPolynomial σ K)) p =
      (lam : K) ^ n • p) :
    p ∈ weightedHomogeneousSubmodule K w n := by
  rw [mem_weightedHomogeneousSubmodule]
  intro d hd
  by_contra hne
  have hroot : ∀ x : K, x ≠ 0 →
      (Polynomial.X ^ Finsupp.weight w d - Polynomial.X ^ n : Polynomial K).IsRoot x := by
    intro x hx
    have h1 := congrArg (fun q : MvPolynomial σ K => q.coeff d) (h (Units.mk0 x hx))
    rw [coeff_aeval_scale, AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul, Units.val_mk0] at h1
    simp [Polynomial.IsRoot, mul_right_cancel₀ hd h1]
  have hinf : Set.Infinite {x : K | x ≠ 0} := by
    convert Set.infinite_univ.sdiff (Set.finite_singleton (0 : K)) using 1
    ext x; simp
  have h0 := Polynomial.eq_zero_of_infinite_isRoot _ (hinf.mono fun x hx => hroot x hx)
  have h2 := congrArg (fun q : Polynomial K => q.coeff n) h0
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_zero] at h2
  simp [Ne.symm hne] at h2

end WeightedScale

section Product

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k]

/-- **S2.a.** `U_α ≤ U_G(λ)` when `λ` factors through `T` and `⟨α, λ⟩ > 0`. -/
theorem dynamicUnipotentIdeal_le_rootSubgroupIdeal
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)
    (hpos : 0 < cocharLatticeOf I c hc α) :
    dynamicUnipotentIdeal k A c ≤ rootSubgroupIdeal I hT α := by
  rw [← rootSubgroupIdealOf_eq_rootSubgroupIdeal I hred hT hα c hc hpos]
  exact le_sup_right

/-- The `R`-valued root point `x_α(x) ∈ G(R)`, `x ∈ R`: the composite
`A → k[U_α] ≅ k[𝔾ₐ] → R`, `X ↦ x`. -/
noncomputable def rootPtGen (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
    {R : Type u} [CommRing R] [Algebra k R] (x : R) : WithConv (A →ₐ[k] R) :=
  WithConv.toConv ((GaHopf.aeval k x).comp
    (((rootSubgroupBialgEquiv I hred hT hα).symm : A ⧸ rootSubgroupIdeal I hT α →ₐ[k] GaHopf k).comp
      (Ideal.Quotient.mkₐ k (rootSubgroupIdeal I hT α))))

lemma rootPtGen_eq_rootPt (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) (a : k) :
    rootPtGen I hred hT hα a = rootPt I hred hT hα a := rfl

lemma killsIdeal_rootPtGen (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
    {R : Type u} [CommRing R] [Algebra k R] (x : R) :
    KillsIdeal k A (rootSubgroupIdeal I hT α) (rootPtGen I hred hT hα x) := by
  intro a ha
  change GaHopf.aeval k x ((rootSubgroupBialgEquiv I hred hT hα).symm
    (Ideal.Quotient.mk _ a)) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero, map_zero]

/-- Post-composing the root point with `R → R'` moves the parameter. -/
lemma convPost_rootPtGen (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
    {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] (ψ : R →ₐ[k] R')
    (x : R) : convPost k A ψ (rootPtGen I hred hT hα x) = rootPtGen I hred hT hα (ψ x) := by
  rw [rootPtGen, convPost_apply, rootPtGen, ← AlgHom.comp_assoc]
  congr 2
  apply GaHopf.algHom_ext k
  rw [AlgHom.comp_apply, GaHopf.aeval_X, GaHopf.aeval_X]

/-- **S1.e (`R`-points).** For `t ∈ T(k)` and `x ∈ R`: `t · x_α(x) · t⁻¹ = x_α(α(t) x)` in `G(R)`. -/
theorem torusConv_mul_rootPtGen_mul_inv (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
    (t : WithConv (A →ₐ[k] k)) (ht : ∀ a ∈ I, t.ofConv a = 0)
    {R : Type u} [CommRing R] [Algebra k R] (x : R) :
    convPost k A (Algebra.ofId k R) t * rootPtGen I hred hT hα x *
        (convPost k A (Algebra.ofId k R) t)⁻¹ =
      rootPtGen I hred hT hα (torusPtChar I t ht (Multiplicative.ofAdd α) • x) := by
  set e := rootSubgroupBialgEquiv I hred hT hα
  set s := torusPtChar I t ht (Multiplicative.ofAdd α)
  have hψ : (e.symm : A ⧸ rootSubgroupIdeal I hT α →ₐ[k] GaHopf k).comp
      ((rootConj I hT α t ht).comp (e : GaHopf k →ₐ[k] A ⧸ rootSubgroupIdeal I hT α)) =
      GaHopf.aeval k (s • GaHopf.X k) := by
    apply GaHopf.algHom_ext k
    rw [GaHopf.aeval_X]
    change e.symm (rootConj I hT α t ht (rootCoord I hred hT hα)) = _
    rw [rootConj_rootCoord, map_smul]
    change s • e.symm (e (GaHopf.X k)) = _
    rw [BialgEquiv.symm_apply_apply]
  have hev : (GaHopf.aeval k x).comp (GaHopf.aeval k (s • GaHopf.X k)) =
      GaHopf.aeval k (s • x) := by
    apply GaHopf.algHom_ext k
    rw [AlgHom.comp_apply, GaHopf.aeval_X, map_smul, GaHopf.aeval_X, GaHopf.aeval_X]
  apply WithConv.ofConv_injective
  rw [← comp_conjAlgEquiv_of_algebra]
  ext b
  change GaHopf.aeval k x (e.symm (Ideal.Quotient.mk _ (conjAlgEquiv t b))) =
    GaHopf.aeval k (s • x) (e.symm (Ideal.Quotient.mk _ b))
  rw [← rootConj_mk I hT α t ht b]
  have h1 := AlgHom.congr_fun hψ (e.symm (Ideal.Quotient.mk _ b))
  change e.symm (rootConj I hT α t ht (e (e.symm (Ideal.Quotient.mk _ b)))) = _ at h1
  rw [BialgEquiv.apply_symm_apply] at h1
  rw [h1, ← hev]
  rfl

variable {I} in
/-- Hypotheses of S2: `α_1, …, α_N` are roots with `⟨α_i, λ⟩ > 0`. -/
def IsPosRootFamily (hT : IsMaxTorusIdeal k A I)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)
    {N : ℕ} (αs : Fin N → CharLattice k I) : Prop :=
  ∀ i, αs i ∈ rootSet I hT.isTorus ∧ 0 < cocharLatticeOf I c hc (αs i)

/-- **S2.b.** The `k[X_1, …, X_N]`-point `x_{α_1}(X_1) ⋯ x_{α_N}(X_N)` of `G`. -/
noncomputable def prodPt (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {N : ℕ} (αs : Fin N → CharLattice k I)
    (hαs : ∀ i, αs i ∈ rootSet I hT.isTorus) : WithConv (A →ₐ[k] MvPolynomial (Fin N) k) :=
  (List.ofFn fun i => rootPtGen I hred hT (hαs i) (MvPolynomial.X i)).prod

/-- **S2.b.** The product point lies in `U_G(λ)`. -/
theorem killsIdeal_prodPt (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)
    {N : ℕ} (αs : Fin N → CharLattice k I) (h : IsPosRootFamily hT c hc αs) :
    KillsIdeal k A (dynamicUnipotentIdeal k A c) (prodPt I hred hT αs fun i => (h i).1) := by
  rw [← mem_killsSubgroupGen_iff]
  refine Subgroup.list_prod_mem (K := killsSubgroupGen _ _) (fun g hg => ?_)
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hg
  rw [mem_killsSubgroupGen_iff]
  intro a ha
  exact killsIdeal_rootPtGen I hred hT (h i).1 _ a
    (dynamicUnipotentIdeal_le_rootSubgroupIdeal I hred hT (h i).1 c hc (h i).2 ha)

/-- **S2.b.** The comorphism `μ* : k[U_G(λ)] → k[X_1, …, X_N]` of the multiplication map
`U_{α_1} × ⋯ × U_{α_N} → U_G(λ)`. -/
noncomputable def prodComorph (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)
    {N : ℕ} (αs : Fin N → CharLattice k I) (h : IsPosRootFamily hT c hc αs) :
    (A ⧸ dynamicUnipotentIdeal k A c) →ₐ[k] MvPolynomial (Fin N) k :=
  Ideal.Quotient.liftₐ _ (prodPt I hred hT αs fun i => (h i).1).ofConv
    (killsIdeal_prodPt I hred hT c hc αs h)

lemma prodComorph_mk (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)
    {N : ℕ} (αs : Fin N → CharLattice k I) (h : IsPosRootFamily hT c hc αs) (a : A) :
    prodComorph I hred hT c hc αs h (Ideal.Quotient.mk _ a) =
      (prodPt I hred hT αs fun i => (h i).1).ofConv a := rfl

/-- The action of `t ∈ T(k)` on `k[X_1, …, X_N]`: `X_i ↦ α_i(t) X_i`. -/
noncomputable def torusScale (t : WithConv (A →ₐ[k] k)) (ht : ∀ a ∈ I, t.ofConv a = 0)
    {N : ℕ} (αs : Fin N → CharLattice k I) : MvPolynomial (Fin N) k →ₐ[k] MvPolynomial (Fin N) k :=
  MvPolynomial.aeval fun i => torusPtChar I t ht (Multiplicative.ofAdd (αs i)) • MvPolynomial.X i

/-- **`T(k)`-equivariance of the product map**: `t · μ(x) · t⁻¹ = μ(α_1(t) x_1, …)`, as
`μ* ∘ conj_t = scale_t ∘ μ*`. -/
theorem prodPt_comp_conjAlgEquiv (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {N : ℕ} (αs : Fin N → CharLattice k I)
    (hαs : ∀ i, αs i ∈ rootSet I hT.isTorus)
    (t : WithConv (A →ₐ[k] k)) (ht : ∀ a ∈ I, t.ofConv a = 0) :
    (prodPt I hred hT αs hαs).ofConv.comp (conjAlgEquiv t).toAlgHom =
      (torusScale I t ht αs).comp (prodPt I hred hT αs hαs).ofConv := by
  have key : MulAut.conj (convPost k A (Algebra.ofId k (MvPolynomial (Fin N) k)) t)
      (prodPt I hred hT αs hαs) = convPost k A (torusScale I t ht αs) (prodPt I hred hT αs hαs) := by
    rw [prodPt, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
    congr 1
    refine congrArg List.ofFn (funext fun i => ?_)
    simp only [Function.comp_apply, MulAut.conj_apply]
    rw [torusConv_mul_rootPtGen_mul_inv I hred hT (hαs i) t ht, convPost_rootPtGen]
    congr 1
    simp [torusScale]
  rw [comp_conjAlgEquiv_of_algebra, ← MulAut.conj_apply, key]
  exact congrArg WithConv.ofConv (convPost_apply k A _ (prodPt I hred hT αs hαs).ofConv)

omit [Algebra.FiniteType k A] [IsDomain A] [I.IsHopfIdeal k] in
lemma cocharEval_kills (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hc : CocharFactorsThrough I c) (lam : kˣ) :
    ∀ a ∈ I, (cocharEval (k := k) c lam).ofConv a = 0 :=
  (cocharFactorsThrough_iff_forall_cocharEval I c).1 hc lam

omit [Algebra.FiniteType k A] [IsDomain A] in
/-- `α(λ(lam)) = lam ^ ⟨α, λ⟩`. -/
lemma torusPtChar_cocharEval (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hc : CocharFactorsThrough I c) (lam : kˣ) (α : CharLattice k I) :
    torusPtChar I (cocharEval (k := k) c lam)
        (cocharEval_kills I c hc lam)
        (Multiplicative.ofAdd α) =
      (lam : k) ^ cocharLatticeOf I c hc α := by
  rw [torusPtChar_ofAdd]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (Additive.toMul α).val
  rw [← ha]
  change laurentEvalT (k := k) k lam (cocharAlg k c a) = _
  rw [← cocharQuot_mk I c hc, ha, cocharQuot_groupLike I c hc (Additive.toMul α),
    laurentEvalT_single, smul_eq_mul, mul_one]
  rfl

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
/-- `χ(s t) = χ(s) χ(t)`. -/
lemma torusPtChar_mul {s t : WithConv (A →ₐ[k] k)}
    (hs : ∀ a ∈ I, s.ofConv a = 0) (ht : ∀ a ∈ I, t.ofConv a = 0)
    (hst : ∀ a ∈ I, (s * t).ofConv a = 0) (x : Multiplicative (CharLattice k I)) :
    torusPtChar I (s * t) hst x = torusPtChar I s hs x * torusPtChar I t ht x := by
  obtain ⟨s', rfl⟩ := exists_kPointsPullHom_mk_eq I hs
  obtain ⟨t', rfl⟩ := exists_kPointsPullHom_mk_eq I ht
  have key : ∀ (u : WithConv ((A ⧸ I) →ₐ[k] k)) (v : WithConv (A →ₐ[k] k)) (hv)
      (_ : kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I) u = v),
      torusPtChar I v hv x = u.ofConv (Additive.toMul (Multiplicative.toAdd x)).val := by
    rintro u v hv rfl
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (Additive.toMul (Multiplicative.toAdd x)).val
    change Ideal.Quotient.liftₐ I _ hv (Additive.toMul (Multiplicative.toAdd x)).val = _
    rw [← ha]; rfl
  rw [key (s' * t') _ hst (map_mul _ _ _), key s' _ hs rfl, key t' _ ht rfl, AlgHom.convMul_apply]
  simp [(Additive.toMul (Multiplicative.toAdd x)).isGroupLikeElem_val.comul_eq_tmul_self]

omit [Algebra.FiniteType k A] [IsDomain A] in
/-- If `m [c₁] = [c₂] + n [c₃]` in `Y(T)` then `c₁(t)^m = c₂(t) c₃(t)^n`. -/
lemma cocharEval_zpow_eq_mul
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    {c₁ c₂ c₃ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} (h₁ : CocharFactorsThrough I c₁)
    (h₂ : CocharFactorsThrough I c₂) (h₃ : CocharFactorsThrough I c₃) (m n : ℤ)
    (h : ∀ x, m * cocharLatticeOf I c₁ h₁ x =
      cocharLatticeOf I c₂ h₂ x + n * cocharLatticeOf I c₃ h₃ x) (lam : kˣ) :
    cocharEval (k := k) c₁ (lam ^ m) = cocharEval (k := k) c₂ lam * cocharEval (k := k) c₃ (lam ^ n) := by
  have hk : ∀ a ∈ I, (cocharEval (k := k) c₂ lam * cocharEval (k := k) c₃ (lam ^ n)).ofConv a = 0 :=
    (mem_killSubgroup_iff I _).mp (mul_mem
      ((mem_killSubgroup_iff I _).mpr (cocharEval_kills I c₂ h₂ lam))
      ((mem_killSubgroup_iff I _).mpr (cocharEval_kills I c₃ h₃ _)))
  rw [← diagPoint_torusPtChar I hT _ (cocharEval_kills I c₁ h₁ (lam ^ m)),
    ← diagPoint_torusPtChar I hT _ hk]
  congr 1
  refine MonoidHom.ext fun x => ?_
  have hmul : torusPtChar I _ hk x = torusPtChar I _ (cocharEval_kills I c₂ h₂ lam) x *
      torusPtChar I _ (cocharEval_kills I c₃ h₃ (lam ^ n)) x :=
    torusPtChar_mul I _ _ hk x
  rw [hmul]
  obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective x
  rw [torusPtChar_cocharEval I c₁ h₁, torusPtChar_cocharEval I c₂ h₂, torusPtChar_cocharEval I c₃ h₃, Units.val_zpow_eq_zpow_val,
    Units.val_zpow_eq_zpow_val, ← zpow_mul, ← zpow_mul, h, zpow_add₀ (Units.ne_zero lam)]

/-- The weights `⟨α_i, λ⟩ ∈ ℕ` of the variables. -/
noncomputable def posWeight (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hc : CocharFactorsThrough I c) {N : ℕ} (αs : Fin N → CharLattice k I) : Fin N → ℕ :=
  fun i => (cocharLatticeOf I c hc (αs i)).toNat

/-- **S2.c.** `μ*` is graded: it maps the degree-`n` part of `k[U_G(λ)]` (for the `λ`-grading)
into the weighted-homogeneous polynomials of degree `n`, `X_i` having weight `⟨α_i, λ⟩`. -/
theorem prodComorph_mem_weightedHomogeneousSubmodule
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)
    {N : ℕ} (αs : Fin N → CharLattice k I) (h : IsPosRootFamily hT c hc αs) {n : ℕ}
    {b : A ⧸ dynamicUnipotentIdeal k A c} (hb : b ∈ uniGradeSubmodule (k := k) (A := A) c n) :
    prodComorph I hred hT c hc αs h b ∈
      MvPolynomial.weightedHomogeneousSubmodule k (posWeight I c hc αs) n := by
  apply mem_weightedHomogeneousSubmodule_of_aeval_scale
  intro lam
  have hk := cocharEval_kills I c hc lam
  have hscale : torusScale I (cocharEval (k := k) c lam) hk αs =
      MvPolynomial.aeval (fun i => (lam : k) ^ posWeight I c hc αs i • MvPolynomial.X i) := by
    unfold torusScale
    congr 1
    funext i
    rw [torusPtChar_cocharEval I c hc, posWeight, ← zpow_natCast, Int.toNat_of_nonneg (h i).2.le]
  rw [← hscale]
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hb' : (Ideal.Quotient.mk (dynamicUnipotentIdeal k A c) a) =
      Ideal.Quotient.mk _ (dynCoeff k c (n : ℤ) a) := by
    rw [← uniGrade_mk]; exact ((mem_uniGradeSubmodule_iff c).1 hb).symm
  rw [hb', prodComorph_mk]
  have h1 := AlgHom.congr_fun
    (prodPt_comp_conjAlgEquiv I hred hT αs (fun i => (h i).1) _ hk) (dynCoeff k c n a)
  rw [AlgHom.comp_apply, AlgHom.comp_apply] at h1
  rw [← h1]
  change (prodPt I hred hT αs fun i => (h i).1).ofConv
      (conjAlgEquiv (cocharEval (k := k) c lam) (dynCoeff k c n a)) = _
  rw [conjAlgEquiv_cocharEval_dynCoeff, map_smul, zpow_natCast]

end Product


end GroupScheme

end AlgebraicGeometry
