import AlgGroups.Structure.RootSubgroups.ProductIso
import AlgGroups.Structure.Reflections

/-!
# The qualitative Chevalley commutator formula (S3)

Let `G` be a connected reductive group over an algebraically closed field `k`, `T` a maximal
torus and `α, β` roots with `β ≠ ±α`. Choose a cocharacter `λ` through `T` with `⟨α, λ⟩ > 0`,
`⟨β, λ⟩ > 0`, and list the roots `α_1, …, α_N` positive on `λ`. Then

  `[x_α(a), x_β(b)] = ∏_i x_{α_i}(f_i(a, b))`

for polynomials `f_i ∈ k[a, b]`, every monomial `a^i b^j` of `f_i` having `i, j > 0` and
`i α + j β = α_i`.

Proof: the generic commutator `[x_α(X_0), x_β(X_1)]` is a `k[X_0, X_1]`-point of `U_G(λ)`, so it
has unique coordinates `f_i` (S2, `prodComorph_bijective`). Conjugation by `t ∈ T(k)` scales
`X_0, X_1` by `α(t), β(t)` and the `i`-th coordinate by `α_i(t)`; uniqueness gives
`f_i(α(t) X_0, β(t) X_1) = α_i(t) f_i`, which on cocharacters gives the weight equation.
Setting `X_1 = 0` (resp. `X_0 = 0`) gives the commutator `1`, so `f_i(X_0, 0) = 0 = f_i(0, X_1)`.

## Main results

* `exists_cochar_pos_pos` (S3.a), `exists_posRootFamily`.
* `commutator_rootPt_of_family`, `commutator_rootPt` (S3.b–d (i)).
* `commutator_rootPt_mem_closure`, `commutator_rootPt_eq_one` (S3.d (ii)).
-/

universe u

open CategoryTheory AlgebraicGeometry
open scoped MonObj

namespace AlgebraicGeometry

namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

section PolyAux

open MvPolynomial

omit [IsAlgClosed k] in
/-- `X_0 ↦ X_0, X_1 ↦ 0` keeps exactly the monomials free of `X_1`. -/
lemma coeff_aeval_X_zero (p : MvPolynomial (Fin 2) k) (d : Fin 2 →₀ ℕ) (hd : d 1 = 0) :
    (aeval ![(X 0 : MvPolynomial (Fin 2) k), 0] p).coeff d = p.coeff d := by
  have h := coeff_aeval_scale (0 : k) ![0, 1] p d
  have hf : (fun i => (0 : k) ^ (![0, 1] : Fin 2 → ℕ) i • (X i : MvPolynomial (Fin 2) k)) =
      ![X 0, 0] := by
    funext j; fin_cases j <;> simp
  rw [hf] at h
  rw [h, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  simp [hd]

omit [IsAlgClosed k] in
/-- `X_0 ↦ 0, X_1 ↦ X_1` keeps exactly the monomials free of `X_0`. -/
lemma coeff_aeval_zero_X (p : MvPolynomial (Fin 2) k) (d : Fin 2 →₀ ℕ) (hd : d 0 = 0) :
    (aeval ![0, (X 1 : MvPolynomial (Fin 2) k)] p).coeff d = p.coeff d := by
  have h := coeff_aeval_scale (0 : k) ![1, 0] p d
  have hf : (fun i => (0 : k) ^ (![1, 0] : Fin 2 → ℕ) i • (X i : MvPolynomial (Fin 2) k)) =
      ![0, X 1] := by
    funext j; fin_cases j <;> simp
  rw [hf] at h
  rw [h, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  simp [hd]

/-- A polynomial in two variables with `p(lam^{w_0} X_0, lam^{w_1} X_1) = lam^n p` for all `lam`
has only monomials `X_0^{d_0} X_1^{d_1}` with `d_0 w_0 + d_1 w_1 = n`. -/
lemma weight_eq_of_aeval_scale (w₀ w₁ n : ℕ) (p : MvPolynomial (Fin 2) k)
    (h : ∀ lam : kˣ, aeval ![(lam : k) ^ w₀ • (X 0 : MvPolynomial (Fin 2) k),
      (lam : k) ^ w₁ • X 1] p = (lam : k) ^ n • p)
    {d : Fin 2 →₀ ℕ} (hd : d ∈ p.support) : d 0 * w₀ + d 1 * w₁ = n := by
  have hw := mem_weightedHomogeneousSubmodule_of_aeval_scale ![w₀, w₁] n p fun lam => by
    convert h lam using 3
    funext j; fin_cases j <;> rfl
  rw [mem_weightedHomogeneousSubmodule] at hw
  have := hw (mem_support_iff.1 hd)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at this
  simpa using this

end PolyAux

section Commutator

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k]

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] [I.IsHopfIdeal k] in
lemma convPost_ofId {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
    (ψ : R →ₐ[k] R') (t : WithConv (A →ₐ[k] k)) :
    convPost k A ψ (convPost k A (Algebra.ofId k R) t) = convPost k A (Algebra.ofId k R') t := by
  have h : ψ.comp (Algebra.ofId k R) = Algebra.ofId k R' := Subsingleton.elim _ _
  rw [convPost_comp, h]

lemma rootPtGen_zero (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
    {R : Type u} [CommRing R] [Algebra k R] :
    rootPtGen I hred hT hα (0 : R) = 1 := by
  have h1 : rootPtGen I hred hT hα (0 : k) = 1 := by
    have h := convPost_rootPtGen_eq_one I hred hT hα (AlgHom.id k k) (0 : k) rfl
    rwa [convPost_rootPtGen, AlgHom.id_apply] at h
  rw [← map_zero (Algebra.ofId k R), ← convPost_rootPtGen, h1, map_one]

/-- The generic commutator `[x_α(x), x_β(y)] = x_α(x) x_β(y) x_α(x)⁻¹ x_β(y)⁻¹ ∈ G(R)`. -/
noncomputable def commPt (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α β : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
    (hβ : β ∈ rootSet I hT.isTorus) {R : Type u} [CommRing R] [Algebra k R] (x y : R) :
    WithConv (A →ₐ[k] R) :=
  rootPtGen I hred hT hα x * rootPtGen I hred hT hβ y * (rootPtGen I hred hT hα x)⁻¹ *
    (rootPtGen I hred hT hβ y)⁻¹

section CommPt

variable (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α β : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
    (hβ : β ∈ rootSet I hT.isTorus)

lemma convPost_commPt {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
    (ψ : R →ₐ[k] R') (x y : R) :
    convPost k A ψ (commPt I hred hT hα hβ x y) = commPt I hred hT hα hβ (ψ x) (ψ y) := by
  simp only [commPt, map_mul, map_inv, convPost_rootPtGen]

lemma commPt_zero_right {R : Type u} [CommRing R] [Algebra k R] (x : R) :
    commPt I hred hT hα hβ x 0 = 1 := by
  simp [commPt, rootPtGen_zero]

lemma commPt_zero_left {R : Type u} [CommRing R] [Algebra k R] (y : R) :
    commPt I hred hT hα hβ 0 y = 1 := by
  simp [commPt, rootPtGen_zero]

lemma torusConv_mul_commPt_mul_inv (t : WithConv (A →ₐ[k] k)) (ht : ∀ a ∈ I, t.ofConv a = 0)
    {R : Type u} [CommRing R] [Algebra k R] (x y : R) :
    convPost k A (Algebra.ofId k R) t * commPt I hred hT hα hβ x y *
        (convPost k A (Algebra.ofId k R) t)⁻¹ =
      commPt I hred hT hα hβ (torusPtChar I t ht (Multiplicative.ofAdd α) • x)
        (torusPtChar I t ht (Multiplicative.ofAdd β) • y) := by
  rw [← MulAut.conj_apply]
  simp only [commPt, map_mul, map_inv, MulAut.conj_apply]
  rw [torusConv_mul_rootPtGen_mul_inv I hred hT hα t ht x,
    torusConv_mul_rootPtGen_mul_inv I hred hT hβ t ht y]

lemma killsIdeal_commPt (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hc : CocharFactorsThrough I c) (hcα : 0 < cocharLatticeOf I c hc α)
    (hcβ : 0 < cocharLatticeOf I c hc β) {R : Type u} [CommRing R] [Algebra k R] (x y : R) :
    KillsIdeal k A (dynamicUnipotentIdeal k A c) (commPt I hred hT hα hβ x y) := by
  rw [← mem_killsSubgroupGen_iff]
  have hm : ∀ {γ : CharLattice k I} (hγ : γ ∈ rootSet I hT.isTorus),
      0 < cocharLatticeOf I c hc γ → ∀ z : R,
        rootPtGen I hred hT hγ z ∈ killsSubgroupGen (dynamicUnipotentIdeal k A c) R :=
    fun hγ hpos z => (mem_killsSubgroupGen_iff _ _).2 fun a ha =>
      killsIdeal_rootPtGen I hred hT hγ z a
        (dynamicUnipotentIdeal_le_rootSubgroupIdeal I hred hT hγ c hc hpos ha)
  exact mul_mem (mul_mem (mul_mem (hm hα hcα x) (hm hβ hcβ y)) (inv_mem (hm hα hcα x)))
    (inv_mem (hm hβ hcβ y))

end CommPt

section Family

variable (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)
    {N : ℕ} (αs : Fin N → CharLattice k I) (h : IsPosRootFamily hT c hc αs)
    (hinj : Function.Injective αs)
    (hall : ∀ β ∈ rootSet I hT.isTorus, 0 < cocharLatticeOf I c hc β → ∃ i, αs i = β)

include hinj hall in
/-- **Uniqueness of coordinates (`R`-points).** -/
theorem convPost_prodPt_inj {R : Type u} [CommRing R] [Algebra k R]
    (ψ₁ ψ₂ : MvPolynomial (Fin N) k →ₐ[k] R)
    (heq : convPost k A ψ₁ (prodPt I hred hT αs fun i => (h i).1) =
      convPost k A ψ₂ (prodPt I hred hT αs fun i => (h i).1)) : ψ₁ = ψ₂ := by
  apply MvPolynomial.algHom_ext
  intro i
  obtain ⟨y, hy⟩ := (prodComorph_bijective I hred hT c hc αs h hinj hall).2 (MvPolynomial.X i)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [prodComorph_mk] at hy
  have h1 := congrArg (fun v : WithConv (A →ₐ[k] R) => v.ofConv a) heq
  simp only [convPost_ofConv_apply, hy] at h1
  exact h1

include hinj hall in
/-- **Existence of coordinates (`R`-points).** Every `R`-point of `U_G(λ)` is
`x_{α_1}(r_1) ⋯ x_{α_N}(r_N)`. -/
theorem exists_convPost_prodPt_eq {R : Type u} [CommRing R] [Algebra k R]
    (g : WithConv (A →ₐ[k] R)) (hg : KillsIdeal k A (dynamicUnipotentIdeal k A c) g) :
    ∃ ψ : MvPolynomial (Fin N) k →ₐ[k] R,
      convPost k A ψ (prodPt I hred hT αs fun i => (h i).1) = g := by
  let e := AlgEquiv.ofBijective _ (prodComorph_bijective I hred hT c hc αs h hinj hall)
  refine ⟨(Ideal.Quotient.liftₐ _ g.ofConv hg).comp (e.symm : _ →ₐ[k] _), ?_⟩
  apply WithConv.ofConv_injective
  ext a
  rw [convPost_ofConv_apply, AlgHom.comp_apply]
  change Ideal.Quotient.liftₐ _ g.ofConv hg (e.symm (e (Ideal.Quotient.mk _ a))) = g.ofConv a
  rw [AlgEquiv.symm_apply_apply]
  rfl

lemma torusConv_mul_prodPt_mul_inv (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {N : ℕ} (αs : Fin N → CharLattice k I)
    (hαs : ∀ i, αs i ∈ rootSet I hT.isTorus)
    (t : WithConv (A →ₐ[k] k)) (ht : ∀ a ∈ I, t.ofConv a = 0) :
    convPost k A (Algebra.ofId k _) t * prodPt I hred hT αs hαs *
        (convPost k A (Algebra.ofId k _) t)⁻¹ =
      convPost k A (torusScale I t ht αs) (prodPt I hred hT αs hαs) := by
  apply WithConv.ofConv_injective
  rw [← comp_conjAlgEquiv_of_algebra, prodPt_comp_conjAlgEquiv]
  ext a
  rw [AlgHom.comp_apply, convPost_ofConv_apply]

end Family

/-- Any finitely many characters on which a cocharacter `λ` is positive: a character `χ` with
`⟨χ, λ'⟩ = 0` for every `λ'` positive on them is `0`. -/
theorem eq_zero_of_forall_cochar_pos (hT : IsMaxTorusIdeal k A I) (χ : CharLattice k I)
    (S : Finset (CharLattice k I))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)
    (hpos : ∀ γ ∈ S, 0 < cocharLatticeOf I c hc γ)
    (H : ∀ (c' : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc' : CocharFactorsThrough I c'),
      (∀ γ ∈ S, 0 < cocharLatticeOf I c' hc' γ) → cocharLatticeOf I c' hc' χ = 0) :
    χ = 0 := by
  by_contra hχ
  obtain ⟨y, hy⟩ := exists_cocharLattice_apply_ne_zero I hT.isTorus hχ
  set y₀ := cocharLatticeOf I c hc
  have h0 : y₀ χ = 0 := H c hc hpos
  set M : ℕ := ∑ γ ∈ S, (y γ).natAbs
  obtain ⟨c', hc', hc'eq⟩ := exists_cocharLatticeOf_eq I hT.isTorus ((M + 1) • y₀ + y)
  have h1 := H c' hc' fun γ hγ => by
    rw [hc'eq, AddMonoidHom.add_apply, AddMonoidHom.smul_apply, nsmul_eq_mul]
    have hle : (y γ).natAbs ≤ M := Finset.single_le_sum (f := fun γ => (y γ).natAbs)
      (fun _ _ => Nat.zero_le _) hγ
    have hy0 : 1 ≤ y₀ γ := hpos γ hγ
    have habs : -((y γ).natAbs : ℤ) ≤ y γ := by
      rw [Int.natCast_natAbs]; exact neg_abs_le _
    have hM : ((y γ).natAbs : ℤ) ≤ M := by exact_mod_cast hle
    push_cast
    nlinarith
  rw [hc'eq, AddMonoidHom.add_apply, AddMonoidHom.smul_apply, h0, smul_zero, zero_add] at h1
  exact hy h1

/-- **S3.a.** For roots `α, β` with `β ≠ ±α` there is a cocharacter through `T` positive on both. -/
theorem exists_cochar_pos_pos (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) [IsDomain (A ⧸ I)] {α β : CharLattice k I}
    (hα : α ∈ rootSet I hT.isTorus)
    (hβ : β ∈ rootSet I hT.isTorus) (hne : β ≠ α) (hne' : β ≠ -α) :
    ∃ (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c),
      0 < cocharLatticeOf I c hc α ∧ 0 < cocharLatticeOf I c hc β := by
  obtain ⟨y₁, hy₁α, hy₁β⟩ := exists_cocharLattice_eq_zero_forall_ne_zero I hT.isTorus α {β}
    fun β' hβ' m n hm hmn => by
      rw [Finset.mem_singleton] at hβ'
      subst hβ'
      rcases eq_or_eq_neg_of_mem_rootSet_of_zsmul_eq' I hred hT hα hβ hm hmn with h | h
      · exact hne h
      · exact hne' h
  obtain ⟨y₂, hy₂β, hy₂α⟩ := exists_cocharLattice_eq_zero_forall_ne_zero I hT.isTorus β {α}
    fun α' hα' m n hm hmn => by
      rw [Finset.mem_singleton] at hα'
      subst hα'
      rcases eq_or_eq_neg_of_mem_rootSet_of_zsmul_eq' I hred hT hβ hα hm hmn with h | h
      · exact hne h.symm
      · exact hne' (by rw [h, neg_neg])
  have h1 := hy₁β β (Finset.mem_singleton_self _)
  have h2 := hy₂α α (Finset.mem_singleton_self _)
  obtain ⟨c, hc, hceq⟩ := exists_cocharLatticeOf_eq I hT.isTorus ((y₂ α) • y₂ + (y₁ β) • y₁)
  refine ⟨c, hc, ?_, ?_⟩
  · rw [hceq, AddMonoidHom.add_apply, AddMonoidHom.smul_apply, AddMonoidHom.smul_apply, hy₁α,
      smul_zero, add_zero, smul_eq_mul]
    exact mul_self_pos.2 h2
  · rw [hceq, AddMonoidHom.add_apply, AddMonoidHom.smul_apply, AddMonoidHom.smul_apply, hy₂β,
      smul_zero, zero_add, smul_eq_mul]
    exact mul_self_pos.2 h1

/-- The roots positive on a cocharacter `λ` through `T`, listed once each. -/
theorem exists_posRootFamily (hT : IsMaxTorusIdeal k A I)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c) :
    ∃ (N : ℕ) (αs : Fin N → CharLattice k I) (_ : IsPosRootFamily hT c hc αs),
      Function.Injective αs ∧
      ∀ β ∈ rootSet I hT.isTorus, 0 < cocharLatticeOf I c hc β → ∃ i, αs i = β := by
  classical
  set S := (finite_rootSet I hT.isTorus).toFinset.filter fun γ => 0 < cocharLatticeOf I c hc γ
  refine ⟨S.card, fun i => (S.equivFin.symm i : CharLattice k I), fun i => ?_,
    Subtype.val_injective.comp S.equivFin.symm.injective, fun β hβ hpos => ?_⟩
  · have hm := (S.equivFin.symm i).2
    rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hm
    exact hm
  · have hm : β ∈ S := by
      rw [Finset.mem_filter, Set.Finite.mem_toFinset]; exact ⟨hβ, hpos⟩
    exact ⟨S.equivFin ⟨β, hm⟩, by simp⟩

/-- **S3.b–d (i), for a given listing of the positive roots.** With `λ` through `T` positive on
the roots `α, β`, and `α_1, …, α_N` the roots positive on `λ` listed once each, there are
`f_i ∈ k[X_0, X_1]` with `[x_α(a), x_β(b)] = ∏_i x_{α_i}(f_i(a, b))` for all `a, b ∈ k`, every
monomial `X_0^{d_0} X_1^{d_1}` of `f_i` having `d_0, d_1 > 0` and `d_0 α + d_1 β = α_i`. -/
theorem commutator_rootPt_of_family (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α β : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
    (hβ : β ∈ rootSet I hT.isTorus)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)
    (hcα : 0 < cocharLatticeOf I c hc α) (hcβ : 0 < cocharLatticeOf I c hc β)
    {N : ℕ} (αs : Fin N → CharLattice k I) (h : IsPosRootFamily hT c hc αs)
    (hinj : Function.Injective αs)
    (hall : ∀ β ∈ rootSet I hT.isTorus, 0 < cocharLatticeOf I c hc β → ∃ i, αs i = β) :
    ∃ f : Fin N → MvPolynomial (Fin 2) k,
      (∀ a b : k, rootPt I hred hT hα a * rootPt I hred hT hβ b * (rootPt I hred hT hα a)⁻¹ *
          (rootPt I hred hT hβ b)⁻¹ =
        (List.ofFn fun i => rootPt I hred hT (h i).1 (MvPolynomial.eval ![a, b] (f i))).prod) ∧
      ∀ i, ∀ d ∈ (f i).support,
        0 < d 0 ∧ 0 < d 1 ∧ ((d 0 : ℕ) : ℤ) • α + ((d 1 : ℕ) : ℤ) • β = αs i := by
  classical
  set R2 := MvPolynomial (Fin 2) k
  set P := prodPt I hred hT αs fun i => (h i).1
  set X0 : R2 := MvPolynomial.X 0
  set X1 : R2 := MvPolynomial.X 1
  obtain ⟨ψ, hψ⟩ := exists_convPost_prodPt_eq I hred hT c hc αs h hinj hall
    (commPt I hred hT hα hβ X0 X1) (killsIdeal_commPt I hred hT hα hβ c hc hcα hcβ X0 X1)
  set f : Fin N → R2 := fun i => ψ (MvPolynomial.X i) with hf
  have hψf : ψ = MvPolynomial.aeval f :=
    MvPolynomial.algHom_ext fun i => by rw [MvPolynomial.aeval_X]
  -- specialisation of the generic formula
  have hspec : ∀ {S : Type u} [CommRing S] [Algebra k S] (x y : S),
      commPt I hred hT hα hβ x y =
        convPost k A (MvPolynomial.aeval fun i => MvPolynomial.aeval ![x, y] (f i)) P := by
    intro S _ _ x y
    have e1 : commPt I hred hT hα hβ x y = convPost k A (MvPolynomial.aeval ![x, y])
        (commPt I hred hT hα hβ X0 X1) := by
      rw [convPost_commPt]; simp [X0, X1]
    have e2 : (MvPolynomial.aeval ![x, y]).comp ψ =
        MvPolynomial.aeval fun i => MvPolynomial.aeval ![x, y] (f i) :=
      MvPolynomial.algHom_ext fun i => by
        rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
    rw [e1, ← hψ, convPost_comp, e2]
  -- vanishing on the axes
  have hzero1 : ∀ i, MvPolynomial.aeval ![X0, 0] (f i) = 0 := by
    have e := hspec X0 (0 : R2)
    rw [commPt_zero_right] at e
    have e0 : (1 : WithConv (A →ₐ[k] R2)) = convPost k A (MvPolynomial.aeval fun _ => 0) P := by
      simp only [P, GroupScheme.prodPt, map_list_prod, List.map_ofFn, Function.comp_def,
        convPost_rootPtGen, MvPolynomial.aeval_X, rootPtGen_zero, List.prod_ofFn,
        Finset.prod_const_one]
      rw [List.ofFn_const, List.prod_replicate, one_pow]
    have := convPost_prodPt_inj I hred hT c hc αs h hinj hall _ _ (e.symm.trans e0)
    intro i
    simpa using congrArg (fun φ => φ (MvPolynomial.X i)) this
  have hzero0 : ∀ i, MvPolynomial.aeval ![0, X1] (f i) = 0 := by
    have e := hspec (0 : R2) X1
    rw [commPt_zero_left] at e
    have e0 : (1 : WithConv (A →ₐ[k] R2)) = convPost k A (MvPolynomial.aeval fun _ => 0) P := by
      simp only [P, GroupScheme.prodPt, map_list_prod, List.map_ofFn, Function.comp_def,
        convPost_rootPtGen, MvPolynomial.aeval_X, rootPtGen_zero, List.prod_ofFn,
        Finset.prod_const_one]
      rw [List.ofFn_const, List.prod_replicate, one_pow]
    have := convPost_prodPt_inj I hred hT c hc αs h hinj hall _ _ (e.symm.trans e0)
    intro i
    simpa using congrArg (fun φ => φ (MvPolynomial.X i)) this
  -- torus equivariance
  have hequiv : ∀ (t : WithConv (A →ₐ[k] k)) (ht : ∀ a ∈ I, t.ofConv a = 0) (i : Fin N),
      MvPolynomial.aeval ![torusPtChar I t ht (Multiplicative.ofAdd α) • X0,
        torusPtChar I t ht (Multiplicative.ofAdd β) • X1] (f i) =
      torusPtChar I t ht (Multiplicative.ofAdd (αs i)) • f i := by
    intro t ht
    have e1 := torusConv_mul_commPt_mul_inv I hred hT hα hβ t ht X0 X1
    have e2 : commPt I hred hT hα hβ (torusPtChar I t ht (Multiplicative.ofAdd α) • X0)
        (torusPtChar I t ht (Multiplicative.ofAdd β) • X1) =
        convPost k A ((MvPolynomial.aeval ![torusPtChar I t ht (Multiplicative.ofAdd α) • X0,
          torusPtChar I t ht (Multiplicative.ofAdd β) • X1]).comp ψ) P := by
      rw [← convPost_comp, hψ, convPost_commPt]
      simp [X0, X1]
    have e3 : convPost k A (Algebra.ofId k R2) t * commPt I hred hT hα hβ X0 X1 *
        (convPost k A (Algebra.ofId k R2) t)⁻¹ =
        convPost k A (ψ.comp (torusScale I t ht αs)) P := by
      have e3' : convPost k A ψ (convPost k A (Algebra.ofId k _) t * P *
          (convPost k A (Algebra.ofId k _) t)⁻¹) =
          convPost k A (Algebra.ofId k R2) t * convPost k A ψ P *
            (convPost k A (Algebra.ofId k R2) t)⁻¹ := by
        rw [map_mul, map_mul, map_inv, convPost_ofId]
      rw [← hψ, ← e3', torusConv_mul_prodPt_mul_inv, convPost_comp]
    rw [e1, e2] at e3
    have := convPost_prodPt_inj I hred hT c hc αs h hinj hall _ _ e3
    intro i
    have h1 := congrArg (fun φ => φ (MvPolynomial.X i)) this
    simp only [AlgHom.comp_apply, torusScale, MvPolynomial.aeval_X, map_smul] at h1
    exact h1
  refine ⟨f, fun a b => ?_, fun i d hd => ?_⟩
  · rw [list_prod_rootPt_eq_convPost]
    simp only [← rootPtGen_eq_rootPt]
    rw [show rootPtGen I hred hT hα a * rootPtGen I hred hT hβ b * (rootPtGen I hred hT hα a)⁻¹ *
        (rootPtGen I hred hT hβ b)⁻¹ = commPt I hred hT hα hβ a b from rfl, hspec]
    congr 2
  · have hd' := MvPolynomial.mem_support_iff.1 hd
    refine ⟨Nat.pos_of_ne_zero fun h0 => hd' ?_, Nat.pos_of_ne_zero fun h1 => hd' ?_, ?_⟩
    · rw [← coeff_aeval_zero_X (f i) d h0, hzero0]; rfl
    · rw [← coeff_aeval_X_zero (f i) d h1, hzero1]; rfl
    -- weight equation
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_cochar_pos I hT _ {α, β, αs i} c hc ?_ ?_
    · intro γ hγ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hγ
      rcases hγ with rfl | rfl | rfl
      · exact hcα
      · exact hcβ
      · exact (h i).2
    · intro c' hc' hpos'
      have p1 := hpos' α (by simp)
      have p2 := hpos' β (by simp)
      have p3 := hpos' (αs i) (by simp)
      have hw := weight_eq_of_aeval_scale (cocharLatticeOf I c' hc' α).toNat
        (cocharLatticeOf I c' hc' β).toNat (cocharLatticeOf I c' hc' (αs i)).toNat (f i)
        (fun lam => by
          have e := hequiv _ (cocharEval_kills I c' hc' lam) i
          rw [torusPtChar_cocharEval, torusPtChar_cocharEval, torusPtChar_cocharEval] at e
          rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg p1.le,
            Int.toNat_of_nonneg p2.le, Int.toNat_of_nonneg p3.le]
          exact e) hd
      have hw' := congrArg (fun n : ℕ => (n : ℤ)) hw
      push_cast at hw'
      rw [Int.toNat_of_nonneg p1.le, Int.toNat_of_nonneg p2.le, Int.toNat_of_nonneg p3.le] at hw'
      rw [map_sub, map_add, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul]
      linarith

/-- **S3 (qualitative Chevalley commutator formula).** For roots `α, β` with `β ≠ ±α` there are
a cocharacter `λ` through `T` positive on `α, β`, a listing `α_1, …, α_N` of the roots positive
on `λ`, and `f_i ∈ k[X_0, X_1]` with `[x_α(a), x_β(b)] = ∏_i x_{α_i}(f_i(a, b))`, every monomial
`X_0^{d_0} X_1^{d_1}` of `f_i` having `d_0, d_1 > 0` and `d_0 α + d_1 β = α_i`. -/
theorem commutator_rootPt (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) [IsDomain (A ⧸ I)] {α β : CharLattice k I}
    (hα : α ∈ rootSet I hT.isTorus)
    (hβ : β ∈ rootSet I hT.isTorus) (hne : β ≠ α) (hne' : β ≠ -α) :
    ∃ (N : ℕ) (αs : Fin N → CharLattice k I) (hαs : ∀ i, αs i ∈ rootSet I hT.isTorus),
      Function.Injective αs ∧
      ∃ f : Fin N → MvPolynomial (Fin 2) k,
        (∀ a b : k, rootPt I hred hT hα a * rootPt I hred hT hβ b * (rootPt I hred hT hα a)⁻¹ *
            (rootPt I hred hT hβ b)⁻¹ =
          (List.ofFn fun i => rootPt I hred hT (hαs i) (MvPolynomial.eval ![a, b] (f i))).prod) ∧
        ∀ i, ∀ d ∈ (f i).support,
          0 < d 0 ∧ 0 < d 1 ∧ ((d 0 : ℕ) : ℤ) • α + ((d 1 : ℕ) : ℤ) • β = αs i := by
  obtain ⟨c, hc, hcα, hcβ⟩ := exists_cochar_pos_pos I hred hT hα hβ hne hne'
  obtain ⟨N, αs, h, hinj, hall⟩ := exists_posRootFamily I hT c hc
  obtain ⟨f, hf1, hf2⟩ :=
    commutator_rootPt_of_family I hred hT hα hβ c hc hcα hcβ αs h hinj hall
  exact ⟨N, αs, fun i => (h i).1, hinj, f, hf1, hf2⟩

/-- **S3.d (ii).** For roots `β ≠ ±α`, `[x_α(a), x_β(b)]` lies in the subgroup of `G(k)`
generated by the `x_γ(c)` with `γ = i α + j β` a root, `i, j > 0`. -/
theorem commutator_rootPt_mem_closure (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) [IsDomain (A ⧸ I)] {α β : CharLattice k I}
    (hα : α ∈ rootSet I hT.isTorus)
    (hβ : β ∈ rootSet I hT.isTorus) (hne : β ≠ α) (hne' : β ≠ -α) (a b : k) :
    rootPt I hred hT hα a * rootPt I hred hT hβ b * (rootPt I hred hT hα a)⁻¹ *
        (rootPt I hred hT hβ b)⁻¹ ∈
      Subgroup.closure {g | ∃ (γ : CharLattice k I) (hγ : γ ∈ rootSet I hT.isTorus) (i j : ℕ),
        0 < i ∧ 0 < j ∧ (i : ℤ) • α + (j : ℤ) • β = γ ∧ ∃ x : k, g = rootPt I hred hT hγ x} := by
  obtain ⟨N, αs, hαs, -, f, hf1, hf2⟩ := commutator_rootPt I hred hT hα hβ hne hne'
  rw [hf1]
  refine Subgroup.list_prod_mem (K := Subgroup.closure _) fun g hg => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hg
  by_cases hfi : f i = 0
  · simp only [hfi, map_zero]
    rw [← rootPtGen_eq_rootPt, rootPtGen_zero]
    exact Subgroup.one_mem _
  · obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hfi
    obtain ⟨h0, h1, hw⟩ := hf2 i d (MvPolynomial.mem_support_iff.2 hd)
    exact Subgroup.subset_closure ⟨αs i, hαs i, d 0, d 1, h0, h1, hw, _, rfl⟩

/-- **S3.d (ii), special case.** If no `i α + j β` (`i, j > 0`) is a root, then `x_α(a)` and
`x_β(b)` commute. -/
theorem commutator_rootPt_eq_one (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) [IsDomain (A ⧸ I)] {α β : CharLattice k I}
    (hα : α ∈ rootSet I hT.isTorus)
    (hβ : β ∈ rootSet I hT.isTorus) (hne : β ≠ α) (hne' : β ≠ -α)
    (hno : ∀ i j : ℕ, 0 < i → 0 < j → (i : ℤ) • α + (j : ℤ) • β ∉ rootSet I hT.isTorus)
    (a b : k) :
    rootPt I hred hT hα a * rootPt I hred hT hβ b * (rootPt I hred hT hα a)⁻¹ *
        (rootPt I hred hT hβ b)⁻¹ = 1 := by
  have hm := commutator_rootPt_mem_closure I hred hT hα hβ hne hne' a b
  have hempty : {g | ∃ (γ : CharLattice k I) (hγ : γ ∈ rootSet I hT.isTorus) (i j : ℕ),
      0 < i ∧ 0 < j ∧ (i : ℤ) • α + (j : ℤ) • β = γ ∧
        ∃ x : k, g = rootPt I hred hT hγ x} = (∅ : Set (WithConv (A →ₐ[k] k))) := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨γ, hγ, i, j, hi, hj, rfl, -⟩
    exact hno i j hi hj hγ
  rwa [hempty, Subgroup.closure_empty, Subgroup.mem_bot] at hm


end Commutator

end GroupScheme

end AlgebraicGeometry
