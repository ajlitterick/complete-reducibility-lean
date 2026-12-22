import AlgGroups.Structure.Transporter.Basic
import AlgGroups.Structure.Transporter.Graded
import AlgGroups.Structure.Lie.FixedUnipotent
import AlgGroups.Structure.RootSubgroups.Polynomial
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# The multiplication map `Γ × R → Q` in coordinates

Ingredients for `Transporter/Main.lean`, stated without quotients.

## Main results

* `coeff_single_one_mul`, `eq_sum_coeff_of_leibniz`: the linear coefficients
  `p ↦ coeff Xₛ p` are the point derivations of `k[X]` at `0`, and every point derivation at
  `0` is a combination of them.
* `coeff_convMul_ofConv`: the linear coefficients of a convolution product `P * Q` of pointed
  algebra maps into `k[X]` add.
* `mem_weightedHomogeneousSubmodule_of_aeval_bijective`: an isomorphism `k[X] ≅ B` onto a graded
  algebra sending `Xₛ` to a homogeneous element of degree `wₛ` carries `Bₙ` to
  weighted-homogeneous polynomials of degree `n`.
* `exists_unipotentChart` (**coordinates on `U_H(λ)`**): for a reduced closed subgroup
  `H = Spec (A ⧸ I)` through which `λ` factors, there is a surjection
  `P : k[U_G(λ)] → k[X₁, …, X_d]` with kernel the ideal of `U_H(λ)`, pointed, and graded for
  positive variable weights.
* `pointDerivation_eq_sum_of_chart`: in such coordinates every tangent vector to `U_H(λ)` at `1`
  is `∑ₛ D(zₛ) ∂ₛ`.
* `convMul_mem_weightedHomogeneousSubmodule`: the comorphism of the multiplication map
  `U_{H₁}(λ) × U_{H₂}(λ) → U_G(λ)` is graded.
* `lieFixed_inf_le_of_algDim_eq` (**S1**): under the dimension hypothesis,
  `(Lie Q)^J ≤ Lie Γ`, `Γ = U_{C_G(J)_red}(λ)`.
* `pointDerivationKill_transporterIdeal_le_sup` (**S2**): with a `J`-stable complement of
  `Lie R` in `Lie Q`, `Lie Z ≤ Lie Γ + Lie R`.
-/

open CategoryTheory AlgebraicGeometry WithConv MvPolynomial

universe u

namespace AlgebraicGeometry.GroupScheme

/-! ### Linear coefficients as derivations at `0` -/

section LinearCoeff

variable {k σ : Type*} [CommRing k]

private lemma coeff_single_one_eq_constantCoeff_pderiv (s : σ) (p : MvPolynomial σ k) :
    p.coeff (Finsupp.single s 1) = constantCoeff (pderiv s p) := by
  rw [constantCoeff_eq, coeff_pderiv, zero_add]
  simp

/-- `p ↦ coeff Xₛ p` is a derivation at `0`. -/
lemma coeff_single_one_mul (s : σ) (p q : MvPolynomial σ k) :
    (p * q).coeff (Finsupp.single s 1) =
      constantCoeff p * q.coeff (Finsupp.single s 1) +
        p.coeff (Finsupp.single s 1) * constantCoeff q := by
  simp only [coeff_single_one_eq_constantCoeff_pderiv, Derivation.leibniz, smul_eq_mul, map_add,
    map_mul]
  ring

/-- Every derivation at `0` of `k[X]` is `∑ₛ δ(Xₛ) ∂ₛ`. -/
lemma eq_sum_coeff_of_leibniz [Fintype σ] (δ : MvPolynomial σ k →ₗ[k] k)
    (hδ : ∀ p q, δ (p * q) = constantCoeff p * δ q + δ p * constantCoeff q)
    (p : MvPolynomial σ k) :
    δ p = ∑ s, δ (X s) * p.coeff (Finsupp.single s 1) := by
  classical
  have h1 : δ 1 = 0 := by
    have := hδ 1 1
    simp only [mul_one, map_one, one_mul] at this
    linear_combination -this
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← mul_one (C a), ← smul_eq_C_mul, map_smul, h1, smul_zero]
    refine (Finset.sum_eq_zero fun s _ => ?_).symm
    simp [coeff_one, (Finsupp.single_ne_zero.2 one_ne_zero).symm]
  | add p q hp hq =>
    rw [map_add, hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [mul_add]
  | mul_X p t hp =>
    rw [hδ, constantCoeff_X, mul_zero, add_zero]
    simp_rw [coeff_single_one_mul, constantCoeff_X, mul_zero, add_zero, coeff_X,
      Finsupp.single_left_inj one_ne_zero]
    simp [mul_comm]

end LinearCoeff

/-! ### Derivations of convolution products -/

section ConvDeriv

variable {k B : Type u} {T : Type*} [Field k] [CommRing B] [HopfAlgebra k B] [CommRing T]
  [Algebra k T]

/-- Let `δ : T → k` be a derivation at the point `ψ : T → k`, and let `P, Q : B → T` be algebra
maps with `ψ ∘ P = ψ ∘ Q = ε`. Then `δ ∘ (P * Q) = δ ∘ P + δ ∘ Q`. -/
lemma derivation_convMul_apply (ψ : T →ₐ[k] k) (δ : T →ₗ[k] k)
    (hδ : ∀ x y, δ (x * y) = ψ x * δ y + δ x * ψ y) (P Q : B →ₐ[k] T)
    (hP : ∀ b, ψ (P b) = Coalgebra.counit (R := k) b)
    (hQ : ∀ b, ψ (Q b) = Coalgebra.counit (R := k) b) (b : B) :
    δ ((toConv P * toConv Q).ofConv b) = δ (P b) + δ (Q b) := by
  classical
  let 𝓡 := Coalgebra.Repr.arbitrary k b
  have h1 : (toConv P * toConv Q).ofConv b = ∑ i ∈ 𝓡.index, P (𝓡.left i) * Q (𝓡.right i) := by
    have := Coalgebra.Repr.convMul_apply 𝓡 (toConv P.toLinearMap) (toConv Q.toLinearMap)
    rw [← AlgHom.toLinearMap_convMul] at this
    exact this
  have hl : ∑ i ∈ 𝓡.index, Coalgebra.counit (R := k) (𝓡.left i) • 𝓡.right i = b :=
    Coalgebra.sum_counit_smul 𝓡
  have hr : ∑ i ∈ 𝓡.index, Coalgebra.counit (R := k) (𝓡.right i) • 𝓡.left i = b := by
    have := congrArg (TensorProduct.rid k B) (Coalgebra.sum_tmul_counit_eq 𝓡)
    rw [map_sum] at this
    simpa only [TensorProduct.rid_tmul, one_smul] using this
  have eP : δ (P b) =
      ∑ i ∈ 𝓡.index, δ (P (𝓡.left i)) * Coalgebra.counit (R := k) (𝓡.right i) := by
    calc δ (P b) =
        δ (P (∑ i ∈ 𝓡.index, Coalgebra.counit (R := k) (𝓡.right i) • 𝓡.left i)) := by
          rw [hr]
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  have eQ : δ (Q b) =
      ∑ i ∈ 𝓡.index, Coalgebra.counit (R := k) (𝓡.left i) * δ (Q (𝓡.right i)) := by
    calc δ (Q b) =
        δ (Q (∑ i ∈ 𝓡.index, Coalgebra.counit (R := k) (𝓡.left i) • 𝓡.right i)) := by
          rw [hl]
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]
  rw [h1, map_sum, eP, eQ, add_comm]
  simp only [hδ, hP, hQ, Finset.sum_add_distrib]

/-- The linear coefficients of a convolution product of pointed maps into `k[X]` add. -/
lemma coeff_convMul_ofConv {σ : Type*} (P Q : B →ₐ[k] MvPolynomial σ k)
    (hP : ∀ b, constantCoeff (P b) = Coalgebra.counit (R := k) b)
    (hQ : ∀ b, constantCoeff (Q b) = Coalgebra.counit (R := k) b) (s : σ) (b : B) :
    ((toConv P * toConv Q).ofConv b).coeff (Finsupp.single s 1) =
      (P b).coeff (Finsupp.single s 1) + (Q b).coeff (Finsupp.single s 1) :=
  derivation_convMul_apply (MvPolynomial.aeval (0 : σ → k))
    (MvPolynomial.lcoeff k (Finsupp.single s 1))
    (fun x y => by
      rw [aeval_zero, aeval_zero]
      exact coeff_single_one_mul s x y)
    P Q (fun b => by rw [aeval_zero, Algebra.algebraMap_self, RingHom.id_apply]; exact hP b)
    (fun b => by rw [aeval_zero, Algebra.algebraMap_self, RingHom.id_apply]; exact hQ b) b

end ConvDeriv

/-! ### Graded polynomial isomorphisms -/

section GradedPoly

variable {k B σ : Type*} [CommRing k] [CommRing B] [Algebra k B]
  (𝒜 : ℕ → Submodule k B) [GradedAlgebra 𝒜] (w : σ → ℕ) {x : σ → B}

private lemma aeval_monomial_mem_graded (hx : ∀ s, x s ∈ 𝒜 (w s)) (d : σ →₀ ℕ) (a : k) :
    aeval x (monomial d a) ∈ 𝒜 (Finsupp.weight w d) := by
  rw [aeval_monomial, ← Algebra.smul_def, Finsupp.weight_apply]
  exact Submodule.smul_mem _ _
    (SetLike.prod_pow_mem_graded 𝒜 w x d fun s _ => hx s)

/-- The graded projections of `aeval x p` are the images of the weighted-homogeneous components. -/
private lemma decompose_aeval (hx : ∀ s, x s ∈ 𝒜 (w s)) (n : ℕ) (p : MvPolynomial σ k) :
    (DirectSum.decompose 𝒜 (aeval x p) n : B) =
      aeval x (weightedHomogeneousComponent w n p) := by
  classical
  rw [← GradedAlgebra.proj_apply, weightedHomogeneousComponent_apply, map_sum,
    Finset.sum_filter]
  conv_lhs => rw [p.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [GradedAlgebra.proj_apply]
  split_ifs with h
  · rw [DirectSum.decompose_of_mem_same 𝒜 (h ▸ aeval_monomial_mem_graded 𝒜 w hx d _)]
  · rw [DirectSum.decompose_of_mem_ne 𝒜 (aeval_monomial_mem_graded 𝒜 w hx d _) h]

/-- If `aeval x` is injective and sends `Xₛ` into `𝒜 (wₛ)`, then a polynomial whose image is
homogeneous of degree `n` is weighted-homogeneous of degree `n`. -/
private lemma isWeightedHomogeneous_of_aeval_mem (hx : ∀ s, x s ∈ 𝒜 (w s))
    (hinj : Function.Injective (aeval (R := k) x)) {n : ℕ} {p : MvPolynomial σ k}
    (hp : aeval x p ∈ 𝒜 n) : p.IsWeightedHomogeneous w n := by
  classical
  intro d hd
  by_contra hne
  have h0 : weightedHomogeneousComponent w (Finsupp.weight w d) p = 0 := by
    refine hinj ?_
    rw [map_zero, ← decompose_aeval 𝒜 w hx, DirectSum.decompose_of_mem_ne 𝒜 hp (Ne.symm hne)]
  have := congrArg (fun q => q.coeff d) h0
  simp only [coeff_weightedHomogeneousComponent] at this
  exact hd (by simpa using this)

omit [CommRing B] [Algebra k B] in
private lemma isWeightedHomogeneous_rename {τ : Type*} (f : σ → τ) (w : τ → ℕ) {p : MvPolynomial σ k}
    {n : ℕ} (hp : p.IsWeightedHomogeneous (w ∘ f) n) :
    (rename f p).IsWeightedHomogeneous w n := by
  intro d hd
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero f p d hd
  rw [← hp hu, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (h := fun i c => c • w i) (fun _ => zero_smul _ _)
      (fun _ _ _ => add_smul _ _ _)]
  rfl

end GradedPoly

/-! ### Coordinates on `U_H(λ)` -/

section Chart

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))

local notation "I_Q" => dynamicUnipotentIdeal k A c

/-- Graded polynomial coordinates on `U_H(λ) = Spec (A ⧸ (I ⊔ I_Q))`, as a surjection from
`k[U_G(λ)] = A ⧸ I_Q` onto `k[X₁, …, X_d]` with kernel the image of `I`: pointed (`X ↦ 0` is the
identity) and graded for positive variable weights `w`. -/
structure UnipotentChart (I : Ideal A) where
  /-- The number of coordinates. -/
  d : ℕ
  /-- The `λ`-weights of the coordinates. -/
  w : Fin d → ℕ
  pos : ∀ s, 0 < w s
  /-- The coordinate map `k[U_G(λ)] → k[X₁, …, X_d]`. -/
  P : (A ⧸ I_Q) →ₐ[k] MvPolynomial (Fin d) k
  ker_iff : ∀ a, P (Ideal.Quotient.mk I_Q a) = 0 ↔ a ∈ I ⊔ I_Q
  surj : Function.Surjective P
  counit : ∀ b, constantCoeff (P b) = Coalgebra.counit (R := k) b
  graded : ∀ (n : ℕ) (b : A ⧸ I_Q), b ∈ uniGradeSubmodule c n → (P b).IsWeightedHomogeneous w n

/-- **Coordinates on `U_H(λ)`**: for a closed subgroup `H = Spec (A ⧸ I)` with `A ⧸ I` reduced and
`λ` factoring through `H`, `U_H(λ)` has graded polynomial coordinates. -/
theorem nonempty_unipotentChart [IsAlgClosed k] [Algebra.FiniteType k A] (I : Ideal A)
    [I.IsHopfIdeal k] [_root_.IsReduced (A ⧸ I)] (hc : CocharFactorsThrough I c) :
    Nonempty (UnipotentChart c I) := by
  have _ : Algebra.FiniteType k (A ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
  set c' := cocharRestrict I c hc
  set U' := dynamicUnipotentIdeal k (A ⧸ I) c'
  obtain ⟨deg, x, hdeg, hx, hbij⟩ := exists_algEquiv_mvPolynomial_dynamicUnipotent c'
  have hU : Ideal.map (Ideal.Quotient.mk I) I_Q = U' := map_mk_dynamicUnipotentIdeal I c hc
  have hle : I_Q ≤ U'.comap (Ideal.Quotient.mkₐ k I) := by
    rw [← hU]; exact Ideal.le_comap_map
  set ψ := Ideal.quotientMapₐ U' (Ideal.Quotient.mkₐ k I) hle
  have hψ : ∀ a, ψ (Ideal.Quotient.mk I_Q a) =
      Ideal.Quotient.mk U' (Ideal.Quotient.mk I a) := fun _ => rfl
  set e := AlgEquiv.ofBijective (MvPolynomial.aeval (R := k) x) hbij
  set P : (A ⧸ I_Q) →ₐ[k] MvPolynomial _ k := e.symm.toAlgHom.comp ψ
  have hP : ∀ b, P b = e.symm (ψ b) := fun _ => rfl
  have haeP : ∀ b, MvPolynomial.aeval x (P b) = ψ b := fun b => e.apply_symm_apply (ψ b)
  refine ⟨⟨_, deg, hdeg, P, fun a => ?_, ?_, fun b => ?_, ?_⟩⟩
  · -- kernel
    rw [hP, map_eq_zero_iff _ e.symm.injective, hψ, Ideal.Quotient.eq_zero_iff_mem,
      ← Ideal.mem_comap, ← hU, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_comm]
  · -- surjective
    intro p
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (e p)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨Ideal.Quotient.mk I_Q a, ?_⟩
    rw [hP, hψ, hz, AlgEquiv.symm_apply_apply]
  · -- pointed
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hcx : ∀ i, Bialgebra.counitAlgHom k ((A ⧸ I) ⧸ U') (x i) = 0 := fun i =>
      counit_of_mem_uniGradeSubmodule c' (hdeg i).ne' (hx i)
    have h1 := AlgHom.congr_fun (MvPolynomial.comp_aeval (R := k) (f := x)
      (Bialgebra.counitAlgHom k ((A ⧸ I) ⧸ U'))) (P (Ideal.Quotient.mk I_Q a))
    simp only [AlgHom.comp_apply, haeP, hψ, hcx] at h1
    rw [Bialgebra.counitAlgHom_apply, Bialgebra.Quotient.counit_mk,
      Bialgebra.Quotient.counit_mk] at h1
    rw [Bialgebra.Quotient.counit_mk, h1]
    simp
  · -- graded
    intro n b hb
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    refine isWeightedHomogeneous_of_aeval_mem (uniGradeSubmodule c') deg hx hbij.1 ?_
    rw [haeP]
    rw [mem_uniGradeSubmodule_iff] at hb ⊢
    rw [uniGrade_mk] at hb
    rw [← hb, hψ, uniGrade_mk, dynCoeff_cocharRestrict, dynCoeff_dynCoeff, ite_eq_left rfl]

variable {c} {I : Ideal A}

/-- The chart sends a lift of `zₛ ↦ Xₛ` back: `P (aeval z p) = p`. -/
lemma UnipotentChart.P_mk_aeval (χ : UnipotentChart c I) {z : Fin χ.d → A}
    (hz : ∀ s, χ.P (Ideal.Quotient.mk I_Q (z s)) = X s) (p : MvPolynomial (Fin χ.d) k) :
    χ.P (Ideal.Quotient.mk I_Q (MvPolynomial.aeval z p)) = p := by
  have h := MvPolynomial.comp_aeval (R := k) (f := z) (χ.P.comp (Ideal.Quotient.mkₐ k I_Q))
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, hz] at h
  rw [aeval_X_left] at h
  exact AlgHom.congr_fun h p

/-- **Tangent vectors in coordinates**: if `P (zₛ) = Xₛ`, every point derivation `D` of `A`
killing `I ⊔ I_Q` (a tangent vector to `U_H(λ)` at `1`) is `D = ∑ₛ D(zₛ) ∂ₛ ∘ P`. -/
theorem UnipotentChart.pointDerivation_eq_sum (χ : UnipotentChart c I) {z : Fin χ.d → A}
    (hz : ∀ s, χ.P (Ideal.Quotient.mk I_Q (z s)) = X s) {D : PointDerivation k A}
    (hD : D ∈ pointDerivationKill (k := k) (I ⊔ I_Q)) (a : A) :
    D a = ∑ s, D (z s) * (χ.P (Ideal.Quotient.mk I_Q a)).coeff (Finsupp.single s 1) := by
  set p := χ.P (Ideal.Quotient.mk I_Q a)
  have hcc : ∀ q : MvPolynomial (Fin χ.d) k,
      Coalgebra.counit (R := k) (MvPolynomial.aeval z q) = constantCoeff q := fun q => by
    have h := χ.counit (Ideal.Quotient.mk I_Q (MvPolynomial.aeval z q))
    rw [χ.P_mk_aeval hz, Bialgebra.Quotient.counit_mk] at h
    exact h.symm
  set δ : MvPolynomial (Fin χ.d) k →ₗ[k] k :=
    D.toLinearMap ∘ₗ (MvPolynomial.aeval (R := k) z).toLinearMap
  have hδ : ∀ q, δ q = D (MvPolynomial.aeval z q) := fun _ => rfl
  have hsub : a - MvPolynomial.aeval z p ∈ I ⊔ I_Q := by
    rw [← χ.ker_iff, map_sub, map_sub, χ.P_mk_aeval hz, sub_self]
  have h1 : D a = D (MvPolynomial.aeval z p) := by
    have := hD _ hsub
    rwa [map_sub, sub_eq_zero] at this
  rw [h1, ← hδ, eq_sum_coeff_of_leibniz δ (fun q r => by
    rw [hδ, hδ, hδ, map_mul, D.apply_mul, hcc, hcc])]
  simp only [hδ, aeval_X]

end Chart

/-! ### The multiplication map in coordinates -/

section Mult

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} {I₁ I₂ : Ideal A}

local notation "I_Q" => dynamicUnipotentIdeal k A c

/-- The comorphism `k[U_G(λ)] → k[U_{H₁}(λ) × U_{H₂}(λ)]` of the multiplication map, in
coordinates: the convolution product of the two charts. -/
noncomputable def mulComorph (χ₁ : UnipotentChart c I₁) (χ₂ : UnipotentChart c I₂) :
    (A ⧸ I_Q) →ₐ[k] MvPolynomial (Fin χ₁.d ⊕ Fin χ₂.d) k :=
  (toConv ((rename Sum.inl).comp χ₁.P) * toConv ((rename Sum.inr).comp χ₂.P)).ofConv

/-- The weights of the product coordinates. -/
def mulWeight (χ₁ : UnipotentChart c I₁) (χ₂ : UnipotentChart c I₂) :
    Fin χ₁.d ⊕ Fin χ₂.d → ℕ :=
  Sum.elim χ₁.w χ₂.w

lemma mulWeight_pos (χ₁ : UnipotentChart c I₁) (χ₂ : UnipotentChart c I₂) (s) :
    0 < mulWeight χ₁ χ₂ s := by
  cases s with
  | inl s => exact χ₁.pos s
  | inr s => exact χ₂.pos s

/-- **The multiplication map is graded**: `μ*` sends `Bₙ` to weighted-homogeneous polynomials of
degree `n`. -/
theorem mulComorph_isWeightedHomogeneous (χ₁ : UnipotentChart c I₁) (χ₂ : UnipotentChart c I₂)
    {n : ℕ} {b : A ⧸ I_Q} (hb : b ∈ uniGradeSubmodule c n) :
    (mulComorph χ₁ χ₂ b).IsWeightedHomogeneous (mulWeight χ₁ χ₂) n := by
  set P₁ := (rename (R := k) (Sum.inl : Fin χ₁.d → Fin χ₁.d ⊕ Fin χ₂.d)).comp χ₁.P
  set P₂ := (rename (R := k) (Sum.inr : Fin χ₂.d → Fin χ₁.d ⊕ Fin χ₂.d)).comp χ₂.P
  have h₁ : ∀ (m : ℕ) (a : A ⧸ I_Q), (P₁ (uniGrade c m a)).IsWeightedHomogeneous
      (mulWeight χ₁ χ₂) m := fun m a =>
    isWeightedHomogeneous_rename _ _ (χ₁.graded m _ (LinearMap.mem_range_self _ a))
  have h₂ : ∀ (m : ℕ) (a : A ⧸ I_Q), (P₂ (uniGrade c m a)).IsWeightedHomogeneous
      (mulWeight χ₁ χ₂) m := fun m a =>
    isWeightedHomogeneous_rename _ _ (χ₂.graded m _ (LinearMap.mem_range_self _ a))
  rw [← mem_weightedHomogeneousSubmodule]
  change Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.map P₁ P₂
    (Coalgebra.comul (R := k) b)) ∈ _
  rw [comul_eq_sum_of_mem_uniGradeSubmodule c hb, map_sum, map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hcast : ((n : ℤ) - (i : ℕ)) = ((n - i : ℕ) : ℤ) := by push_cast [Nat.cast_sub hin]; ring
  rw [hcast]
  induction Coalgebra.comul (R := k) b using TensorProduct.inductionOn with
  | tmul x y =>
    rw [TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.lmul'_apply_tmul, mem_weightedHomogeneousSubmodule]
    have := (h₁ i x).mul (h₂ (n - i) y)
    rwa [show i + (n - i) = n by omega] at this
  | add x y hx hy =>
    rw [map_add, map_add, map_add]
    exact Submodule.add_mem _ hx hy

private lemma coeff_rename_inr_inl {σ τ : Type*} (p : MvPolynomial τ k) (s : σ) :
    (rename (R := k) (Sum.inr : τ → σ ⊕ τ) p).coeff (Finsupp.single (Sum.inl s) 1) = 0 := by
  refine coeff_rename_eq_zero _ _ _ fun u hu => ?_
  have h := congrArg (fun f => f (Sum.inl s)) hu
  simp only [Finsupp.single_eq_same] at h
  rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp)] at h
  exact absurd h zero_ne_one

private lemma coeff_rename_inl_inr {σ τ : Type*} (p : MvPolynomial σ k) (s : τ) :
    (rename (R := k) (Sum.inl : σ → σ ⊕ τ) p).coeff (Finsupp.single (Sum.inr s) 1) = 0 := by
  refine coeff_rename_eq_zero _ _ _ fun u hu => ?_
  have h := congrArg (fun f => f (Sum.inr s)) hu
  simp only [Finsupp.single_eq_same] at h
  rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp)] at h
  exact absurd h zero_ne_one

/-- The linear part of `μ*` in the first block of variables is the first chart. -/
lemma coeff_mulComorph_inl (χ₁ : UnipotentChart c I₁) (χ₂ : UnipotentChart c I₂)
    (s : Fin χ₁.d) (b : A ⧸ I_Q) :
    (mulComorph χ₁ χ₂ b).coeff (Finsupp.single (Sum.inl s) 1) =
      (χ₁.P b).coeff (Finsupp.single s 1) := by
  rw [mulComorph, coeff_convMul_ofConv _ _
    (fun b => by rw [AlgHom.comp_apply, constantCoeff_rename, χ₁.counit])
    (fun b => by rw [AlgHom.comp_apply, constantCoeff_rename, χ₂.counit]),
    AlgHom.comp_apply, AlgHom.comp_apply, coeff_rename_inr_inl, add_zero,
    ← Finsupp.mapDomain_single, coeff_rename_mapDomain _ Sum.inl_injective]

/-- The linear part of `μ*` in the second block of variables is the second chart. -/
lemma coeff_mulComorph_inr (χ₁ : UnipotentChart c I₁) (χ₂ : UnipotentChart c I₂)
    (s : Fin χ₂.d) (b : A ⧸ I_Q) :
    (mulComorph χ₁ χ₂ b).coeff (Finsupp.single (Sum.inr s) 1) =
      (χ₂.P b).coeff (Finsupp.single s 1) := by
  rw [mulComorph, coeff_convMul_ofConv _ _
    (fun b => by rw [AlgHom.comp_apply, constantCoeff_rename, χ₁.counit])
    (fun b => by rw [AlgHom.comp_apply, constantCoeff_rename, χ₂.counit]),
    AlgHom.comp_apply, AlgHom.comp_apply, coeff_rename_inl_inr, zero_add,
    ← Finsupp.mapDomain_single, coeff_rename_mapDomain _ Sum.inr_injective]

end Mult

/-! ### The Lie side: `Lie Γ = (Lie Q)^J` and `Lie Z ≤ Lie Γ + Lie R` -/

section LieSide

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

/-- **S1.** For `J ≤ L_λ(k)`, if `dim (Q ∩ C_G(J)) = dim (Lie Q)^J`, then
`(Lie Q)^J ≤ Lie Γ` with `Γ = U_{C_G(J)_red}(λ)` (and in fact equality holds). -/
theorem lieFixed_inf_le_of_algDim_eq [IsAlgClosed k] [Algebra.FiniteType k A]
    {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} {J : Subgroup (WithConv (A →ₐ[k] k))}
    (hJ : J ≤ leviSubgroup k k c)
    (hdim : algDim (A ⧸ (dynamicUnipotentIdeal k A c ⊔ centralizerPtsIdeal J)) =
      Module.finrank k (lieFixed J ⊓ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c) :
        Submodule k (PointDerivation k A))) :
    lieFixed J ⊓ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c) ≤
      pointDerivationKill (k := k)
        ((centralizerPtsIdeal J).radical ⊔ dynamicUnipotentIdeal k A c) := by
  have hfin : Module.finrank k (lieCentralizerPos J c) =
      Module.finrank k (lieFixed J ⊓ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c) :
        Submodule k (PointDerivation k A)) := by
    rw [← algDim_fixedUnipotent_eq_finrank_lieCentralizerPos hJ, hdim]
  have heq := Submodule.eq_of_le_of_finrank_eq (lieCentralizerPos_le J c) hfin
  intro D hD x hx
  have hD' := heq.ge hD
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add, hD'.1 y hy, hD'.2 z hz, add_zero]

/-- **S2.** Let `V` be a complement of `Lie R` in `Lie Q` stable under `Ad j` for `j ∈ J`, where
conjugation by each `j ∈ J` preserves the ideal `I_R` of `R`. If `(Lie Q)^J ≤ L`, then the tangent
space of the transporter `Z` at `1` lies in `L + Lie R`. -/
theorem pointDerivationKill_transporterIdeal_le_sup (I_Q I_R : Ideal A)
    (J : Subgroup (WithConv (A →ₐ[k] k)))
    (hconj : ∀ j ∈ J, ∀ a ∈ I_R, conjAlgEquiv j a ∈ I_R)
    (V : Submodule k (PointDerivation k A)) (hVR : V ⊓ pointDerivationKill (k := k) I_R = ⊥)
    (hVQ : V ⊔ pointDerivationKill (k := k) I_R = pointDerivationKill (k := k) I_Q)
    (hVJ : ∀ j ∈ J, ∀ D ∈ V, Ad j D ∈ V) {L : Submodule k (PointDerivation k A)}
    (hL : lieFixed J ⊓ pointDerivationKill (k := k) I_Q ≤ L) :
    pointDerivationKill (k := k) (transporterIdeal I_Q I_R (J : Set (WithConv (A →ₐ[k] k)))) ≤
      L ⊔ pointDerivationKill (k := k) I_R := by
  intro D hD
  obtain ⟨hQ, hT⟩ := mem_pointDerivationKill_of_mem_transporterIdeal hD
  rw [← hVQ] at hQ
  obtain ⟨v, hv, r, hr, rfl⟩ := Submodule.mem_sup.1 hQ
  have hAdR : ∀ j ∈ J, Ad j r ∈ pointDerivationKill (k := k) I_R := fun j hj a ha => by
    rw [Ad_apply]; exact hr _ (hconj j hj a ha)
  have hfix : v ∈ lieFixed J := fun j hj => by
    have h1 : Ad j v - v ∈ V := V.sub_mem (hVJ j hj v hv) hv
    have h2 : Ad j v - v ∈ pointDerivationKill (k := k) I_R := by
      have := Submodule.sub_mem _ (hT j hj) (Submodule.sub_mem _ (hAdR j hj) hr)
      convert this using 1
      rw [map_add]; abel
    have h3 : Ad j v - v ∈ V ⊓ pointDerivationKill (k := k) I_R := ⟨h1, h2⟩
    rwa [hVR, Submodule.mem_bot, sub_eq_zero] at h3
  have hvQ : v ∈ pointDerivationKill (k := k) I_Q := hVQ ▸ Submodule.mem_sup_left hv
  exact Submodule.add_mem_sup (hL ⟨hfix, hvQ⟩) hr

end LieSide

end AlgebraicGeometry.GroupScheme
