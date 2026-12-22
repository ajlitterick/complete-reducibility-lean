import AlgGroups.Structure.RootSubgroups.Steinberg
import AlgGroups.Structure.RootSubgroups.ProductIso
import AlgGroups.Structure.Lie.Cochar

/-!
# The `𝔰𝔩₂`-triple of a root (P5′, P6′)

Setting: `k = k̄`, `G = Spec A` connected reductive, `T = Spec (A ⧸ I)` a maximal torus, `α` a root,
`γ` a cocharacter through `T` realising the coroot `α^∨` of `rootDatum`, `h = dγ(1) = cocharDer k γ`.
With the Steinberg normalisation `y(b) = x_{-α}(c b)` of `Steinberg.lean` put `e = dx_α(0)`
(`rootDer`) and `f = dy(0) = c • dx_{-α}(0)`.

## Main results

* `steinY_inv_mul_rootPt_mul_steinY`: on `k`-points, for `b ≠ 0` and `λ ∈ kˣ`,
  `y(b)⁻¹ x_α((λ-1)/b) y(b) = y(b(λ⁻¹-1)) α^∨(λ) x_α((1-λ⁻¹)/b)` (relation R with `1 + ab = λ`).
* `steinberg_relation_laurent` (**P5′, relation R scheme-level**): the same identity of `R`-points
  over `R = k[λ, λ⁻¹]`, with `λ` the generic unit; it is proved from the `k`-points, since a Laurent
  polynomial vanishing on `kˣ` is zero.
* `rootDer_mul_steinY`: differentiating at `λ = 1`: in the convolution algebra `A*`,
  `e ⋆ y(b) = y(b) ⋆ (e + b h - b² f)`, i.e. `Ad(y(b)⁻¹) e = e + b h - b² f`.
* `lie_rootDer_steinDer` (**`⁅e, f⁆ = h`**): differentiating the previous identity (an identity of
  `k[X]`-valued functionals, checked at all `b ∈ k`) at `b = 0`.
* `exists_sl2Triple` (**W**, with **P6′** `⁅h, e⁆ = 2 e`, `⁅h, f⁆ = -2 f`): there are nonzero
  `e ∈ 𝔤_α`, `f ∈ 𝔤_{-α}` with `⁅e, f⁆ = dγ(1)`, `⁅dγ(1), e⁆ = 2 e`, `⁅dγ(1), f⁆ = -2 f`.

## Method

Derivatives are taken with `IsDerAt` (a functional `d : R → k` that is a derivation at a `k`-point
`ε : R → k`): for `R`-valued functionals `F, G` on `A`, `d ∘ (F ⋆ G) = (ε ∘ F) ⋆ (d ∘ G) +
(d ∘ F) ⋆ (ε ∘ G)` (`IsDerAt.comp_convMul`). We use `d = d/dλ` at `λ = 1` on `k[λ, λ⁻¹]` and
`d = d/dX` at `X = 0` on `k[X]`.
-/

open CategoryTheory AlgebraicGeometry WithConv

universe u

namespace AlgebraicGeometry

namespace GroupScheme

section Leibniz

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {R : Type u} [CommRing R] [Algebra k R]

/-- **Leibniz rule for convolution**: `d ∘ (F ⋆ G) = (ε ∘ F) ⋆ (d ∘ G) + (d ∘ F) ⋆ (ε ∘ G)`. -/
lemma IsDerAt.comp_convMul {ε : R →ₐ[k] k} {d : R →ₗ[k] k} (hd : IsDerAt ε d)
    (F G : WithConv (A →ₗ[k] R)) :
    toConv (d ∘ₗ (F * G).ofConv) =
      toConv (ε.toLinearMap ∘ₗ F.ofConv) * toConv (d ∘ₗ G.ofConv) +
        toConv (d ∘ₗ F.ofConv) * toConv (ε.toLinearMap ∘ₗ G.ofConv) := by
  classical
  apply WithConv.ofConv_injective
  ext a
  let 𝓡 := Coalgebra.Repr.arbitrary k a
  have h1 := Coalgebra.Repr.convMul_apply 𝓡 F G
  have h2 := Coalgebra.Repr.convMul_apply 𝓡 (toConv (ε.toLinearMap ∘ₗ F.ofConv))
    (toConv (d ∘ₗ G.ofConv))
  have h3 := Coalgebra.Repr.convMul_apply 𝓡 (toConv (d ∘ₗ F.ofConv))
    (toConv (ε.toLinearMap ∘ₗ G.ofConv))
  simp only [WithConv.ofConv_add, LinearMap.add_apply, LinearMap.comp_apply]
  change d ((F * G) a) = (_ * _ : WithConv (A →ₗ[k] k)) a + (_ * _ : WithConv (A →ₗ[k] k)) a
  rw [h1, h2, h3, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hd]
  rfl

/-- `ε ∘ (F ⋆ G) = (ε ∘ F) ⋆ (ε ∘ G)`. -/
lemma comp_convMul_algHom (ε : R →ₐ[k] k) (F G : WithConv (A →ₗ[k] R)) :
    toConv (ε.toLinearMap ∘ₗ (F * G).ofConv) =
      toConv (ε.toLinearMap ∘ₗ F.ofConv) * toConv (ε.toLinearMap ∘ₗ G.ofConv) := by
  rw [LinearMap.algHom_comp_convMul_distrib, toConv_ofConv]

/-- A point derivation of a Hopf algebra is a derivation at the counit. -/
lemma PointDerivation.isDerAt_counit {B : Type u} [CommRing B] [HopfAlgebra k B]
    (D : PointDerivation k B) : IsDerAt (Bialgebra.counitAlgHom k B) D.toLinearMap :=
  fun p q => D.leibniz p q

/-- `p ↦ p'(0)` is a derivation of `k[X]` at `0`. -/
lemma isDerAt_lcoeff_one :
    IsDerAt (Polynomial.aeval (0 : k)) (Polynomial.lcoeff k 1) := by
  intro p q
  simp only [Polynomial.lcoeff_apply, Polynomial.coe_aeval_eq_eval, ← Polynomial.coeff_zero_eq_eval_zero]
  rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ]
  simp

end Leibniz

section PointFunctionals

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {R : Type u} [CommRing R] [Algebra k R]

/-- The `k`-valued functional `d ∘ P` on `A` attached to an `R`-point `P` and a functional
`d : R → k` (for `d` an algebra map this is again a point; for `d` a derivation, a tangent
vector). -/
noncomputable abbrev derPt (d : R →ₗ[k] k) (P : WithConv (A →ₐ[k] R)) : WithConv (A →ₗ[k] k) :=
  toConv (d ∘ₗ P.ofConv.toLinearMap)

/-- A `k`-point as an element of the convolution algebra `A*`. -/
noncomputable abbrev linPt (g : WithConv (A →ₐ[k] k)) : WithConv (A →ₗ[k] k) :=
  toConv g.ofConv.toLinearMap

lemma linPt_mul (g h : WithConv (A →ₐ[k] k)) : linPt (g * h) = linPt g * linPt h :=
  AlgHom.toLinearMap_convMul g h

lemma linPt_one : linPt (1 : WithConv (A →ₐ[k] k)) = 1 := rfl

lemma linPt_mul_linPt_inv (g : WithConv (A →ₐ[k] k)) : linPt g * linPt g⁻¹ = 1 := by
  rw [← linPt_mul, mul_inv_cancel, linPt_one]

lemma derPt_mul {ε : R →ₐ[k] k} {d : R →ₗ[k] k} (hd : IsDerAt ε d) (P Q : WithConv (A →ₐ[k] R)) :
    derPt d (P * Q) = derPt ε.toLinearMap P * derPt d Q + derPt d P * derPt ε.toLinearMap Q :=
  hd.comp_convMul (toConv P.ofConv.toLinearMap) (toConv Q.ofConv.toLinearMap)

lemma derPt_mul_algHom (ε : R →ₐ[k] k) (P Q : WithConv (A →ₐ[k] R)) :
    derPt ε.toLinearMap (P * Q) = derPt ε.toLinearMap P * derPt ε.toLinearMap Q :=
  comp_convMul_algHom ε (toConv P.ofConv.toLinearMap) (toConv Q.ofConv.toLinearMap)

lemma derPt_algHom_convPost_ofId (ε : R →ₐ[k] k) (g : WithConv (A →ₐ[k] k)) :
    derPt ε.toLinearMap (convPost k A (Algebra.ofId k R) g) = linPt g := by
  apply WithConv.ofConv_injective
  ext a
  simp [convPost_ofConv_apply]

lemma derPt_convPost_ofId {ε : R →ₐ[k] k} {d : R →ₗ[k] k} (hd : IsDerAt ε d)
    (g : WithConv (A →ₐ[k] k)) : derPt d (convPost k A (Algebra.ofId k R) g) = 0 := by
  apply WithConv.ofConv_injective
  ext a
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, convPost_ofConv_apply]
  exact hd.map_algebraMap _

end PointFunctionals

section Triple

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
variable {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)

omit [IsDomain (A ⧸ I)] in
lemma derPt_algHom_rootPtGen {R : Type u} [CommRing R] [Algebra k R] (ε : R →ₐ[k] k) (x : R)
    (hx : ε x = 0) : derPt ε.toLinearMap (rootPtGen I hred hT hα x) = 1 := by
  have h := convPost_rootPtGen_eq_one I hred hT hα ε x hx
  apply WithConv.ofConv_injective
  ext a
  have h2 := congrArg (fun v : WithConv (A →ₐ[k] k) => v.ofConv a) h
  simp only [convPost_ofConv_apply] at h2
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, h2]
  rfl

omit [IsDomain (A ⧸ I)] in
lemma derPt_rootPtGen {R : Type u} [CommRing R] [Algebra k R] {ε : R →ₐ[k] k} {d : R →ₗ[k] k}
    (hd : IsDerAt ε d) (x : R) (hx : ε x = 0) :
    derPt d (rootPtGen I hred hT hα x) = d x • PointDerivation.toConvDual (rootDer I hred hT hα) := by
  apply WithConv.ofConv_injective
  ext a
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, WithConv.ofConv_smul,
    LinearMap.smul_apply, PointDerivation.toConvDual_ofConv_apply, smul_eq_mul]
  exact hd.rootPtGen I hred hT hα x hx a

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
lemma laurentEvalT_T (l : kˣ) (n : ℤ) :
    laurentEvalT (k := k) k l (LaurentPolynomial.T n : GmHopf k) = (l : k) ^ n := by
  rw [show (LaurentPolynomial.T n : GmHopf k) = AddMonoidAlgebra.single n 1 from rfl,
    laurentEvalT_single, smul_eq_mul, mul_one]

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
lemma counit_gmHopf_T (n : ℤ) :
    Bialgebra.counitAlgHom k (GmHopf k) (LaurentPolynomial.T n) = 1 := by
  change Coalgebra.counit (R := k) (AddMonoidAlgebra.single n (1 : k) : GmHopf k) = 1
  rw [AddMonoidAlgebra.counit_single]
  rfl

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
lemma gmDer_T (n : ℤ) :
    ((PointDerivation.gmEquiv k).symm (1 : k) : PointDerivation k (GmHopf k))
      (LaurentPolynomial.T n) = n := by
  rw [show (LaurentPolynomial.T n : GmHopf k) = AddMonoidAlgebra.single n 1 from rfl,
    gmDer_single, one_mul]

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
/-- The generic point `γ(λ) ∈ G(k[λ, λ⁻¹])` of a cocharacter is `1` at `λ = 1`. -/
lemma derPt_counit_cocharAlg (γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    derPt (Bialgebra.counitAlgHom k (GmHopf k)).toLinearMap
      (toConv (cocharAlg k γ) : WithConv (A →ₐ[k] GmHopf k)) = 1 := by
  apply WithConv.ofConv_injective
  ext a
  change Coalgebra.counit (R := k) (cocharAlg k γ a) = Coalgebra.counit (R := k) a
  rw [← cocharBialgHom_toAlgHom]
  exact CoalgHomClass.counit_comp_apply (cocharBialgHom γ) a

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
/-- The derivative at `λ = 1` of the generic point `γ(λ)` is `dγ(1)`. -/
lemma derPt_gmDer_cocharAlg (γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    derPt ((PointDerivation.gmEquiv k).symm (1 : k) : PointDerivation k (GmHopf k)).toLinearMap
      (toConv (cocharAlg k γ) : WithConv (A →ₐ[k] GmHopf k)) = PointDerivation.toConvDual (cocharDer k γ) := by
  apply WithConv.ofConv_injective
  ext a
  rw [PointDerivation.toConvDual_ofConv_apply, cocharDer_apply]
  rfl

variable (c : k) (hm : steinM I hred hT hα c 1 ∈ normalizerPoints k I)
  (hms : (QuotientGroup.mk (⟨_, hm⟩ : normalizerPoints k I) : WeylGroup k I) =
    (rootDatum I hred hT (hasReflections I hred hT)).s α)
  {γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} (hγ : CocharFactorsThrough I γ)
  (hγα : cocharLatticeOf I γ hγ = (rootDatum I hred hT (hasReflections I hred hT)).coroot α)

include hms hγα in
/-- Relation R on `k`-points with `1 + ab = λ`: for `b ≠ 0` and `λ ∈ kˣ`,
`y(b)⁻¹ x_α((λ-1)/b) y(b) = y(b(λ⁻¹-1)) α^∨(λ) x_α((1-λ⁻¹)/b)`. -/
lemma steinY_inv_mul_rootPt_mul_steinY {b : k} (hb : b ≠ 0) (l : kˣ) :
    (steinY I hred hT hα c b)⁻¹ * rootPt I hred hT hα (b⁻¹ * ((l : k) - 1)) *
        steinY I hred hT hα c b =
      steinY I hred hT hα c (b * ((l : k)⁻¹ - 1)) * cocharEval (k := k) γ l *
        rootPt I hred hT hα (b⁻¹ * (1 - (l : k)⁻¹)) := by
  have h1 : 1 + b⁻¹ * ((l : k) - 1) * b = l := by field_simp; ring
  have h1' : 1 + b⁻¹ * ((l : k) - 1) * b ≠ 0 := by rw [h1]; exact l.ne_zero
  have R := rootPt_mul_steinY I hred hT hα c hm hms hγ hγα _ b h1'
  have hu : Units.mk0 _ h1' = l := by ext; simp [h1]
  rw [hu, h1] at R
  have e1 : b * ((l : k)⁻¹ - 1) = -b + b / l := by ring
  have e2 : b⁻¹ * ((l : k) - 1) / l = b⁻¹ * (1 - (l : k)⁻¹) := by
    have := l.ne_zero
    field_simp
  rw [e2] at R
  rw [e1, steinY_add, steinY_neg, mul_assoc (steinY I hred hT hα c b)⁻¹, R]
  simp only [mul_assoc]

include hms hγα in
/-- **P5′: relation R, scheme-level.** Over `k[λ, λ⁻¹]` with `λ` the generic unit and `b ≠ 0`,
`y(b)⁻¹ x_α((λ-1)/b) y(b) = y(b(λ⁻¹-1)) α^∨(λ) x_α((1-λ⁻¹)/b)` as `k[λ, λ⁻¹]`-points of `G`
(`1 + ab = λ`; `α^∨(λ)` is the comorphism of `γ`). -/
theorem steinberg_relation_laurent {b : k} (hb : b ≠ 0) :
    (convPost k A (Algebra.ofId k (GmHopf k)) (steinY I hred hT hα c b))⁻¹ *
        rootPtGen I hred hT hα (b⁻¹ • (LaurentPolynomial.T 1 - 1 : GmHopf k)) *
        convPost k A (Algebra.ofId k (GmHopf k)) (steinY I hred hT hα c b) =
      rootPtGen I hred hT (neg_mem_rootSet I hred hT hα)
          ((c * b) • (LaurentPolynomial.T (-1) - 1 : GmHopf k)) *
        toConv (cocharAlg k γ) *
        rootPtGen I hred hT hα (b⁻¹ • (1 - LaurentPolynomial.T (-1) : GmHopf k)) := by
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro z
  apply sub_eq_zero.mp
  apply eq_zero_of_forall_laurentEvalT_eq_zero
  intro l
  rw [map_sub, sub_eq_zero, ← convPost_ofConv_apply, ← convPost_ofConv_apply]
  have hid : ∀ g : WithConv (A →ₐ[k] k),
      convPost k A (laurentEvalT (k := k) k l) (convPost k A (Algebra.ofId k (GmHopf k)) g) = g := by
    intro g
    rw [convPost_comp, show (laurentEvalT (k := k) k l).comp (Algebra.ofId k (GmHopf k)) =
      AlgHom.id k k from Subsingleton.elim _ _, convPost_id]
  have hγl : convPost k A (laurentEvalT (k := k) k l)
      (toConv (cocharAlg k γ) : WithConv (A →ₐ[k] GmHopf k)) = cocharEval (k := k) γ l := by
    rw [convPost_apply]; rfl
  simp only [map_mul, map_inv, hid, hγl, convPost_rootPtGen, map_smul, map_sub, map_one,
    laurentEvalT_T, zpow_one, zpow_neg_one, smul_eq_mul]
  have K := steinY_inv_mul_rootPt_mul_steinY I hred hT hα c hm hms hγ hγα hb l
  have hY : steinY I hred hT hα c (b * ((l : k)⁻¹ - 1)) =
      rootPt I hred hT (neg_mem_rootSet I hred hT hα) (c * b * ((l : k)⁻¹ - 1)) := by
    rw [steinY, mul_assoc]
  rw [rootPtGen_eq_rootPt, rootPtGen_eq_rootPt, rootPtGen_eq_rootPt, K, hY]

include hms hγα in
/-- **Differentiating R in `a`.** In the convolution algebra `A*`, for every `b ∈ k`,
`e ⋆ y(b) = y(b) ⋆ (e + b h - b² c e')` with `e = dx_α(0)`, `e' = dx_{-α}(0)`, `h = dγ(1)`;
i.e. `Ad(y(b)⁻¹) e = e + b h - b² f` for `f = c e' = dy(0)`. -/
theorem rootDer_mul_steinY (b : k) :
    PointDerivation.toConvDual (rootDer I hred hT hα) * linPt (steinY I hred hT hα c b) =
      linPt (steinY I hred hT hα c b) *
        (PointDerivation.toConvDual (rootDer I hred hT hα) +
          b • PointDerivation.toConvDual (cocharDer k γ) -
          (b ^ 2 * c) • PointDerivation.toConvDual
            (rootDer I hred hT (neg_mem_rootSet I hred hT hα))) := by
  by_cases hb : b = 0
  · subst hb
    rw [steinY_zero, linPt_one]
    simp
  have hd : IsDerAt (Bialgebra.counitAlgHom k (GmHopf k))
      ((PointDerivation.gmEquiv k).symm (1 : k) : PointDerivation k (GmHopf k)).toLinearMap :=
    PointDerivation.isDerAt_counit _
  have he : ∀ n : ℤ, Bialgebra.counitAlgHom k (GmHopf k) (LaurentPolynomial.T n) = 1 :=
    counit_gmHopf_T
  have hD : ∀ n : ℤ, ((PointDerivation.gmEquiv k).symm (1 : k) : PointDerivation k (GmHopf k)
      ).toLinearMap (LaurentPolynomial.T n) = n := gmDer_T
  have x1 : Bialgebra.counitAlgHom k (GmHopf k) (b⁻¹ • (LaurentPolynomial.T 1 - 1 : GmHopf k)) = 0 := by
    rw [map_smul, map_sub, map_one, he, sub_self, smul_zero]
  have x2 : Bialgebra.counitAlgHom k (GmHopf k)
      ((c * b) • (LaurentPolynomial.T (-1) - 1 : GmHopf k)) = 0 := by
    rw [map_smul, map_sub, map_one, he, sub_self, smul_zero]
  have x3 : Bialgebra.counitAlgHom k (GmHopf k) (b⁻¹ • (1 - LaurentPolynomial.T (-1) : GmHopf k)) = 0 := by
    rw [map_smul, map_sub, map_one, he, sub_self, smul_zero]
  have d1 : ((PointDerivation.gmEquiv k).symm (1 : k) : PointDerivation k (GmHopf k)).toLinearMap
      (b⁻¹ • (LaurentPolynomial.T 1 - 1 : GmHopf k)) = b⁻¹ := by
    rw [map_smul, map_sub, hD, hd.map_one]; simp
  have d2 : ((PointDerivation.gmEquiv k).symm (1 : k) : PointDerivation k (GmHopf k)).toLinearMap
      ((c * b) • (LaurentPolynomial.T (-1) - 1 : GmHopf k)) = -(c * b) := by
    rw [map_smul, map_sub, hD, hd.map_one]; simp
  have d3 : ((PointDerivation.gmEquiv k).symm (1 : k) : PointDerivation k (GmHopf k)).toLinearMap
      (b⁻¹ • (1 - LaurentPolynomial.T (-1) : GmHopf k)) = b⁻¹ := by
    rw [map_smul, map_sub, hD, hd.map_one]; simp
  have H := congrArg (derPt ((PointDerivation.gmEquiv k).symm (1 : k) :
    PointDerivation k (GmHopf k)).toLinearMap)
    (steinberg_relation_laurent I hred hT hα c hm hms hγ hγα hb)
  rw [← map_inv] at H
  simp only [derPt_mul hd, derPt_mul_algHom, derPt_algHom_convPost_ofId, derPt_convPost_ofId hd,
    derPt_algHom_rootPtGen I hred hT hα _ _ x1, derPt_algHom_rootPtGen I hred hT _ _ _ x2,
    derPt_algHom_rootPtGen I hred hT hα _ _ x3, derPt_rootPtGen I hred hT hα hd _ x1,
    derPt_rootPtGen I hred hT _ hd _ x2, derPt_rootPtGen I hred hT hα hd _ x3,
    derPt_counit_cocharAlg, derPt_gmDer_cocharAlg, d1, d2, d3, mul_zero, add_zero,
    zero_add, mul_one, one_mul] at H
  have H2 : linPt (steinY I hred hT hα c b) * (linPt (steinY I hred hT hα c b)⁻¹ *
      (b⁻¹ • PointDerivation.toConvDual (rootDer I hred hT hα)) *
        linPt (steinY I hred hT hα c b)) =
      (b⁻¹ • PointDerivation.toConvDual (rootDer I hred hT hα)) *
        linPt (steinY I hred hT hα c b) := by
    rw [← mul_assoc, ← mul_assoc, linPt_mul_linPt_inv, one_mul]
  rw [H] at H2
  have H3 : PointDerivation.toConvDual (rootDer I hred hT hα) * linPt (steinY I hred hT hα c b) =
      b • ((b⁻¹ • PointDerivation.toConvDual (rootDer I hred hT hα)) *
        linPt (steinY I hred hT hα c b)) := by
    rw [smul_mul_assoc, smul_smul, mul_inv_cancel₀ hb, one_smul]
  rw [H3, ← H2, ← mul_smul_comm]
  congr 1
  rw [smul_add, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hb, one_smul, sub_eq_add_neg,
    ← neg_smul, add_assoc]
  congr 3
  ring

include hms hγα in
/-- **`⁅e, f⁆ = h`.** With `e = dx_α(0)`, `f = dy(0) = c • dx_{-α}(0)` and `h = dγ(1)`:
differentiate `e ⋆ y(b) = y(b) ⋆ (e + b h - b² f)` (an identity of `k[X]`-valued functionals,
checked at every `b ∈ k`) at `b = 0`. -/
theorem lie_rootDer_steinDer :
    ⁅rootDer I hred hT hα, c • rootDer I hred hT (neg_mem_rootSet I hred hT hα)⁆ =
      cocharDer k γ := by
  have _ : Infinite k := infinite_of_isAlgClosed (k := k)
  have hα' := neg_mem_rootSet I hred hT hα
  have hco : ∀ (D : PointDerivation k A) (a : A), D.toLinearMap a = D a := fun _ _ => rfl
  let ι : k →ₗ[k] Polynomial k := Algebra.linearMap k (Polynomial k)
  let Ê : WithConv (A →ₗ[k] Polynomial k) := toConv (ι ∘ₗ (rootDer I hred hT hα).toLinearMap)
  let Ŷ : WithConv (A →ₗ[k] Polynomial k) :=
    toConv (rootPtGen I hred hT hα' (c • Polynomial.X : Polynomial k)).ofConv.toLinearMap
  let M : WithConv (A →ₗ[k] Polynomial k) :=
    toConv (ι ∘ₗ (rootDer I hred hT hα).toLinearMap +
      LinearMap.mulLeft k (Polynomial.X : Polynomial k) ∘ₗ ι ∘ₗ (cocharDer k γ).toLinearMap -
      LinearMap.mulLeft k (Polynomial.X ^ 2 : Polynomial k) ∘ₗ ι ∘ₗ
        (c • rootDer I hred hT hα').toLinearMap)
  -- the identity over `k[X]`
  have key : Ê * Ŷ = Ŷ * M := by
    apply WithConv.ofConv_injective
    refine LinearMap.ext fun z => ?_
    apply Polynomial.funext
    intro b
    have hev : ∀ F G : WithConv (A →ₗ[k] Polynomial k),
        ((F * G).ofConv z).eval b =
          (toConv ((Polynomial.aeval b).toLinearMap ∘ₗ F.ofConv) *
            toConv ((Polynomial.aeval b).toLinearMap ∘ₗ G.ofConv)).ofConv z := by
      intro F G
      rw [← LinearMap.algHom_comp_convMul_distrib]
      simp
    have hE : toConv ((Polynomial.aeval b).toLinearMap ∘ₗ Ê.ofConv) =
        PointDerivation.toConvDual (rootDer I hred hT hα) := by
      apply WithConv.ofConv_injective; ext a; simp [Ê, ι, hco]
    have hY : toConv ((Polynomial.aeval b).toLinearMap ∘ₗ Ŷ.ofConv) =
        linPt (steinY I hred hT hα c b) := by
      apply WithConv.ofConv_injective; ext a
      have h1 := convPost_rootPtGen I hred hT hα' (Polynomial.aeval b)
        (c • Polynomial.X : Polynomial k)
      have h2 := congrArg (fun v : WithConv (A →ₐ[k] k) => v.ofConv a) h1
      simp only [convPost_ofConv_apply] at h2
      simp only [Ŷ, LinearMap.comp_apply, AlgHom.toLinearMap_apply, h2]
      simp [steinY, rootPtGen_eq_rootPt]
    have hM : toConv ((Polynomial.aeval b).toLinearMap ∘ₗ M.ofConv) =
        PointDerivation.toConvDual (rootDer I hred hT hα) +
          b • PointDerivation.toConvDual (cocharDer k γ) -
          (b ^ 2 * c) • PointDerivation.toConvDual (rootDer I hred hT hα') := by
      apply WithConv.ofConv_injective; ext a
      simp [M, ι, hco]
      ring
    rw [hev, hev, hE, hY, hM, rootDer_mul_steinY I hred hT hα c hm hms hγ hγα b]
  -- differentiate at `X = 0`
  have hd := isDerAt_lcoeff_one (k := k)
  have K := congrArg (fun F : WithConv (A →ₗ[k] Polynomial k) =>
    toConv (Polynomial.lcoeff k 1 ∘ₗ F.ofConv)) key
  simp only [hd.comp_convMul] at K
  have hx : Polynomial.aeval (0 : k) (c • Polynomial.X : Polynomial k) = 0 := by simp
  have e1 : toConv ((Polynomial.aeval (0 : k)).toLinearMap ∘ₗ Ê.ofConv) =
      PointDerivation.toConvDual (rootDer I hred hT hα) := by
    apply WithConv.ofConv_injective; ext a; simp [Ê, ι, hco]
  have d1 : toConv (Polynomial.lcoeff k 1 ∘ₗ Ê.ofConv) = 0 := by
    apply WithConv.ofConv_injective; ext a; simp [Ê, ι]
  have e2 : toConv ((Polynomial.aeval (0 : k)).toLinearMap ∘ₗ Ŷ.ofConv) = 1 :=
    derPt_algHom_rootPtGen I hred hT hα' _ _ hx
  have d2 : toConv (Polynomial.lcoeff k 1 ∘ₗ Ŷ.ofConv) =
      c • PointDerivation.toConvDual (rootDer I hred hT hα') := by
    have := derPt_rootPtGen I hred hT hα' hd _ hx
    rwa [show Polynomial.lcoeff k 1 (c • Polynomial.X : Polynomial k) = c by simp] at this
  have e3 : toConv ((Polynomial.aeval (0 : k)).toLinearMap ∘ₗ M.ofConv) =
      PointDerivation.toConvDual (rootDer I hred hT hα) := by
    apply WithConv.ofConv_injective; ext a; simp [M, ι, hco]
  have d3 : toConv (Polynomial.lcoeff k 1 ∘ₗ M.ofConv) =
      PointDerivation.toConvDual (cocharDer k γ) := by
    apply WithConv.ofConv_injective; ext a
    simp [M, ι, hco, Polynomial.coeff_C, Polynomial.coeff_X_pow_mul']
  rw [e1, d1, e2, d2, e3, d3, zero_mul, add_zero, one_mul] at K
  apply PointDerivation.toConvDual_injective
  rw [PointDerivation.toConvDual_lie, map_smul, K]
  abel

end Triple

section Main

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
variable {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)

include hα in
/-- **P6′.** For `γ` realising `α^∨`: `⁅dγ(1), D⁆ = 2 D` on `𝔤_α` and `⁅dγ(1), D⁆ = -2 D` on
`𝔤_{-α}` (as `⟨α, α^∨⟩ = 2`). -/
theorem lie_cocharDer_of_mem_pdWeightSpace_root {γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
    (hγ : CocharFactorsThrough I γ)
    (hγα : cocharLatticeOf I γ hγ = (rootDatum I hred hT (hasReflections I hred hT)).coroot α) :
    (∀ D ∈ pdWeightSpace I hT.isTorus α, ⁅cocharDer k γ, D⁆ = (2 : k) • D) ∧
      ∀ D ∈ pdWeightSpace I hT.isTorus (-α), ⁅cocharDer k γ, D⁆ = (-2 : k) • D := by
  have h2 : cocharLatticeOf I γ hγ α = 2 := by
    rw [hγα, (rootDatum I hred hT (hasReflections I hred hT)).coroot_self hα]
  refine ⟨fun D hD => ?_, fun D hD => ?_⟩
  · rw [lie_cocharDer_of_mem_pdWeightSpace I hT.isTorus hγ hD, h2]
    norm_num
  · rw [lie_cocharDer_of_mem_pdWeightSpace I hT.isTorus hγ hD, map_neg, h2]
    norm_num

include hα in
/-- **W (the `𝔰𝔩₂`-triple of a root).** Let `γ` be a cocharacter through `T` realising the coroot
`α^∨` of `rootDatum`. Then there are `e ∈ 𝔤_α`, `f ∈ 𝔤_{-α}`, both nonzero, with
`⁅e, f⁆ = dγ(1)`, `⁅dγ(1), e⁆ = 2 e` and `⁅dγ(1), f⁆ = -2 f`. One may take `e = dx_α(0)`
(`rootDer`) and `f = c • dx_{-α}(0)` with `c` the Steinberg normalisation. -/
theorem exists_sl2Triple {γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
    (hγ : CocharFactorsThrough I γ)
    (hγα : cocharLatticeOf I γ hγ = (rootDatum I hred hT (hasReflections I hred hT)).coroot α) :
    ∃ e ∈ pdWeightSpace I hT.isTorus α, ∃ f ∈ pdWeightSpace I hT.isTorus (-α),
      e ≠ 0 ∧ f ≠ 0 ∧ ⁅e, f⁆ = cocharDer k γ ∧
        ⁅cocharDer k γ, e⁆ = (2 : k) • e ∧ ⁅cocharDer k γ, f⁆ = (-2 : k) • f := by
  obtain ⟨c, hc, hm, -, hms⟩ := exists_steinM_mem_normalizerPoints I hred hT hα
  have hα' := neg_mem_rootSet I hred hT hα
  have he := rootDer_mem_pdWeightSpace I hred hT hα
  have hf : c • rootDer I hred hT hα' ∈ pdWeightSpace I hT.isTorus (-α) :=
    Submodule.smul_mem _ c (rootDer_mem_pdWeightSpace I hred hT hα')
  obtain ⟨h1, h2⟩ := lie_cocharDer_of_mem_pdWeightSpace_root I hred hT hα hγ hγα
  exact ⟨_, he, _, hf, rootDer_ne_zero I hred hT hα, smul_ne_zero hc (rootDer_ne_zero I hred hT hα'),
    lie_rootDer_steinDer I hred hT hα c hm hms hγ hγα, h1 _ he, h2 _ hf⟩

end Main

end GroupScheme

end AlgebraicGeometry
