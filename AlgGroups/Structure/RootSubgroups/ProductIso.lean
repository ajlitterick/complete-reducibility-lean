import AlgGroups.Structure.RootSubgroups.Product
import AlgGroups.Structure.RootSubgroups.Polynomial

/-!
# Root subgroups: `∏ U_α ≅ U_G(λ)` (S2.d, S2.e)

`k` is an algebraically closed field, `G = Spec A` a connected reductive group, `T = Spec (A ⧸ I)` a
maximal torus, `λ` a cocharacter of `G` factoring through `T`, and `α_1, …, α_N` the roots with
`⟨α_i, λ⟩ > 0`, each listed exactly once (in any order).

## Main statements

* `IsDerAt.listProd_ofFn`: the derivative at the identity of a product of points is the sum of
  the derivatives (`d (x_1 ⋯ x_N) = ∑ d x_i`), for any functional satisfying Leibniz at a point.
* `rootDer`: the root derivation `D_α = dx_α(0) ∈ 𝔤_α`, nonzero (`rootDer_ne_zero`), in `𝔤_α`
  (`rootDer_mem_pdWeightSpace`).
* (S2.d) `derAt_prodPt`: for `d` a derivation of `k[X_1, …, X_N]` at `0`,
  `d ∘ μ* = ∑ d(X_i) D_{α_i}`; `linearIndependent_rootDer` and
  `pointDerivationKill_dynamicUnipotentIdeal_eq_span_rootDer`: the `D_{α_i}` form a basis of
  `Lie U_G(λ)`; `span_cotangent_prodComorph`: the images under `μ*` of generators of `k[U_G(λ)]`
  span the cotangent space `𝔪'/𝔪'²` of `k[X_1, …, X_N]` at `0`.
* (S2.e) `prodComorph_bijective`: `μ* : k[U_G(λ)] → k[X_1, …, X_N]` is bijective, i.e. the product
  map `U_{α_1} × ⋯ × U_{α_N} → U_G(λ)` is an isomorphism of varieties.
* `existsUnique_prodPt_eq`: every `u ∈ U_G(λ)(k)` is `x_{α_1}(a_1) ⋯ x_{α_N}(a_N)` for a unique
  `a ∈ k^N`.
-/

universe u

open CategoryTheory AlgebraicGeometry
open scoped MonObj

namespace AlgebraicGeometry

namespace GroupScheme

/-! ### Derivatives of products of points -/

section DerivConv

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {R : Type u} [CommRing R] [Algebra k R]

/-- `d : R → k` is a derivation at the `k`-point `e` of `R`. -/
def IsDerAt (e : R →ₐ[k] k) (d : R →ₗ[k] k) : Prop :=
  ∀ p q, d (p * q) = e p * d q + d p * e q

namespace IsDerAt

variable {e : R →ₐ[k] k} {d : R →ₗ[k] k}

lemma map_one (hd : IsDerAt e d) : d 1 = 0 := by
  have h := hd 1 1
  rw [mul_one, show e 1 = 1 from _root_.map_one e, one_mul, mul_one] at h
  linear_combination -h

lemma map_algebraMap (hd : IsDerAt e d) (r : k) : d (algebraMap k R r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, LinearMap.map_smul, hd.map_one, smul_zero]

lemma convPost_eq_one_iff (u : WithConv (A →ₐ[k] R)) :
    convPost k A e u = 1 ↔ ∀ a, e (u.ofConv a) = Coalgebra.counit (R := k) a := by
  constructor
  · intro h a
    have := congrArg (fun v : WithConv (A →ₐ[k] k) => v.ofConv a) h
    rw [convPost_ofConv_apply] at this
    rw [this]; rfl
  · intro h
    apply WithConv.ofConv_injective
    ext a
    rw [convPost_ofConv_apply, h a]; rfl

lemma convMul (hd : IsDerAt e d) (f g : WithConv (A →ₐ[k] R))
    (hf : ∀ a, e (f.ofConv a) = Coalgebra.counit (R := k) a)
    (hg : ∀ a, e (g.ofConv a) = Coalgebra.counit (R := k) a) (a : A) :
    d ((f * g).ofConv a) = d (f.ofConv a) + d (g.ofConv a) := by
  classical
  let 𝓡 := Coalgebra.Repr.arbitrary k a
  have hfg : (f * g).ofConv a =
      ∑ i ∈ 𝓡.index, f.ofConv (𝓡.left i) * g.ofConv (𝓡.right i) := by
    have h1 := AlgHom.convMul_apply f g a
    rw [← 𝓡.eq, map_sum] at h1
    rw [h1]
    simp [Algebra.TensorProduct.lift_tmul]
  have hl : ∑ i ∈ 𝓡.index, Coalgebra.counit (R := k) (𝓡.left i) • 𝓡.right i = a :=
    Coalgebra.sum_counit_smul 𝓡
  have hr : ∑ i ∈ 𝓡.index, Coalgebra.counit (R := k) (𝓡.right i) • 𝓡.left i = a := by
    have := congrArg (TensorProduct.rid k A) (Coalgebra.sum_tmul_counit_eq 𝓡)
    rw [map_sum, TensorProduct.rid_tmul, one_smul] at this
    simp only [TensorProduct.rid_tmul] at this
    exact this
  calc d ((f * g).ofConv a)
      = ∑ i ∈ 𝓡.index, (Coalgebra.counit (R := k) (𝓡.left i) * d (g.ofConv (𝓡.right i)) +
          d (f.ofConv (𝓡.left i)) * Coalgebra.counit (R := k) (𝓡.right i)) := by
        rw [hfg, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hd, hf, hg]
    _ = d (g.ofConv (∑ i ∈ 𝓡.index, Coalgebra.counit (R := k) (𝓡.left i) • 𝓡.right i)) +
          d (f.ofConv (∑ i ∈ 𝓡.index, Coalgebra.counit (R := k) (𝓡.right i) • 𝓡.left i)) := by
        simp only [map_sum, map_smul, smul_eq_mul, Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ = d (f.ofConv a) + d (g.ofConv a) := by rw [hl, hr, add_comm]

lemma listProd (hd : IsDerAt e d) (L : List (WithConv (A →ₐ[k] R)))
    (hL : ∀ f ∈ L, convPost k A e f = 1) (a : A) :
    d (L.prod.ofConv a) = (L.map fun f => d (f.ofConv a)).sum := by
  induction L generalizing a with
  | nil =>
    rw [List.prod_nil, List.map_nil, List.sum_nil]
    exact hd.map_algebraMap _
  | cons f L ih =>
    rw [List.prod_cons, List.map_cons, List.sum_cons]
    have hL' : convPost k A e L.prod = 1 := by
      rw [map_list_prod]
      exact List.prod_eq_one fun x hx => by
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
        exact hL g (List.mem_cons_of_mem _ hg)
    rw [hd.convMul f L.prod ((convPost_eq_one_iff f).1 (hL f List.mem_cons_self))
      ((convPost_eq_one_iff _).1 hL'), ih (fun g hg => hL g (List.mem_cons_of_mem _ hg))]

lemma listProd_ofFn (hd : IsDerAt e d) {N : ℕ} (F : Fin N → WithConv (A →ₐ[k] R))
    (hF : ∀ i, convPost k A e (F i) = 1) (a : A) :
    d ((List.ofFn F).prod.ofConv a) = ∑ i, d ((F i).ofConv a) := by
  rw [hd.listProd _ (fun f hf => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hf; exact hF i),
    List.map_ofFn, List.sum_ofFn]
  rfl

end IsDerAt

end DerivConv

/-! ### The root derivation -/

section RootDer

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k]

/-- The derivation `d/dX` at `0` of `k[𝔾ₐ]`. -/
noncomputable abbrev gaDer : PointDerivation k (GaHopf k) := (PointDerivation.gaEquiv k).symm 1

/-- The **root derivation** `D_α = dx_α(0) ∈ Lie G`. -/
noncomputable def rootDer (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) :
    PointDerivation k A :=
  PointDerivation.compₗ (rootComorph I hred hT hα) (counit_rootComorph I hred hT hα) gaDer

lemma rootDer_apply (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) (a : A) :
    rootDer I hred hT hα a = gaDer (rootComorph I hred hT hα a) := rfl

lemma rootDer_mem_pointDerivationKill (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) :
    rootDer I hred hT hα ∈ pointDerivationKill (k := k) (rootSubgroupIdeal I hT α) := by
  intro a ha
  rw [rootDer_apply]
  change gaDer ((rootSubgroupBialgEquiv I hred hT hα).symm (Ideal.Quotient.mk _ a)) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero, map_zero]

lemma rootDer_mem_pdWeightSpace (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) :
    rootDer I hred hT hα ∈ pdWeightSpace I hT.isTorus α := by
  rw [← pointDerivationKill_rootSubgroupIdeal I hred hT hα]
  exact rootDer_mem_pointDerivationKill I hred hT hα

lemma rootDer_ne_zero (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) :
    rootDer I hred hT hα ≠ 0 := by
  intro h
  obtain ⟨a, ha⟩ := rootComorph_surjective I hred hT hα (GaHopf.X k)
  have h1 : rootDer I hred hT hα a = 1 := by
    rw [rootDer_apply, ha]
    exact (PointDerivation.gaEquiv k).apply_symm_apply 1
  rw [h] at h1
  exact zero_ne_one h1

omit [IsAlgClosed k] in
lemma counit_gaHopf_eq_aeval (p : GaHopf k) :
    Coalgebra.counit (R := k) p = GaHopf.aeval k (0 : k) p := rfl

/-- The derivative of a root point: for `d` a derivation at `e` and `x` with `e x = 0`,
`d (x_α(x)) = d(x) D_α`, and `e ∘ x_α(x) = 1`. -/
lemma convPost_rootPtGen_eq_one (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
    {R : Type u} [CommRing R] [Algebra k R] (e : R →ₐ[k] k) (x : R) (hx : e x = 0) :
    convPost k A e (rootPtGen I hred hT hα x) = 1 := by
  rw [IsDerAt.convPost_eq_one_iff]
  intro a
  change e (GaHopf.aeval k x (rootComorph I hred hT hα a)) = _
  rw [← counit_rootComorph I hred hT hα a, counit_gaHopf_eq_aeval, ← AlgHom.comp_apply]
  congr 1
  apply GaHopf.algHom_ext k
  rw [AlgHom.comp_apply, GaHopf.aeval_X, GaHopf.aeval_X, hx]

lemma IsDerAt.rootPtGen (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
    {R : Type u} [CommRing R] [Algebra k R] {e : R →ₐ[k] k} {d : R →ₗ[k] k} (hd : IsDerAt e d)
    (x : R) (hx : e x = 0) (a : A) :
    d ((rootPtGen I hred hT hα x).ofConv a) = d x * rootDer I hred hT hα a := by
  have he : ∀ p : GaHopf k, e (GaHopf.aeval k x p) = Coalgebra.counit (R := k) p := by
    intro p
    rw [counit_gaHopf_eq_aeval, ← AlgHom.comp_apply]
    congr 1
    apply GaHopf.algHom_ext k
    rw [AlgHom.comp_apply, GaHopf.aeval_X, GaHopf.aeval_X, hx]
  let Dg : PointDerivation k (GaHopf k) :=
    { toLinearMap := d ∘ₗ (GaHopf.aeval k x).toLinearMap
      leibniz := fun p q => by
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
        rw [hd, he, he] }
  have hDg : Dg = d x • gaDer := by
    apply (PointDerivation.gaEquiv k).injective
    rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
    change d (GaHopf.aeval k x (GaHopf.X k)) = _
    rw [GaHopf.aeval_X]
  have h1 := congrArg (fun D : PointDerivation k (GaHopf k) => D (rootComorph I hred hT hα a)) hDg
  change d (GaHopf.aeval k x (rootComorph I hred hT hα a)) = _
  exact h1

/-- **Derivative of the product map** (S2.d): for a derivation `d` of `R` at `e` with
`e(X_i) = 0`, `d ∘ (x_{α_1}(X_1) ⋯ x_{α_N}(X_N)) = ∑ d(X_i) D_{α_i}`. -/
lemma IsDerAt.prodPt (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {N : ℕ} (αs : Fin N → CharLattice k I)
    (hαs : ∀ i, αs i ∈ rootSet I hT.isTorus)
    {e : MvPolynomial (Fin N) k →ₐ[k] k} {d : MvPolynomial (Fin N) k →ₗ[k] k} (hd : IsDerAt e d)
    (he : ∀ i, e (MvPolynomial.X i) = 0) (a : A) :
    d ((prodPt I hred hT αs hαs).ofConv a) =
      ∑ i, d (MvPolynomial.X i) * rootDer I hred hT (hαs i) a := by
  rw [GroupScheme.prodPt, hd.listProd_ofFn _
    (fun i => convPost_rootPtGen_eq_one I hred hT (hαs i) e _ (he i))]
  exact Finset.sum_congr rfl fun i _ => hd.rootPtGen I hred hT (hαs i) _ (he i) a

end RootDer

/-! ### The cotangent space of `k[X_1, …, X_N]` at `0` -/

section MvCotangent

variable {k : Type u} [Field k] {N : ℕ}

/-- Evaluation at `0`, the identity of `𝔾ₐᴺ`. -/
noncomputable abbrev mvEval0 : MvPolynomial (Fin N) k →ₐ[k] k := MvPolynomial.aeval 0

/-- The ideal `𝔪' = (X_1, …, X_N)` of `0`. -/
noncomputable abbrev mvAugIdeal : Ideal (MvPolynomial (Fin N) k) := RingHom.ker (mvEval0 (k := k) (N := N) : MvPolynomial (Fin N) k →+* k)

lemma mvEval0_apply (p : MvPolynomial (Fin N) k) : mvEval0 p = p.coeff 0 := by
  rw [MvPolynomial.aeval_zero, Algebra.algebraMap_self, RingHom.id_apply]
  rfl

lemma mvEval0_X (i : Fin N) : mvEval0 (MvPolynomial.X i : MvPolynomial (Fin N) k) = 0 := by
  simp

/-- `p ↦ p - p(0)`. -/
noncomputable def mvProjAug : MvPolynomial (Fin N) k →ₗ[k] mvAugIdeal (k := k) (N := N) where
  toFun p := ⟨p - algebraMap k _ (mvEval0 p), by simp⟩
  map_add' p q := by
    apply Subtype.ext
    simp only [map_add, Submodule.coe_add]
    ring
  map_smul' r p := by
    apply Subtype.ext
    simp [Algebra.smul_def]
    ring

/-- The derivation at `0` attached to a linear functional on `𝔪'/𝔪'²`. -/
noncomputable def derOfCot (f : (mvAugIdeal (k := k) (N := N)).Cotangent →ₗ[k] k) :
    MvPolynomial (Fin N) k →ₗ[k] k :=
  f ∘ₗ ((mvAugIdeal (k := k) (N := N)).toCotangent.restrictScalars k) ∘ₗ mvProjAug

lemma derOfCot_apply_of_mem (f : (mvAugIdeal (k := k) (N := N)).Cotangent →ₗ[k] k)
    {p : MvPolynomial (Fin N) k} (hp : p ∈ mvAugIdeal (k := k) (N := N)) :
    derOfCot f p = f ((mvAugIdeal (k := k) (N := N)).toCotangent ⟨p, hp⟩) := by
  have h0 : mvEval0 p = 0 := hp
  have : mvProjAug p = ⟨p, hp⟩ := by
    apply Subtype.ext
    change p - algebraMap k _ (mvEval0 p) = p
    rw [h0, map_zero, sub_zero]
  change f ((mvAugIdeal (k := k) (N := N)).toCotangent (mvProjAug p)) = _
  rw [this]

lemma isDerAt_derOfCot (f : (mvAugIdeal (k := k) (N := N)).Cotangent →ₗ[k] k) :
    IsDerAt mvEval0 (derOfCot f) := by
  intro a b
  set cot := (mvAugIdeal (k := k) (N := N)).toCotangent.restrictScalars k
  have key : cot (mvProjAug (a * b)) =
      mvEval0 a • cot (mvProjAug b) + mvEval0 b • cot (mvProjAug a) := by
    rw [← map_smul cot, ← map_smul cot, ← map_add, ← sub_eq_zero, ← map_sub]
    change (mvAugIdeal (k := k) (N := N)).toCotangent _ = 0
    rw [Ideal.toCotangent_eq_zero]
    have : ((mvProjAug (a * b) - (mvEval0 a • mvProjAug b + mvEval0 b • mvProjAug a) :
        mvAugIdeal (k := k) (N := N)) : MvPolynomial (Fin N) k) =
        (mvProjAug a : MvPolynomial (Fin N) k) * mvProjAug b := by
      change (a * b - algebraMap k _ (mvEval0 (a * b))) -
          (mvEval0 a • (b - algebraMap k _ (mvEval0 b)) +
            mvEval0 b • (a - algebraMap k _ (mvEval0 a))) =
        (a - algebraMap k _ (mvEval0 a)) * (b - algebraMap k _ (mvEval0 b))
      simp only [map_mul, Algebra.smul_def]
      ring
    rw [this, pow_two]
    exact Ideal.mul_mem_mul (mvProjAug a).2 (mvProjAug b).2
  change f (cot (mvProjAug (a * b))) = _
  rw [key, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  change _ = mvEval0 a * f (cot (mvProjAug b)) + f (cot (mvProjAug a)) * mvEval0 b
  ring

/-- A derivation at `0` vanishing on the variables is zero. -/
lemma IsDerAt.eq_zero_of_X {d : MvPolynomial (Fin N) k →ₗ[k] k} (hd : IsDerAt mvEval0 d)
    (hX : ∀ i, d (MvPolynomial.X i) = 0) (p : MvPolynomial (Fin N) k) : d p = 0 := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [← MvPolynomial.algebraMap_eq]; exact hd.map_algebraMap r
  | add p q hp hq => rw [map_add, hp, hq, add_zero]
  | mul_X p i hp => rw [hd, hp, hX, mvEval0_X]; ring

end MvCotangent

/-! ### S2.d and S2.e -/

section ProductIso

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k]

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
lemma PointDerivation.sum_smul_apply {κ : Type*} (s : Finset κ) (c : κ → k)
    (D : κ → PointDerivation k A) (a : A) :
    (∑ i ∈ s, c i • D i) a = ∑ i ∈ s, c i * D i a := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    rfl

/-- The weight space of a root is spanned by the root derivation. -/
theorem pdWeightSpace_eq_span_rootDer (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) :
    pdWeightSpace I hT.isTorus α = k ∙ rootDer I hred hT hα := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact rootDer_mem_pdWeightSpace I hred hT hα
  · rw [finrank_span_singleton (rootDer_ne_zero I hred hT hα),
      ← pointDerivationKill_rootSubgroupIdeal I hred hT hα,
      finrank_pointDerivationKill_rootSubgroupIdeal I hred hT hα]

/-- The root derivations of distinct roots are linearly independent. -/
theorem linearIndependent_rootDer (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {N : ℕ} (αs : Fin N → CharLattice k I)
    (hαs : ∀ i, αs i ∈ rootSet I hT.isTorus) (hinj : Function.Injective αs) :
    LinearIndependent k fun i => rootDer I hred hT (hαs i) :=
  ((iSupIndep_pdWeightSpace I hT.isTorus).comp hinj).linearIndependent _
    (fun i => rootDer_mem_pdWeightSpace I hred hT (hαs i))
    (fun i => rootDer_ne_zero I hred hT (hαs i))

/-- **S2.d (Lie algebra form).** If `α_1, …, α_N` lists each root with `⟨α, λ⟩ > 0` exactly once,
then `D_{α_1}, …, D_{α_N}` span `Lie U_G(λ)` (and are a basis, by `linearIndependent_rootDer`). -/
theorem pointDerivationKill_dynamicUnipotentIdeal_eq_span_rootDer
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)
    {N : ℕ} (αs : Fin N → CharLattice k I) (h : IsPosRootFamily hT c hc αs)
    (hall : ∀ β ∈ rootSet I hT.isTorus, 0 < cocharLatticeOf I c hc β → ∃ i, αs i = β) :
    pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c) =
      Submodule.span k (Set.range fun i => rootDer I hred hT (h i).1) := by
  rw [pointDerivationKill_dynamicUnipotentIdeal_eq_iSup I hT.isTorus c hc]
  apply le_antisymm
  · refine iSup₂_le fun β hβ => ?_
    by_cases hb : pdWeightSpace I hT.isTorus β = ⊥
    · rw [hb]; exact bot_le
    have hβr : β ∈ rootSet I hT.isTorus := ⟨fun h0 => by subst h0; simp at hβ, hb⟩
    obtain ⟨i, rfl⟩ := hall β hβr hβ
    rw [pdWeightSpace_eq_span_rootDer I hred hT (h i).1]
    exact Submodule.span_mono (Set.singleton_subset_iff.2 ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_iSup_of_mem (αs i) (Submodule.mem_iSup_of_mem (h i).2
      (rootDer_mem_pdWeightSpace I hred hT (h i).1))

theorem finrank_pointDerivationKill_dynamicUnipotentIdeal
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)
    {N : ℕ} (αs : Fin N → CharLattice k I) (h : IsPosRootFamily hT c hc αs)
    (hinj : Function.Injective αs)
    (hall : ∀ β ∈ rootSet I hT.isTorus, 0 < cocharLatticeOf I c hc β → ∃ i, αs i = β) :
    Module.finrank k (pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c)) = N := by
  rw [pointDerivationKill_dynamicUnipotentIdeal_eq_span_rootDer I hred hT c hc αs h hall,
    finrank_span_eq_card (linearIndependent_rootDer I hred hT αs (fun i => (h i).1) hinj),
    Fintype.card_fin]

lemma mvEval0_prodComorph (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)
    {N : ℕ} (αs : Fin N → CharLattice k I) (h : IsPosRootFamily hT c hc αs)
    (b : A ⧸ dynamicUnipotentIdeal k A c) :
    mvEval0 (prodComorph I hred hT c hc αs h b) = Coalgebra.counit (R := k) b := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [prodComorph_mk, Bialgebra.Quotient.counit_mk]
  have : convPost k A mvEval0 (prodPt I hred hT αs fun i => (h i).1) = 1 := by
    rw [GroupScheme.prodPt, map_list_prod]
    exact List.prod_eq_one fun x hx => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hg
      exact convPost_rootPtGen_eq_one I hred hT (h i).1 _ _ (mvEval0_X i)
  exact (IsDerAt.convPost_eq_one_iff _).1 this a

/-- **S2.d (cotangent form).** If `x_j` generate `k[U_G(λ)]`, then the classes of `μ*(x_j)` span
the cotangent space `𝔪'/𝔪'²` of `k[X_1, …, X_N]` at `0`. -/
theorem span_cotangent_prodComorph (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)
    {N : ℕ} (αs : Fin N → CharLattice k I) (h : IsPosRootFamily hT c hc αs)
    (hinj : Function.Injective αs) {κ : Type*} (x : κ → A ⧸ dynamicUnipotentIdeal k A c)
    (hx : Algebra.adjoin k (Set.range x) = ⊤)
    (hxm : ∀ j, prodComorph I hred hT c hc αs h (x j) ∈ mvAugIdeal (k := k) (N := N)) :
    Submodule.span k (Set.range fun j => (mvAugIdeal (k := k) (N := N)).toCotangent
      ⟨prodComorph I hred hT c hc αs h (x j), hxm j⟩) = ⊤ := by
  by_contra hne
  obtain ⟨f, hf0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  set φ := prodComorph I hred hT c hc αs h
  set d := derOfCot f
  have hd : IsDerAt mvEval0 d := isDerAt_derOfCot f
  have hB : ∀ b, d (φ b) = 0 := by
    intro b
    have hb : b ∈ Algebra.adjoin k (Set.range x) := hx ▸ Algebra.mem_top
    induction hb using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      rw [derOfCot_apply_of_mem f (hxm j)]
      exact hle (Submodule.subset_span ⟨j, rfl⟩)
    | algebraMap r => rw [AlgHom.commutes]; exact hd.map_algebraMap r
    | add y z _ _ hy hz => rw [map_add, map_add, hy, hz, add_zero]
    | mul y z _ _ hy hz => rw [map_mul, hd, hy, hz]; ring
  have hsum : ∀ a : A, ∑ i, d (MvPolynomial.X i) * rootDer I hred hT (h i).1 a = 0 := by
    intro a
    rw [← hd.prodPt I hred hT αs (fun i => (h i).1) mvEval0_X a]
    have := hB (Ideal.Quotient.mk _ a)
    rwa [prodComorph_mk] at this
  have hcoef : ∀ i, d (MvPolynomial.X i) = 0 := by
    have h0 : ∑ i, d (MvPolynomial.X i) • rootDer I hred hT (h i).1 = 0 := by
      ext a
      rw [PointDerivation.sum_smul_apply]
      exact hsum a
    exact Fintype.linearIndependent_iff.1
      (linearIndependent_rootDer I hred hT αs (fun i => (h i).1) hinj) _ h0
  have hdz := hd.eq_zero_of_X hcoef
  apply hf0
  ext v
  obtain ⟨⟨p, hp⟩, rfl⟩ := Ideal.toCotangent_surjective _ v
  rw [← derOfCot_apply_of_mem f hp]
  exact hdz p

attribute [local instance] MvPolynomial.weightedGradedAlgebra

omit [IsAlgClosed k] in
lemma decompose_weighted_zero {N : ℕ} {w : Fin N → ℕ} (hw : ∀ i, w i ≠ 0)
    (b : MvPolynomial (Fin N) k) :
    (DirectSum.decompose (MvPolynomial.weightedHomogeneousSubmodule k w) b 0 :
      MvPolynomial (Fin N) k) = MvPolynomial.C (b.coeff 0) := by
  rw [← MvPolynomial.weightedHomogeneousComponent_zero b hw]
  exact MvPolynomial.weightedDecomposition.decompose'_apply k w b 0

/-- **S2.e (surjectivity).** -/
theorem prodComorph_surjective (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)
    {N : ℕ} (αs : Fin N → CharLattice k I) (h : IsPosRootFamily hT c hc αs)
    (hinj : Function.Injective αs) :
    Function.Surjective (prodComorph I hred hT c hc αs h) := by
  classical
  set φ := prodComorph I hred hT c hc αs h
  set w := posWeight I c hc αs
  have hw : ∀ i, w i ≠ 0 := fun i => by
    change (cocharLatticeOf I c hc (αs i)).toNat ≠ 0
    rw [Ne, Int.toNat_eq_zero]
    exact not_le.2 (h i).2
  obtain ⟨deg, x, hdeg, hx, hbij⟩ := exists_algEquiv_mvPolynomial_dynamicUnipotent (A := A) c
  have hxtop : Algebra.adjoin k (Set.range x) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top]; exact hbij.2
  have hxm : ∀ j, φ (x j) ∈ mvAugIdeal (k := k) (N := N) := fun j => by
    change mvEval0 (φ (x j)) = 0
    rw [mvEval0_prodComorph]
    exact counit_of_mem_uniGradeSubmodule c (hdeg j).ne' (hx j)
  have hspan := span_cotangent_prodComorph I hred hT c hc αs h hinj x hxtop hxm
  have hadj := adjoin_eq_top_of_cotangent (MvPolynomial.weightedHomogeneousSubmodule k w)
    (mvAugIdeal (k := k) (N := N))
    (fun b hb => ⟨b.coeff 0, by
      rw [MvPolynomial.algebraMap_eq, ← decompose_weighted_zero hw b,
        DirectSum.decompose_of_mem_same _ hb]⟩)
    (fun b hb => by
      rw [decompose_weighted_zero hw b, ← mvEval0_apply]
      have : mvEval0 b = 0 := hb
      rw [this, map_zero])
    (fun n hn b hb => by
      change mvEval0 b = 0
      rw [mvEval0_apply]
      by_contra hne
      have := ((MvPolynomial.mem_weightedHomogeneousSubmodule k w n b).1 hb) hne
      simp at this
      omega)
    (fun j => φ (x j)) deg
    (fun j => prodComorph_mem_weightedHomogeneousSubmodule I hred hT c hc αs h (hx j))
    hxm hspan
  rw [← AlgHom.range_eq_top, eq_top_iff, ← hadj, Algebra.adjoin_le_iff]
  rintro _ ⟨j, rfl⟩
  exact ⟨x j, rfl⟩

/-- **S2.e.** `μ* : k[U_G(λ)] → k[X_1, …, X_N]` is bijective when `α_1, …, α_N` lists each root
with `⟨α, λ⟩ > 0` exactly once: the product map `U_{α_1} × ⋯ × U_{α_N} → U_G(λ)` is an
isomorphism. -/
theorem prodComorph_bijective (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)
    {N : ℕ} (αs : Fin N → CharLattice k I) (h : IsPosRootFamily hT c hc αs)
    (hinj : Function.Injective αs)
    (hall : ∀ β ∈ rootSet I hT.isTorus, 0 < cocharLatticeOf I c hc β → ∃ i, αs i = β) :
    Function.Bijective (prodComorph I hred hT c hc αs h) := by
  set B := A ⧸ dynamicUnipotentIdeal k A c
  set φ := prodComorph I hred hT c hc αs h
  have hsurj := prodComorph_surjective I hred hT c hc αs h hinj
  have _ : Algebra.FiniteType k B :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  have _ : _root_.IsReduced B := isReduced_dynamicUnipotent c
  have _ : IsDomain B := isDomain_dynamicUnipotent c
  refine ⟨?_, hsurj⟩
  have hker_top : RingHom.ker (φ : B →+* MvPolynomial (Fin N) k) ≠ ⊤ := by
    intro h'
    have h1 : (1 : B) ∈ RingHom.ker (φ : B →+* MvPolynomial (Fin N) k) := h' ▸ Submodule.mem_top
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  have hdim : algDim (B ⧸ RingHom.ker (φ : B →+* MvPolynomial (Fin N) k)) = algDim B := by
    rw [algDim_eq_of_ringEquiv (Ideal.quotientKerAlgEquivOfSurjective hsurj).toRingEquiv,
      algDim_mvPolynomial, ← algDim_eq_finrank_pointDerivation (k := k),
      (pointDerivationQuotEquiv (k := k) (dynamicUnipotentIdeal k A c)).finrank_eq,
      finrank_pointDerivationKill_dynamicUnipotentIdeal I hred hT c hc αs h hinj hall]
  have hbot := eq_bot_of_algDim_quotient_eq (k := k) hker_top hdim
  exact (injective_iff_map_eq_zero φ).2 fun p hp =>
    (Ideal.mem_bot.1 (hbot ▸ (RingHom.mem_ker.2 hp : p ∈ RingHom.ker (φ : B →+* MvPolynomial (Fin N) k))))

/-- `x_{α_1}(a_1) ⋯ x_{α_N}(a_N)` is the specialisation `X ↦ a` of the generic product. -/
lemma list_prod_rootPt_eq_convPost (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {N : ℕ} (αs : Fin N → CharLattice k I)
    (hαs : ∀ i, αs i ∈ rootSet I hT.isTorus) (a : Fin N → k) :
    (List.ofFn fun i => rootPt I hred hT (hαs i) (a i)).prod =
      convPost k A (MvPolynomial.aeval a) (prodPt I hred hT αs hαs) := by
  rw [GroupScheme.prodPt, map_list_prod, List.map_ofFn]
  congr 1
  refine congrArg List.ofFn (funext fun i => ?_)
  rw [Function.comp_apply, convPost_rootPtGen, MvPolynomial.aeval_X, rootPtGen_eq_rootPt]

/-- **S2.e (`k`-points).** Every `u ∈ U_G(λ)(k)` is `x_{α_1}(a_1) ⋯ x_{α_N}(a_N)` for a unique
`a ∈ kᴺ`, when `α_1, …, α_N` lists each root with `⟨α, λ⟩ > 0` exactly once. -/
theorem existsUnique_prodPt_eq (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)
    {N : ℕ} (αs : Fin N → CharLattice k I) (h : IsPosRootFamily hT c hc αs)
    (hinj : Function.Injective αs)
    (hall : ∀ β ∈ rootSet I hT.isTorus, 0 < cocharLatticeOf I c hc β → ∃ i, αs i = β)
    (u : WithConv (A →ₐ[k] k)) (hu : KillsIdeal k A (dynamicUnipotentIdeal k A c) u) :
    ∃! a : Fin N → k, (List.ofFn fun i => rootPt I hred hT (h i).1 (a i)).prod = u := by
  set φ := prodComorph I hred hT c hc αs h
  have hbij := prodComorph_bijective I hred hT c hc αs h hinj hall
  let e := AlgEquiv.ofBijective φ hbij
  let ub : A ⧸ dynamicUnipotentIdeal k A c →ₐ[k] k := Ideal.Quotient.liftₐ _ u.ofConv hu
  have key : ∀ a : Fin N → k, ∀ a' : A,
      (convPost k A (MvPolynomial.aeval a) (prodPt I hred hT αs fun i => (h i).1)).ofConv a' =
        MvPolynomial.aeval a (φ (Ideal.Quotient.mk _ a')) := fun a a' => by
    rw [convPost_ofConv_apply, prodComorph_mk]
  refine ⟨fun i => ub (e.symm (MvPolynomial.X i)), ?_, ?_⟩
  · simp only
    rw [list_prod_rootPt_eq_convPost]
    have hcomp : MvPolynomial.aeval (fun i => ub (e.symm (MvPolynomial.X i))) =
        ub.comp (e.symm : MvPolynomial (Fin N) k →ₐ[k] _) := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [MvPolynomial.aeval_X]
      rfl
    apply WithConv.ofConv_injective
    ext a'
    rw [key, hcomp, AlgHom.comp_apply]
    change ub (e.symm (e (Ideal.Quotient.mk _ a'))) = u.ofConv a'
    rw [AlgEquiv.symm_apply_apply]
    rfl
  · intro b hb
    rw [list_prod_rootPt_eq_convPost] at hb
    funext i
    obtain ⟨y, hy⟩ := hbij.2 (MvPolynomial.X i)
    obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective y
    have h1 := congrArg (fun v : WithConv (A →ₐ[k] k) => v.ofConv a') hb
    rw [key, hy, MvPolynomial.aeval_X] at h1
    rw [h1]
    change u.ofConv a' = ub (e.symm (MvPolynomial.X i))
    rw [← hy]
    change u.ofConv a' = ub (e.symm (e (Ideal.Quotient.mk _ a')))
    rw [AlgEquiv.symm_apply_apply]
    rfl

end ProductIso

end GroupScheme

end AlgebraicGeometry
