import AlgGroups.Structure.Lie.Weights
import AlgGroups.Structure.CocharImage
import AlgGroups.Structure.RootDatum.CartanSubmatrix
import AlgGroups.Structure.RootDatumBridge

/-!
# Weight spaces, cocharacters and characters under a homomorphism

Let `f : A →ₐc[k] A'` be the comorphism of a homomorphism of affine group schemes
`π : Spec A' → Spec A`.  This file records how the weight-space machinery behaves under `π`.

## Main results

* `ext_torusWeightProj`, `exists_cocharLattice_ne_zero`, `pdWeightSpace_eq_iInf_dynWeightSpace`:
  a derivation is determined by its weight components for a torus, and
  `𝔤_χ = ⋂_γ 𝔤(γ, ⟨χ, γ⟩)` over the cocharacters `γ` through `T`.
* `charLatticeRes`: restriction of characters `X(T) → X(T')`, `χ ↦ χ ∘ π`, when `π(T') ≤ T`.
* `cocharAlg_map`, `dynCoeff_map`, `pdWeightProj_map`: the comorphism of `π ∘ τ` is
  `cocharAlg τ ∘ f`, and `dπ` intertwines the weight projections of `τ` and of `π ∘ τ`.
* `cocharFactorsThrough_map`, `cocharLatticeOf_map`: the class of `π ∘ τ` in `Y(T)` is the class of
  `τ` composed with `charLatticeRes`.
* `Ad_apply_Ad_inv`: `Ad g (Ad g⁻¹ v) = v`.
* `eq_zero_of_map_eq_zero_of_mem_dynWeightSpace`: `dπ` is injective on each nonzero weight space of
  a cocharacter of `T'`, given that it maps root spaces injectively into root spaces.
* `exists_cochar_apply_root_eq_det_smul_rootCoeff`: for a base of a reductive group, the cocharacter
  `Σ_j adj(K)_{jβ} α_j^∨` pairs with a root `α` to `det K · n_β(α)`.
-/

open CategoryTheory AlgebraicGeometry RootPairing WithConv
open scoped MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

section TorusComponents

open PointDerivation

variable {A : Type u} [CommRing A] [HopfAlgebra k A]

/-! ### Torus weight components -/

section Ext

variable [Algebra.FiniteType k A]
variable (I : Ideal A) [I.IsHopfIdeal k] (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))

/-- A derivation is determined by its weight components for a torus. -/
lemma ext_torusWeightProj {D E : PointDerivation k A}
    (h : ∀ α, torusWeightProj I hT α D = torusWeightProj I hT α E) : D = E := by
  obtain ⟨S, hS⟩ := exists_finset_torusWeightProj_eq_zero I hT
  rw [← torusWeightProj_sum I hT hS D, ← torusWeightProj_sum I hT hS E]
  exact Finset.sum_congr rfl fun α _ => h α

omit [Algebra.FiniteType k A] in
/-- `X(T)` separates points by `Y(T)`. -/
lemma exists_cocharLattice_ne_zero [IsDomain (A ⧸ I)]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))) {x : CharLattice k I}
    (hx : x ≠ 0) : ∃ y : CocharLattice k I, y x ≠ 0 := by
  have : Module.Free ℤ (CharLattice k I) := free_charLattice I hT
  let b := Module.Free.chooseBasis ℤ (CharLattice k I)
  have : b.repr x ≠ 0 := fun h => hx (b.repr.injective (h.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp this
  exact ⟨(b.coord i).toAddMonoidHom, by simpa using hi⟩

/-- `𝔤_χ = ⋂_γ 𝔤(γ, ⟨χ, γ⟩)`, over the cocharacters `γ` through `T`. -/
theorem pdWeightSpace_eq_iInf_dynWeightSpace [IsDomain (A ⧸ I)]
    (χ : CharLattice k I) :
    pdWeightSpace I hT χ = ⨅ (γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
      (h : CocharFactorsThrough I γ), dynWeightSpace γ (cocharLatticeOf I γ h χ) := by
  classical
  apply le_antisymm
  · intro D hD
    simp only [Submodule.mem_iInf]
    intro γ h
    rw [mem_dynWeightSpace_iff]
    refine ext_torusWeightProj I hT fun α => ?_
    rw [torusWeightProj_pdWeightProj I hT γ h]
    by_cases hα : α = χ
    · rw [ite_eq_left (by rw [hα])]
    · rw [torusWeightProj_eq_zero_of_mem_pdWeightSpace I hT hα hD]
      split_ifs <;> rfl
  · intro D hD
    simp only [Submodule.mem_iInf] at hD
    rw [mem_pdWeightSpace_iff]
    refine ext_torusWeightProj I hT fun α => ?_
    rw [torusWeightProj_comp]
    by_cases hα : α = χ
    · rw [ite_eq_left hα, hα]
    · rw [ite_eq_right hα]
      have hne : α - χ ≠ 0 := sub_ne_zero.mpr hα
      obtain ⟨y, hy⟩ := exists_cocharLattice_ne_zero I hT hne
      obtain ⟨γ, hγ, hγy⟩ := exists_cocharLatticeOf_eq I hT y
      have hD' := (mem_dynWeightSpace_iff _ _ _).mp (hD γ hγ)
      rw [← hD', torusWeightProj_pdWeightProj I hT γ hγ, ite_eq_right]
      intro h
      apply hy
      rw [← hγy, map_sub, h, sub_self]

end Ext

end TorusComponents

/-! ### Maps of weight spaces -/

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable {A' : Type u} [CommRing A'] [HopfAlgebra k A'] [Algebra.FiniteType k A'] [IsDomain A']

/-- Restriction of characters `X(T) → X(T')`, `χ ↦ χ ∘ π`, along the group-scheme homomorphism
`π : Spec A' → Spec A` with comorphism the bialgebra map `f : A →ₐc[k] A'`, when `π(T') ≤ T`,
i.e. `f(I) ⊆ I'`. -/
noncomputable def charLatticeRes {A' : Type u} [CommRing A'] [HopfAlgebra k A']
    (f : A →ₐc[k] A') (I : Ideal A) [I.IsHopfIdeal k] (I' : Ideal A') [I'.IsHopfIdeal k]
    (hle : I ≤ I'.comap f) : CharLattice k I →+ CharLattice k I' :=
  let φ : (A ⧸ I) →ₐc[k] (A' ⧸ I') :=
    quotLiftBialgHom I ((Bialgebra.Quotient.mkBialgHom (R := k) I').comp f)
      (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hle ha))
  { toFun := fun x => Additive.ofMul (groupLikeMap φ (Additive.toMul x))
    map_zero' := congrArg Additive.ofMul (map_one (groupLikeMap φ))
    map_add' := fun _ _ => congrArg Additive.ofMul (map_mul (groupLikeMap φ) _ _) }


section Bridges

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] [Algebra.FiniteType k A']
  [IsDomain A'] in
/-- **Bridge (1).** The comorphism of `π ∘ τ` is `cocharAlg τ ∘ f`. -/
lemma cocharAlg_map (f : A →ₐc[k] A') (τ : Cocharacter k ((Spec ↧A').asOver (Spec ↧k))) :
    cocharAlg k (Cocharacter.map k (ofBialgHom f) τ) = (cocharAlg k τ).comp (f : A →ₐ[k] A') := by
  have := τ.isMonHom
  unfold cocharAlg
  have : (Cocharacter.map k (ofBialgHom f) τ).hom =
    Spec.mapMulEquiv (WithConv.toConv ((Spec.mapMulEquiv.symm τ.hom).ofConv.comp
      (f : A →ₐ[k] A'))) := by
    apply Over.OverMorphism.ext
    have h1 : τ.hom = Spec.mapMulEquiv (Spec.mapMulEquiv.symm τ.hom) := by simp
    change (τ.hom ≫ ofBialgHom f).left = _
    conv_lhs => rw [h1]
    rw [Over.comp_left, ofBialgHom_left]
    erw [← Spec.map_comp]
    rfl
  rw [this, MulEquiv.symm_apply_apply]

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] [Algebra.FiniteType k A']
  [IsDomain A'] in
private lemma pointsPullHom_orbitHom_map (f : A →ₐc[k] A')
    (τ : Cocharacter k ((Spec ↧A').asOver (Spec ↧k))) (T : Type u) [CommRing T] [Algebra k T]
    (g : WithConv (A' →ₐ[k] T)) :
    pointsPullHom f (GmHopf T) (orbitHom k T τ g) =
      orbitHom k T (Cocharacter.map k (ofBialgHom f) τ) (pointsPullHom f T g) := by
  dsimp only [orbitHom, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [map_mul, map_mul, map_inv]
  have hchar : pointsPullHom f (GmHopf T) (cocharT k T τ) =
      cocharT k T (Cocharacter.map k (ofBialgHom f) τ) := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    change laurentMap k (Algebra.ofId k T) (cocharAlg k τ (f a)) =
      laurentMap k (Algebra.ofId k T) (cocharAlg k (Cocharacter.map k (ofBialgHom f) τ) a)
    rw [cocharAlg_map]; rfl
  have hconst : pointsPullHom f (GmHopf T) (convPost k A' (laurentConst k T) g) =
      convPost k A (laurentConst k T) (pointsPullHom f T g) := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    rw [pointsPullHom_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply,
      pointsPullHom_ofConv_apply]
  rw [hchar, hconst]

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] [Algebra.FiniteType k A']
  [IsDomain A'] in
/-- **Bridge (2).** `f (dynCoeff (π ∘ τ) n a) = dynCoeff τ n (f a)`. -/
lemma dynCoeff_map (f : A →ₐc[k] A') (τ : Cocharacter k ((Spec ↧A').asOver (Spec ↧k)))
    (n : ℤ) (a : A) :
    f (dynCoeff k (Cocharacter.map k (ofBialgHom f) τ) n a) = dynCoeff k τ n (f a) := by
  have h := pointsPullHom_orbitHom_map f τ A' (WithConv.toConv (AlgHom.id k A'))
  have h2 : ((pointsPullHom f (GmHopf A') (orbitHom k A' τ
      (WithConv.toConv (AlgHom.id k A')))).ofConv a).coeff n =
      ((orbitHom k A' (Cocharacter.map k (ofBialgHom f) τ) (pointsPullHom f A'
        (WithConv.toConv (AlgHom.id k A')))).ofConv a).coeff n := by rw [h]
  rw [pointsPullHom_ofConv_apply, orbitHom_coeff, orbitHom_coeff,
    pointsPullHom_ofConv_apply] at h2
  exact h2.symm

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] [Algebra.FiniteType k A']
  [IsDomain A'] in
/-- **Bridge (2').** `dπ ∘ pdWeightProj τ n = pdWeightProj (π ∘ τ) n ∘ dπ`. -/
lemma pdWeightProj_map (f : A →ₐc[k] A') (τ : Cocharacter k ((Spec ↧A').asOver (Spec ↧k)))
    (n : ℤ) (D : PointDerivation k A') :
    PointDerivation.map f (pdWeightProj τ n D) =
      pdWeightProj (Cocharacter.map k (ofBialgHom f) τ) n (PointDerivation.map f D) := by
  ext a
  rw [PointDerivation.map_apply, pdWeightProj_apply, pdWeightProj_apply,
    PointDerivation.map_apply, dynCoeff_map]

variable {I_T : Ideal A} [I_T.IsHopfIdeal k] {I' : Ideal A'} [I'.IsHopfIdeal k]

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] [Algebra.FiniteType k A']
  [IsDomain A'] [I_T.IsHopfIdeal k] [I'.IsHopfIdeal k] in
lemma cocharFactorsThrough_map {f : A →ₐc[k] A'} (hle : I_T ≤ I'.comap f)
    {τ : Cocharacter k ((Spec ↧A').asOver (Spec ↧k))} (hτ : CocharFactorsThrough I' τ) :
    CocharFactorsThrough I_T (Cocharacter.map k (ofBialgHom f) τ) := by
  intro a ha
  rw [cocharAlg_map]
  exact hτ _ (hle ha)

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] [Algebra.FiniteType k A']
  [IsDomain A'] in
/-- **Bridge (3).** The class of `π ∘ τ` in `Y(T)` is `(class of τ) ∘ res`. -/
theorem cocharLatticeOf_map {f : A →ₐc[k] A'} (hle : I_T ≤ I'.comap f)
    {τ : Cocharacter k ((Spec ↧A').asOver (Spec ↧k))} (hτ : CocharFactorsThrough I' τ) :
    cocharLatticeOf I_T (Cocharacter.map k (ofBialgHom f) τ) (cocharFactorsThrough_map hle hτ) =
      (cocharLatticeOf I' τ hτ).comp (charLatticeRes f I_T I' hle) := by
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (Additive.toMul x).val
  have h1 := cocharQuot_groupLike I_T _ (cocharFactorsThrough_map hle hτ) (Additive.toMul x)
  have h2 := cocharQuot_groupLike I' τ hτ (Additive.toMul (charLatticeRes f I_T I' hle x))
  rw [← ha, cocharQuot_mk, cocharAlg_map] at h1
  have h3 : (Additive.toMul (charLatticeRes f I_T I' hle x)).val =
      Ideal.Quotient.mk I' (f a) := by
    change quotLiftBialgHom _ _ _ (Additive.toMul x).val = _
    rw [← ha]; rfl
  rw [h3, cocharQuot_mk] at h2
  exact AddMonoidAlgebra.single_left_injective one_ne_zero (h1.symm.trans h2)

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] [Algebra.FiniteType k A']
  [IsDomain A'] in
/-- `π(c(t)) = (π ∘ c)(t)`. -/
lemma kPointsPullHom_cocharEval_map (f : A →ₐc[k] A')
    (c : Cocharacter k ((Spec ↧A').asOver (Spec ↧k))) (lam : kˣ) :
    kPointsPullHom f (cocharEval (k := k) c lam) =
      cocharEval (k := k) (Cocharacter.map k (ofBialgHom f) c) lam := by
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
  change laurentEvalT (k := k) k lam (cocharAlg k c (f a)) =
    laurentEvalT (k := k) k lam (cocharAlg k (Cocharacter.map k (ofBialgHom f) c) a)
  rw [cocharAlg_map]; rfl

end Bridges

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
/-- `Ad g (Ad g⁻¹ v) = v`. -/
lemma Ad_apply_Ad_inv (g : WithConv (A →ₐ[k] k)) (v : PointDerivation k A) : Ad g (Ad g⁻¹ v) = v := by
  ext a
  change v (conjAlgEquiv g⁻¹ (conjAlgEquiv g a)) = v a
  rw [← AlgEquiv.trans_apply, ← conjAlgEquiv_mul_eq_trans, mul_inv_cancel, conjAlgEquiv_one']


section Inj

variable {I_T : Ideal A} [I_T.IsHopfIdeal k] [IsDomain (A ⧸ I_T)]
  {hT : IsTorus k ((Spec ↧(A ⧸ I_T)).asOver (Spec ↧k))}
  {I' : Ideal A'} [I'.IsHopfIdeal k] [IsDomain (A' ⧸ I')]
  {hT' : IsTorus k ((Spec ↧(A' ⧸ I')).asOver (Spec ↧k))}

omit [Algebra.FiniteType k A] [IsDomain A] [IsDomain (A ⧸ I_T)] in
/-- `dπ` is injective on a nonzero weight space of a cocharacter `ω̃` through `T̃`, if it maps
each root space of `T̃` injectively into a root space of `T`, via an injective map of roots. -/
theorem eq_zero_of_map_eq_zero_of_mem_dynWeightSpace {f : A →ₐc[k] A'}
    (φ : rootSet I' hT' → rootSet I_T hT) (hφ : Function.Injective φ)
    (hmaps : ∀ i' : rootSet I' hT', Set.MapsTo (PointDerivation.map f) (pdWeightSpace I' hT' i'.1)
      (pdWeightSpace I_T hT (φ i').1))
    (hinj : ∀ i' : rootSet I' hT', Set.InjOn (PointDerivation.map f) (pdWeightSpace I' hT' i'.1))
    (ω : Cocharacter k ((Spec ↧A').asOver (Spec ↧k))) (hω : CocharFactorsThrough I' ω)
    {m : ℤ} (hm : m ≠ 0) {x : PointDerivation k A'} (hx : x ∈ dynWeightSpace ω m)
    (h0 : PointDerivation.map f x = 0) : x = 0 := by
  classical
  obtain ⟨S, hS⟩ := exists_finset_torusWeightProj_eq_zero I' hT'
  set y : CharLattice k I' → PointDerivation k A' :=
    fun α => pdWeightProj ω m (torusWeightProj I' hT' α x) with hy_def
  have hy : ∀ α, y α = if m = cocharLatticeOf I' ω hω α then torusWeightProj I' hT' α x
      else 0 := by
    intro α
    have hle : pdWeightSpace I' hT' α ≤ dynWeightSpace ω (cocharLatticeOf I' ω hω α) := by
      rw [pdWeightSpace_eq_iInf_dynWeightSpace]
      exact iInf₂_le ω hω
    exact pdWeightProj_of_mem_dynWeightSpace
      (hle (torusWeightProj_mem_pdWeightSpace I' hT' α x)) m
  have hymem : ∀ α, y α ∈ pdWeightSpace I' hT' α := by
    intro α
    rw [hy]
    split_ifs
    · exact torusWeightProj_mem_pdWeightSpace I' hT' α x
    · exact Submodule.zero_mem _
  have hxsum : x = ∑ α ∈ S, y α := by
    have h1 := torusWeightProj_sum I' hT' hS x
    have h2 := (mem_dynWeightSpace_iff ω m x).mp hx
    rw [← h2, ← h1, map_sum]
  -- every `y α` vanishes
  have hyz : ∀ α, y α = 0 := by
    intro α
    by_cases hα : α ∈ rootSet I' hT'
    · let i' : rootSet I' hT' := ⟨α, hα⟩
      have hmap : PointDerivation.map f (y α) = 0 := by
        have := congrArg (torusWeightProj I_T hT (φ i').1) h0
        rw [hxsum, map_sum, map_sum, map_zero] at this
        by_cases hαS : α ∈ S
        · rw [Finset.sum_eq_single α] at this
          · rw [← this, (mem_pdWeightSpace_iff _ _ _ _).mp (hmaps i' (hymem α))]
          · intro β _ hβ
            by_cases hβr : β ∈ rootSet I' hT'
            · refine torusWeightProj_eq_zero_of_mem_pdWeightSpace I_T hT ?_
                (hmaps ⟨β, hβr⟩ (hymem β))
              intro he
              exact hβ (congrArg Subtype.val (hφ (Subtype.ext he.symm)))
            · have : y β = 0 := by
                have hb := hymem β
                simp only [rootSet, Set.mem_ofPred_eq, not_and, not_not] at hβr
                by_cases hβ0 : β = 0
                · subst hβ0; simp [hy, hm]
                · rw [hβr hβ0] at hb; exact (Submodule.mem_bot k).mp hb
              rw [this, map_zero, map_zero]
          · intro h; exact absurd hαS h
        · have : y α = 0 := by
            simp only [hy_def, hS x α hαS, map_zero]
          rw [this, map_zero]
      exact hinj i' (hymem α) (Submodule.zero_mem _) (by rw [hmap, map_zero])
    · have hb := hymem α
      simp only [rootSet, Set.mem_ofPred_eq, not_and, not_not] at hα
      by_cases hα0 : α = 0
      · subst hα0; simp [hy, hm]
      · rw [hα hα0] at hb; exact (Submodule.mem_bot k).mp hb
  rw [hxsum]
  exact Finset.sum_eq_zero fun α _ => hyz α

end Inj

section Omega

variable {I' : Ideal A'} [I'.IsHopfIdeal k] [IsDomain (A' ⧸ I')]
  {hred' : IsReductive k ((Spec ↧A').asOver (Spec ↧k))} {hT' : IsMaxTorusIdeal k A' I'}
  [Finite (rootSet I' hT'.isTorus)]

open Classical in
/-- A cocharacter `ω̃ = Σ_j adj(K)_{j β̃} α̃_j^∨` of `T̃` with `⟨α̃, ω̃⟩ = det K · n_{β̃}(α̃)`,
`K` the Cartan matrix of the base `b̃`. -/
theorem exists_cochar_apply_root_eq_det_smul_rootCoeff (bt : (reductiveRootDatum I' hred' hT').Base)
    (β : bt.support) :
    ∃ (ω : Cocharacter k ((Spec ↧A').asOver (Spec ↧k))) (hω : CocharFactorsThrough I' ω),
      ∀ i', cocharLatticeOf I' ω hω ((reductiveRootDatum I' hred' hT').root i') =
        bt.cartanMatrix.det * rootCoeff bt i' β := by
  classical
  obtain ⟨ω, hω, hy⟩ := exists_cocharLatticeOf_eq I' hT'.isTorus
    (∑ j : bt.support, bt.cartanMatrix.adjugate j β •
      (reductiveRootDatum I' hred' hT').coroot (j : rootSet I' hT'.isTorus))
  refine ⟨ω, hω, fun i' => ?_⟩
  rw [hy]
  have hK : ∀ l j : bt.support, (reductiveRootDatum I' hred' hT').coroot (j : rootSet I' hT'.isTorus)
      ((reductiveRootDatum I' hred' hT').root l) = bt.cartanMatrix l j := by
    intro l j
    rw [RootPairing.Base.cartanMatrix_eq_pairing]
    rfl
  rw [root_eq_sum_rootCoeff bt i']
  simp only [AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply, map_sum, map_zsmul,
    smul_eq_mul, hK]
  have : ∀ l : bt.support, ∑ j : bt.support, bt.cartanMatrix.adjugate j β * bt.cartanMatrix l j =
      (bt.cartanMatrix * bt.cartanMatrix.adjugate) l β := by
    intro l
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  simp only [this, Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp [mul_comm]

end Omega

end GroupScheme
end AlgebraicGeometry
