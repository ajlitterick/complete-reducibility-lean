import AlgGroups.Structure.RootSubgroups.Coordinate
import AlgGroups.Structure.MaximalTorus

/-!
# Comparison of the two notions of root

Setting of `AlgGroups.Structure.RootSubgroups.Coordinate`: `G = Spec A` connected reductive over
`k = k̄`, `T = Spec (A ⧸ I)` a maximal torus (as a closed subgroup scheme,
`ClosedSubgroupScheme.ofHopfIdeal k A I`; see `isMaxTorusIdeal_iff_isMaximalTorus`).  The library
has two notions of root: `rootSet I hT` (nonzero weights of `T` on `Lie G`, in `Structure/Roots`)
and `ClosedSubgroupScheme.IsRoot` (characters of `T` admitting a root subgroup `𝔾ₐ ⟶ G`, in
`Structure/MaximalTorus`).  This file shows that they agree.

## Main definitions and statements

* `charOf I α`: the character of `T` attached to `α ∈ X(T) = GroupLike (A ⧸ I)`
  (`charOf_bijective`).
* `conj_eq_iff_conv`: the condition `RootSubgroup.conj_eq` on `B`-points, as an identity in the
  convolution group `WithConv (A →ₐ[k] B)`.
* (S1.f) `conjConv_rootComorph`: `t · x_α(b) · t⁻¹ = x_α(α(t) b)` for all `B`-points, from the
  `k`-point version `torusPt_mul_rootPt_mul_inv` via the universal point with values in the
  reduced ring `(A ⧸ I)[X]`; `rootSubgroupOfMemRootSet`: the root subgroup `x_α : 𝔾ₐ ⟶ G`, and
  `isRoot_charOf_of_mem_rootSet`.
* (S1.g) `mem_rootSet_of_isRoot`: if `charOf I α` has a root subgroup `u`, then the differential
  `gaDiff u` of `u` is a nonzero vector of `Lie G` of weight `α` (conjugation by the universal
  point of `T`, `diagOrbitHom`), so `α ∈ rootSet`.
* `isRoot_charOf_iff_mem_rootSet`, `roots_eq_image_rootSet`: the two notions agree.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry

namespace GroupScheme

variable {k : Type u} [Field k]

section PointsDictionary

/-- Composition of `Spec`-points with a morphism of affine schemes over `Spec k`. -/
lemma mapMulEquiv_comp_eq {S S' B : Type u} [CommRing S] [CommRing S'] [CommRing B]
    [Bialgebra k S] [Bialgebra k S'] [Algebra k B] (f : WithConv (S →ₐ[k] B))
    (g : (Spec ↧S).asOver (Spec ↧k) ⟶ (Spec ↧S').asOver (Spec ↧k)) :
    Spec.mapMulEquiv f ≫ g = Spec.mapMulEquiv
      (WithConv.toConv (f.ofConv.comp ((Spec.mapMulEquiv (R := k) (S := S') (T := S)).symm g).ofConv)) := by
  obtain ⟨h, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := S') (T := S)).surjective g
  rw [MulEquiv.symm_apply_apply]
  ext1
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  rfl

/-- Composition of two `Spec`-points. -/
lemma mapMulEquiv_comp_mapMulEquiv {S S' B : Type u} [CommRing S] [CommRing S'] [CommRing B]
    [Bialgebra k S] [Bialgebra k S'] [Algebra k B] (f : WithConv (S →ₐ[k] B))
    (h : WithConv (S' →ₐ[k] S)) :
    Spec.mapMulEquiv f ≫ Spec.mapMulEquiv h =
      Spec.mapMulEquiv (WithConv.toConv (f.ofConv.comp h.ofConv)) := by
  rw [mapMulEquiv_comp_eq, MulEquiv.symm_apply_apply]

/-- `Ga.scale` on `Spec`-points. -/
lemma Ga_scale_mapMulEquiv {B : Type u} [CommRing B] [Algebra k B]
    (σ : WithConv (GmHopf k →ₐ[k] B)) (ξ : WithConv (GaHopf k →ₐ[k] B)) :
    Ga.scale k (Spec.mapMulEquiv σ) (Spec.mapMulEquiv ξ) =
      Spec.mapMulEquiv (WithConv.toConv
        (GaHopf.aeval k (σ.ofConv (LaurentPolynomial.T 1) * ξ.ofConv (GaHopf.X k)))) := by
  have h1 : ((Gm.affPointsEquiv k B (Spec.mapMulEquiv σ) : Bˣ) : B) =
      σ.ofConv (LaurentPolynomial.T 1) := by
    change ((Gm.pointsEquiv k B ((Spec.mapMulEquiv (R := k) (S := GmHopf k) (T := B)).symm
      (Spec.mapMulEquiv σ)) : Bˣ) : B) = _
    rw [MulEquiv.symm_apply_apply]; rfl
  have h2 : Ga.eval k (Spec.mapMulEquiv ξ) = ξ.ofConv (GaHopf.X k) := by
    change Multiplicative.toAdd (Ga.pointsEquiv k B ((Spec.mapMulEquiv (R := k) (S := GaHopf k)
      (T := B)).symm (Spec.mapMulEquiv ξ))) = _
    rw [MulEquiv.symm_apply_apply]; rfl
  unfold Ga.scale
  rw [h1, h2]
  rfl

end PointsDictionary

section ConjDictionary

variable {A : Type u} [CommRing A] [HopfAlgebra k A] (I : Ideal A) [I.IsHopfIdeal k]

/-- The comorphism `A → k[X]` of a morphism `𝔾ₐ ⟶ Spec A`. -/
noncomputable def gaComorph (u : Ga k ⟶ (Spec ↧A).asOver (Spec ↧k)) : A →ₐ[k] GaHopf k :=
  ((Spec.mapMulEquiv (R := k) (S := A) (T := GaHopf k)).symm u).ofConv

/-- The group-like element `χ(T) ∈ A ⧸ I` of a character `χ` of `Spec (A ⧸ I)`. -/
noncomputable def charElem (χ : Character k (ClosedSubgroupScheme.ofHopfIdeal k A I).carrier) :
    A ⧸ I :=
  ((Spec.mapMulEquiv (R := k) (S := GmHopf k) (T := A ⧸ I)).symm χ.hom).ofConv
    (LaurentPolynomial.T 1)

/-- **Dictionary.** The condition `RootSubgroup.conj_eq` at the `B`-points `t = Spec τ` of
`T = Spec (A ⧸ I)` and `x = Spec ξ` of `𝔾ₐ`, as an identity in `WithConv (A →ₐ[k] B)`. -/
lemma conj_eq_iff_conv (u : Ga k ⟶ (Spec ↧A).asOver (Spec ↧k))
    (χ : Character k (ClosedSubgroupScheme.ofHopfIdeal k A I).carrier)
    (B : Type u) [CommRing B] [Algebra k B]
    (τ : WithConv (A ⧸ I →ₐ[k] B)) (ξ : WithConv (GaHopf k →ₐ[k] B)) :
    ((Spec.mapMulEquiv τ ≫ (ClosedSubgroupScheme.ofHopfIdeal k A I).incl) *
        (Spec.mapMulEquiv ξ ≫ u) *
        (Spec.mapMulEquiv τ ≫ (ClosedSubgroupScheme.ofHopfIdeal k A I).incl)⁻¹ =
      Ga.scale k (Spec.mapMulEquiv τ ≫ χ.hom) (Spec.mapMulEquiv ξ) ≫ u) ↔
    (WithConv.toConv (τ.ofConv.comp (Ideal.Quotient.mkₐ k I)) *
        WithConv.toConv (ξ.ofConv.comp (gaComorph u)) *
        (WithConv.toConv (τ.ofConv.comp (Ideal.Quotient.mkₐ k I)))⁻¹ =
      WithConv.toConv ((GaHopf.aeval k (τ.ofConv (charElem I χ) * ξ.ofConv (GaHopf.X k))).comp
        (gaComorph u))) := by
  have hincl : (ClosedSubgroupScheme.ofHopfIdeal k A I).incl =
      Spec.mapMulEquiv (WithConv.toConv (Ideal.Quotient.mkₐ k I)) := rfl
  have hu : u = Spec.mapMulEquiv (WithConv.toConv (gaComorph u)) :=
    ((Spec.mapMulEquiv (R := k) (S := A) (T := GaHopf k)).apply_symm_apply u).symm
  have hχ : χ.hom = Spec.mapMulEquiv ((Spec.mapMulEquiv (R := k) (S := GmHopf k)
      (T := A ⧸ I)).symm χ.hom) :=
    ((Spec.mapMulEquiv (R := k) (S := GmHopf k) (T := A ⧸ I)).apply_symm_apply _).symm
  rw [hincl, hχ, mapMulEquiv_comp_mapMulEquiv, mapMulEquiv_comp_mapMulEquiv, Ga_scale_mapMulEquiv]
  conv_lhs => rw [hu, mapMulEquiv_comp_mapMulEquiv, mapMulEquiv_comp_mapMulEquiv, ← map_inv,
    ← map_mul, ← map_mul]
  rw [(Spec.mapMulEquiv (R := k) (S := A) (T := B)).injective.eq_iff]
  rfl

end ConjDictionary

section ConjConv

variable {A : Type u} [CommRing A] [HopfAlgebra k A] (I : Ideal A)

/-- `t · u(b) · t⁻¹` in `WithConv (A →ₐ[k] B)`, for `t = τ ∘ (A → A ⧸ I)` and `u(b) = ev_b ∘ ψ`. -/
noncomputable def conjConv (ψ : A →ₐ[k] GaHopf k) {B : Type u} [CommRing B] [Algebra k B]
    (τ : A ⧸ I →ₐ[k] B) (b : B) : WithConv (A →ₐ[k] B) :=
  WithConv.toConv (τ.comp (Ideal.Quotient.mkₐ k I)) *
    WithConv.toConv ((GaHopf.aeval k b).comp ψ) *
    (WithConv.toConv (τ.comp (Ideal.Quotient.mkₐ k I)))⁻¹

lemma convPost_aeval_comp (ψ : A →ₐ[k] GaHopf k) {B B' : Type u} [CommRing B] [Algebra k B]
    [CommRing B'] [Algebra k B'] (h : B →ₐ[k] B') (b : B) :
    convPost k A h (WithConv.toConv ((GaHopf.aeval k b).comp ψ)) =
      WithConv.toConv ((GaHopf.aeval k (h b)).comp ψ) := by
  rw [convPost_apply, ← AlgHom.comp_assoc]
  congr 2
  apply GaHopf.algHom_ext k
  rw [AlgHom.comp_apply, GaHopf.aeval_X, GaHopf.aeval_X]

lemma convPost_conjConv (ψ : A →ₐ[k] GaHopf k) {B B' : Type u} [CommRing B] [Algebra k B]
    [CommRing B'] [Algebra k B'] (h : B →ₐ[k] B') (τ : A ⧸ I →ₐ[k] B) (b : B) :
    convPost k A h (conjConv I ψ τ b) = conjConv I ψ (h.comp τ) (h b) := by
  rw [conjConv, conjConv, map_mul, map_mul, map_inv, convPost_aeval_comp, convPost_apply,
    AlgHom.comp_assoc]

end ConjConv

section RootSubgroupOfRootSet

variable [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k]

/-- The `k`-point case of the weight identity: `torusPt_mul_rootPt_mul_inv`. -/
lemma conjConv_rootComorph_field (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
    (τ : A ⧸ I →ₐ[k] k) (b : k) :
    conjConv I (rootComorph I hred hT hα) τ b =
      WithConv.toConv ((GaHopf.aeval k (τ (Additive.toMul α).val * b)).comp
        (rootComorph I hred hT hα)) := by
  have ht : ∀ a ∈ I, (WithConv.toConv (τ.comp (Ideal.Quotient.mkₐ k I))).ofConv a = 0 := by
    intro a ha
    change τ (Ideal.Quotient.mk I a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]
  have h := torusPt_mul_rootPt_mul_inv I hred hT hα _ ht b
  have hchar : torusPtChar I (WithConv.toConv (τ.comp (Ideal.Quotient.mkₐ k I))) ht
      (Multiplicative.ofAdd α) = τ (Additive.toMul α).val := by
    rw [torusPtChar_ofAdd]
    obtain ⟨a₀, ha₀⟩ := Ideal.Quotient.mk_surjective (Additive.toMul α).val
    rw [← ha₀]
    rfl
  rw [hchar] at h
  exact h

/-- **The weight identity on `B`-points.** For every `k`-algebra `B`, every `B`-point `τ` of
`T = Spec (A ⧸ I)` and every `b ∈ B`: `t · x_α(b) · t⁻¹ = x_α(α(t) b)`.  Proof: by naturality it
suffices to treat the universal point of `T × 𝔾ₐ`, with values in `(A ⧸ I)[X]`; this ring is
reduced and of finite type, so the identity follows from its `k`-points
(`conjConv_rootComorph_field`). -/
theorem conjConv_rootComorph (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
    {B : Type u} [CommRing B] [Algebra k B] (τ : A ⧸ I →ₐ[k] B) (b : B) :
    conjConv I (rootComorph I hred hT hα) τ b =
      WithConv.toConv ((GaHopf.aeval k (τ (Additive.toMul α).val * b)).comp
        (rootComorph I hred hT hα)) := by
  have _ : IsDomain (A ⧸ I) := hT.isDomain
  set ψ := rootComorph I hred hT hα
  set g : A ⧸ I := (Additive.toMul α).val
  let C := Polynomial (A ⧸ I)
  have _ : Algebra.FiniteType k (A ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
  have _ : Algebra.FiniteType k C := Algebra.FiniteType.trans (S := A ⧸ I) inferInstance
    inferInstance
  let τC : A ⧸ I →ₐ[k] C := IsScalarTower.toAlgHom k (A ⧸ I) C
  -- the universal identity
  have huniv : conjConv I ψ τC Polynomial.X =
      WithConv.toConv ((GaHopf.aeval k (τC g * Polynomial.X)).comp ψ) := by
    apply WithConv.ofConv_injective
    refine AlgHom.ext fun a => ?_
    apply sub_eq_zero.mp
    refine (isNilpotent_of_forall_algHom_eq_zero (k := k) (A := C) fun φ => ?_).eq_zero
    rw [map_sub, sub_eq_zero]
    have h1 := congrArg (fun f => f.ofConv a) (convPost_conjConv I ψ φ τC Polynomial.X)
    have h2 := congrArg (fun f => f.ofConv a)
      (convPost_aeval_comp ψ φ (τC g * Polynomial.X))
    simp only [convPost_ofConv_apply] at h1 h2
    rw [h1, h2, conjConv_rootComorph_field I hred hT hα, map_mul]
    rfl
  -- specialise along `(A ⧸ I)[X] → B`
  let h : C →ₐ[k] B := Polynomial.aevalTower τ b
  have hτ : h.comp τC = τ := by
    ext x; exact Polynomial.aevalTower_C _ _ _
  have hb : h Polynomial.X = b := Polynomial.aevalTower_X _ _
  have h3 := congrArg (convPost k A h) huniv
  rw [convPost_conjConv, convPost_aeval_comp, hτ, hb, map_mul, hb] at h3
  rw [h3, ← hτ]
  rfl

/-- The root homomorphism `x_α : 𝔾ₐ ⟶ G` as a homomorphism of group schemes. -/
noncomputable def rootHom (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) :
    Ga k ⟶ (Spec ↧A).asOver (Spec ↧k) :=
  hopfSpecHom k (CommHopfAlgCat.ofHom
    (((rootSubgroupBialgEquiv I hred hT hα).symm.toBialgHom : A ⧸ rootSubgroupIdeal I hT α →ₐc[k] GaHopf k).comp
      (Bialgebra.Quotient.mkBialgHom (R := k) (rootSubgroupIdeal I hT α))))

instance (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) :
    IsMonHom (rootHom I hred hT hα) :=
  instIsMonHomHopfSpecHom k _

lemma rootHom_eq (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) :
    rootHom I hred hT hα = Spec.mapMulEquiv (WithConv.toConv (rootComorph I hred hT hα)) := by
  ext1; rfl

lemma gaComorph_rootHom (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) :
    gaComorph (rootHom I hred hT hα) = rootComorph I hred hT hα := by
  rw [gaComorph, rootHom_eq, MulEquiv.symm_apply_apply]

instance (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) :
    IsClosedImmersion (rootHom I hred hT hα).left := by
  change IsClosedImmersion (Spec.map (CommRingCat.ofHom (rootComorph I hred hT hα).toRingHom))
  exact IsClosedImmersion.spec_of_surjective _ (rootComorph_surjective I hred hT hα)

/-- The character of `T = Spec (A ⧸ I)` (as a closed subgroup scheme of `G`) corresponding to
`α ∈ X(T) = GroupLike (A ⧸ I)`. -/
noncomputable def charOf (α : CharLattice k I) :
    Character k (ClosedSubgroupScheme.ofHopfIdeal k A I).carrier :=
  (Character.equivGroupLike k (A ⧸ I)).symm (Additive.toMul α)

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
lemma charElem_charOf (α : CharLattice k I) :
    charElem I (charOf I α) = (Additive.toMul α).val := by
  have h : (charOf I α).hom = Spec.mapMulEquiv (WithConv.toConv
      (bialgHomOfGroupLike k (Additive.toMul α) : GmHopf k →ₐ[k] A ⧸ I)) := by
    ext1; rfl
  rw [charElem, h, MulEquiv.symm_apply_apply]
  exact bialgHomOfGroupLike_T k _

/-- **S1.f.** For `α ∈ Φ(G, T)` (a nonzero weight of `T` on `Lie G`), `x_α : 𝔾ₐ ⟶ G` is a root
subgroup of `G` for the character `α` of `T`, in the sense of `ClosedSubgroupScheme.RootSubgroup`. -/
noncomputable def rootSubgroupOfMemRootSet (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) :
    (ClosedSubgroupScheme.ofHopfIdeal k A I).RootSubgroup k (charOf I α) where
  u := rootHom I hred hT hα
  conj_eq := by
    intro B _ _ t x
    obtain ⟨τ, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A ⧸ I) (T := B)).surjective t
    obtain ⟨ξ, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := GaHopf k) (T := B)).surjective x
    refine (conj_eq_iff_conv I (rootHom I hred hT hα) (charOf I α) B τ ξ).2 ?_
    rw [gaComorph_rootHom, charElem_charOf]
    have hξ : ξ.ofConv = GaHopf.aeval k (ξ.ofConv (GaHopf.X k)) := by
      apply GaHopf.algHom_ext k; rw [GaHopf.aeval_X]
    rw [hξ, GaHopf.aeval_X]
    exact conjConv_rootComorph I hred hT hα τ.ofConv _

end RootSubgroupOfRootSet

section MemRootSetOfIsRoot

/-- The `X`-coefficient of the `m`-component of `p(x)` for `x = X ⊗ [α]`. -/
lemma coeff_one_coeff_aeval_single (M : Type u) [AddCommGroup M] [DecidableEq M] (α m : M) (p : GaHopf k) :
    ((GaHopf.equivPoly k).symm ((GaHopf.aeval k
      (AddMonoidAlgebra.single α (GaHopf.X k) : AddMonoidAlgebra (GaHopf k) M) p).coeff m)).coeff 1 =
      if m = α then ((GaHopf.equivPoly k).symm p).coeff 1 else 0 := by
  classical
  obtain ⟨q, rfl⟩ := (GaHopf.equivPoly k).surjective p
  rw [AlgEquiv.symm_apply_apply]
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    have hc : ∀ x y : AddMonoidAlgebra (GaHopf k) M, (x + y).coeff m = x.coeff m + y.coeff m :=
      fun x y => by rw [AddMonoidAlgebra.coeff_add]; rfl
    have hs : ∀ x y : GaHopf k, ((GaHopf.equivPoly k).symm (x + y)).coeff 1 =
        ((GaHopf.equivPoly k).symm x).coeff 1 + ((GaHopf.equivPoly k).symm y).coeff 1 := by
      intro x y; rw [map_add, Polynomial.coeff_add]
    rw [map_add, map_add, hc, hs, hp, hq, Polynomial.coeff_add]
    split_ifs <;> simp
  | monomial n c =>
    have h1 : GaHopf.aeval k (AddMonoidAlgebra.single α (GaHopf.X k) : AddMonoidAlgebra (GaHopf k) M)
        (GaHopf.equivPoly k (Polynomial.monomial n c)) =
        AddMonoidAlgebra.single (n • α) (GaHopf.equivPoly k (Polynomial.monomial n c)) := by
      simp [GaHopf.aeval, Polynomial.aeval_monomial, AddMonoidAlgebra.single_pow, GaHopf.X]
      rw [← map_pow, ← (GaHopf.equivPoly k).commutes c, ← map_mul, Polynomial.algebraMap_eq,
        Polynomial.C_mul_X_pow_eq_monomial]
    rw [h1]
    by_cases hm : n • α = m
    · simp [AddMonoidAlgebra.coeff_single, hm]
      intro h
      rw [Finsupp.single_apply]
      exact ite_eq_right (fun hn : 1 = n => h (by rw [← hm, ← hn, one_smul]))
    · simp [AddMonoidAlgebra.coeff_single, hm]
      intro h
      rw [Finsupp.single_apply]
      exact (ite_eq_right (fun hn : 1 = n => hm (by rw [h, ← hn, one_smul]))).symm

/-- A ring map whose `Spec` is a closed immersion is surjective. -/
lemma surjective_of_isClosedImmersion_specMap {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) [IsClosedImmersion (Spec.map (CommRingCat.ofHom f))] :
    Function.Surjective f := by
  have h1 : Function.Surjective (Spec.map (CommRingCat.ofHom f)).appTop :=
    (IsClosedImmersion.isAffine_surjective_of_isAffine (Spec.map (CommRingCat.ofHom f))).2
  intro b
  obtain ⟨x, hx⟩ := h1 ((Scheme.ΓSpecIso (CommRingCat.of S)).inv b)
  refine ⟨(Scheme.ΓSpecIso (CommRingCat.of R)).hom x, ?_⟩
  have hnat : (Scheme.ΓSpecIso (CommRingCat.of S)).hom
      ((Spec.map (CommRingCat.ofHom f)).appTop x) = b := by
    simpa using congrArg (Scheme.ΓSpecIso (CommRingCat.of S)).hom hx
  have hcomm := congrArg (fun φ : Γ(Spec (CommRingCat.of R), ⊤) ⟶ CommRingCat.of S => φ x)
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f))
  simpa [CommRingCat.comp_apply] using hcomm.symm.trans hnat

variable {A : Type u} [CommRing A] [HopfAlgebra k A] (I : Ideal A) [I.IsHopfIdeal k]

lemma charElem_injective :
    Function.Injective (charElem (k := k) I) := by
  intro χ₁ χ₂ h
  apply Character.ext
  rw [← (Spec.mapMulEquiv (R := k) (S := GmHopf k) (T := A ⧸ I)).apply_symm_apply χ₁.hom,
    ← (Spec.mapMulEquiv (R := k) (S := GmHopf k) (T := A ⧸ I)).apply_symm_apply χ₂.hom]
  congr 1
  apply WithConv.ofConv_injective
  exact GmHopf.algHom_ext k h

lemma charElem_zero : charElem (k := k) I 0 = 1 := by
  change ((Spec.mapMulEquiv (R := k) (S := GmHopf k) (T := A ⧸ I)).symm 1).ofConv
    (LaurentPolynomial.T 1) = 1
  rw [map_one]
  rw [AlgHom.convOne_def]
  simp

lemma charOf_eq_zero_iff (α : CharLattice k I) : charOf I α = 0 ↔ α = 0 := by
  constructor
  · intro h
    have h1 := congrArg (charElem I) h
    rw [charElem_charOf, charElem_zero] at h1
    have h2 : Additive.toMul α = 1 := GroupLike.val_injective h1
    exact h2
  · rintro rfl
    apply charElem_injective I
    rw [charElem_charOf, charElem_zero]
    rfl

/-- The differential at `1` of a homomorphism `u : 𝔾ₐ ⟶ G`: `D(a) = (d/dX) u^*(a) |_{X = 0}`. -/
noncomputable def gaDiff (u : Ga k ⟶ (Spec ↧A).asOver (Spec ↧k)) [IsMonHom u] :
    PointDerivation k A :=
  PointDerivation.map (comorph u) ((PointDerivation.gaEquiv k).symm 1)

omit [I.IsHopfIdeal k] in
lemma gaDiff_apply (u : Ga k ⟶ (Spec ↧A).asOver (Spec ↧k)) [IsMonHom u] (a : A) :
    gaDiff u a = ((GaHopf.equivPoly k).symm (comorph u a)).coeff 1 :=
  one_mul _

omit [I.IsHopfIdeal k] in
lemma gaComorph_eq_comorph (u : Ga k ⟶ (Spec ↧A).asOver (Spec ↧k)) [IsMonHom u] :
    gaComorph u = (comorph u : A →ₐ[k] GaHopf k) := by
  have hu : u = Spec.mapMulEquiv (WithConv.toConv (comorph u : A →ₐ[k] GaHopf k)) := by
    ext1; exact (specMap_comorph u).symm
  conv_lhs => rw [gaComorph, hu]
  rw [MulEquiv.symm_apply_apply]

omit [I.IsHopfIdeal k] in
/-- The differential of a closed immersion `𝔾ₐ ⟶ G` is nonzero. -/
lemma gaDiff_ne_zero (u : Ga k ⟶ (Spec ↧A).asOver (Spec ↧k)) [IsMonHom u]
    [IsClosedImmersion u.left] : gaDiff u ≠ 0 := by
  have hsurj : Function.Surjective (comorph u) := by
    have : IsClosedImmersion (Spec.map (CommRingCat.ofHom
        (comorph u : A →ₐ[k] GaHopf k).toRingHom)) := by
      have h := ‹IsClosedImmersion u.left›
      rw [← specMap_comorph u] at h
      exact h
    exact surjective_of_isClosedImmersion_specMap (comorph u : A →ₐ[k] GaHopf k).toRingHom
  obtain ⟨a, ha⟩ := hsurj (GaHopf.X k)
  intro h0
  have h1 : gaDiff u a = 0 := by rw [h0]; rfl
  rw [gaDiff_apply, ha] at h1
  change (Polynomial.X : Polynomial k).coeff 1 = 0 at h1
  rw [Polynomial.coeff_X_one] at h1
  exact one_ne_zero h1

/-- If conjugation by the universal point of `T` acts on `u` through `α`, the differential of `u`
lies in the weight space `𝔤_α`. -/
lemma gaDiff_mem_pdWeightSpace [IsAlgClosed k]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    (u : Ga k ⟶ (Spec ↧A).asOver (Spec ↧k)) [IsMonHom u] {α : CharLattice k I}
    (horb : diagOrbitHom (M := CharLattice k I) (GaHopf k) (torusChar I hT)
        (WithConv.toConv (comorph u : A →ₐ[k] GaHopf k)) =
      WithConv.toConv ((GaHopf.aeval k
        (AddMonoidAlgebra.single α (GaHopf.X k) : AddMonoidAlgebra (GaHopf k) (CharLattice k I))).comp
        (comorph u : A →ₐ[k] GaHopf k))) :
    gaDiff u ∈ pdWeightSpace I hT α := by
  classical
  rw [mem_pdWeightSpace_iff]
  ext a
  rw [torusWeightProj_apply, gaDiff_apply, gaDiff_apply]
  have h1 := diagOrbitHom_coeff (M := CharLattice k I) (GaHopf k) (torusChar I hT)
    (WithConv.toConv (comorph u : A →ₐ[k] GaHopf k)) a α
  rw [horb] at h1
  change ((GaHopf.aeval k (AddMonoidAlgebra.single α (GaHopf.X k) :
      AddMonoidAlgebra (GaHopf k) (CharLattice k I))) (comorph u a)).coeff α =
    comorph u (diagConjCoeff (M := CharLattice k I) (torusChar I hT) α a) at h1
  rw [← h1, coeff_one_coeff_aeval_single]
  exact ite_eq_left rfl

/-- The universal-point form of `RootSubgroup.conj_eq`. -/
lemma diagOrbitHom_comorph_of_rootSubgroup [IsAlgClosed k]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))) {α : CharLattice k I}
    (r : (ClosedSubgroupScheme.ofHopfIdeal k A I).RootSubgroup k (charOf I α)) :
    diagOrbitHom (M := CharLattice k I) (GaHopf k) (torusChar I hT)
        (WithConv.toConv (comorph r.u : A →ₐ[k] GaHopf k)) =
      WithConv.toConv ((GaHopf.aeval k
        (AddMonoidAlgebra.single α (GaHopf.X k) : AddMonoidAlgebra (GaHopf k) (CharLattice k I))).comp
        (comorph r.u : A →ₐ[k] GaHopf k)) := by
  let M := CharLattice k I
  let B := AddMonoidAlgebra (GaHopf k) M
  let τ : A ⧸ I →ₐ[k] B := (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k (GaHopf k))).comp
    ((torusCharEquiv I hT).toBialgHom : A ⧸ I →ₐ[k] AddMonoidAlgebra k M)
  let ξ : GaHopf k →ₐ[k] B := AddMonoidAlgebra.singleZeroAlgHom
  have hc := (conj_eq_iff_conv I r.u (charOf I α) B (WithConv.toConv τ) (WithConv.toConv ξ)).1
    (r.conj_eq B _ _)
  rw [charElem_charOf, gaComorph_eq_comorph] at hc
  have hτ : τ (Additive.toMul α).val = AddMonoidAlgebra.single α 1 := by
    change AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k (GaHopf k))
      (torusCharEquiv I hT (Additive.toMul α).val) = _
    rw [torusCharEquiv_groupLike, AddMonoidAlgebra.mapAlgHom_single, map_one]
    rfl
  have hξ : ξ (GaHopf.X k) = AddMonoidAlgebra.single 0 (GaHopf.X k) := rfl
  change WithConv.toConv (τ.comp (Ideal.Quotient.mkₐ k I)) *
      WithConv.toConv (ξ.comp (comorph r.u : A →ₐ[k] GaHopf k)) *
      (WithConv.toConv (τ.comp (Ideal.Quotient.mkₐ k I)))⁻¹ =
    WithConv.toConv ((GaHopf.aeval k (τ (Additive.toMul α).val * ξ (GaHopf.X k))).comp
      (comorph r.u : A →ₐ[k] GaHopf k)) at hc
  rw [hτ, hξ, AddMonoidAlgebra.single_mul_single, add_zero, one_mul] at hc
  change diagCharT (M := CharLattice k I) (GaHopf k) (torusChar I hT) *
    convPost k A AddMonoidAlgebra.singleZeroAlgHom
      (WithConv.toConv (comorph r.u : A →ₐ[k] GaHopf k)) *
    (diagCharT (M := CharLattice k I) (GaHopf k) (torusChar I hT))⁻¹ = _
  rw [convPost_apply]
  exact hc

/-- **S1.g.** If the character of `T` attached to `α ∈ X(T)` is a root in the sense of
`ClosedSubgroupScheme.IsRoot` (it is nonzero and has a root subgroup `u : 𝔾ₐ ⟶ G`), then `α` is a
root in the sense of `rootSet` (a nonzero weight of `T` on `Lie G`): the differential of `u` at
`1` is a nonzero vector of `Lie G` of weight `α`. -/
theorem mem_rootSet_of_isRoot [IsAlgClosed k] (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    {α : CharLattice k I} (h : (ClosedSubgroupScheme.ofHopfIdeal k A I).IsRoot k (charOf I α)) :
    α ∈ rootSet I hT := by
  obtain ⟨hne, ⟨r⟩⟩ := h
  refine ⟨fun h0 => hne ((charOf_eq_zero_iff I α).2 h0), fun hbot => gaDiff_ne_zero r.u ?_⟩
  have hmem := gaDiff_mem_pdWeightSpace I hT r.u (diagOrbitHom_comorph_of_rootSubgroup I hT r)
  rw [hbot] at hmem
  exact (Submodule.mem_bot k).1 hmem

end MemRootSetOfIsRoot

section Comparison

variable [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k]

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
/-- `α ↦ charOf I α` identifies `X(T) = GroupLike (A ⧸ I)` with the characters of the closed
subgroup scheme `T = Spec (A ⧸ I)`. -/
lemma charOf_bijective : Function.Bijective (charOf (k := k) I) :=
  ((Additive.toMul.trans (Character.equivGroupLike k (A ⧸ I)).symm)).bijective

/-- **S1.f.** Every root `α ∈ Φ(G, T)` (a nonzero weight of `T` on `Lie G`) is a root of `G` with
respect to `T` in the sense of `ClosedSubgroupScheme.IsRoot`. -/
theorem isRoot_charOf_of_mem_rootSet (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) :
    (ClosedSubgroupScheme.ofHopfIdeal k A I).IsRoot k (charOf I α) :=
  ⟨fun h => hα.1 ((charOf_eq_zero_iff I α).1 h), ⟨rootSubgroupOfMemRootSet I hred hT hα⟩⟩

/-- **The two notions of root agree.** For a connected reductive `G = Spec A` over `k = k̄` and a
maximal torus `T = Spec (A ⧸ I)`, the character of `T` attached to `α ∈ X(T)` has a root subgroup
(`ClosedSubgroupScheme.IsRoot`) if and only if `α` is a nonzero weight of `T` on `Lie G`
(`rootSet`). -/
theorem isRoot_charOf_iff_mem_rootSet (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) (α : CharLattice k I) :
    (ClosedSubgroupScheme.ofHopfIdeal k A I).IsRoot k (charOf I α) ↔ α ∈ rootSet I hT.isTorus :=
  ⟨mem_rootSet_of_isRoot I hT.isTorus, isRoot_charOf_of_mem_rootSet I hred hT⟩

/-- **The two notions of root agree** (set form): the roots of `G` with respect to
`T = Spec (A ⧸ I)` in the sense of `ClosedSubgroupScheme.roots` are the images under `charOf` of
the roots `rootSet` defined by the weights of `T` on `Lie G`. -/
theorem roots_eq_image_rootSet (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) :
    (ClosedSubgroupScheme.ofHopfIdeal k A I).roots k = charOf I '' rootSet I hT.isTorus := by
  ext χ
  obtain ⟨α, rfl⟩ := (charOf_bijective I).2 χ
  rw [(charOf_bijective I).1.mem_set_image]
  exact isRoot_charOf_iff_mem_rootSet I hred hT α

end Comparison

end GroupScheme

end AlgebraicGeometry

