import AlgGroups.Structure.LeviTorus

/-!
# Weight spaces and roots with respect to a torus

Throughout, `k` is an algebraically closed field, `G = Spec A` for a commutative Hopf algebra `A`
over `k`, and `T = Spec (A ⧸ I)` is a torus of `G`. The Lie algebra of `G` is
`PointDerivation k A`; `X(T) = CharLattice k I` and `Y(T) = CocharLattice k I`.

## Main definitions

* `torusCharEquiv I hT`, `torusChar I hT`: the isomorphism `A ⧸ I ≃ k[X(T)]` sending a group-like
  element to the corresponding basis vector, and the composite `A → k[X(T)]`.
* `torusWeightProj I hT α`, `pdWeightSpace I hT α`: the projection of `Lie G` onto the `α`-weight
  space of `T`, and that weight space.
* `rootSet I hT`: the nonzero `α ∈ X(T)` with nonzero weight space.
* `cocharRestrict J c hc`: a cocharacter of `G` through the closed subgroup `H = Spec (A ⧸ J)`,
  as a cocharacter of `H`; `pdRestrict J` is the inclusion `Lie H → Lie G`.
* `IsRegularCochar I hT y`: `y ∈ Y(T)` vanishes on no root.

## Main results

* `iSupIndep_pdWeightSpace`, `iSup_pdWeightSpace`, `finite_rootSet`: `Lie G` is the direct sum of
  the weight spaces of `T`, and there are finitely many roots.
* `pdWeightSpace_zero`: the zero weight space is `Lie C_G(T)`.
* `torusWeightProj_pdWeightProj`, `pdWeightProj_eq_sum`: for a cocharacter `c` through `T`, the
  weight-`n` part of `Lie G` for `c` is the sum of the `α`-weight spaces with `⟨α, c⟩ = n`.
* `pointDerivationKill_dynamicLeviIdeal_eq_iSup` and its analogues for `P_G(c)`, `U_G(c)`,
  `U_G(-c)`: their Lie algebras are the sums of the weight spaces with `⟨α, c⟩ = 0`, `≥ 0`, `> 0`,
  `< 0`.
* `dynamicLeviIdeal_le_of_pointDerivationKill_le`, `dynamicParabolicIdeal_le_of_pointDerivationKill_le`:
  a connected closed subgroup `H` containing the image of `c` with `Lie H ⊆ Lie L_G(c)`
  (respectively `Lie P_G(c)`) lies in `L_G(c)` (respectively `P_G(c)`).
* `dynamicLeviIdeal_le_dynamicLeviIdeal_iff`, `dynamicParabolicIdeal_le_dynamicParabolicIdeal_iff`
  and the `_eq_` forms: Levi and parabolic subgroups containing `T` are compared by the roots
  on which their cocharacters vanish, respectively are non-negative.
* `exists_isRegularCochar`, `exists_nat_forall_isRegularCochar_smul_add`: regular cocharacters
  exist, and `M • y₀ + y₁` is regular with the signs of `y₀` for `M` large.
* `exists_cochar_forall_rootSet_eq_zero_iff`: for `α ∈ X(T)` there is a Levi subgroup
  `L_G(c) ⊇ T` whose Lie algebra is the sum of the weight spaces for the `β` with a nonzero
  multiple in `ℤ α`.
* `pdWeightSpace_zero_of_isReductive`, `dynamicLeviIdeal_eq_of_isRegularCochar`: for `G`
  reductive and `T` maximal, the zero weight space is `Lie T`, and `L_G(c) = T` for `c` regular.

Not proved here: stability of `rootSet` under the Weyl group (see `smul_mem_rootSet`), the comparison of the unipotent
radicals `U_G(c)`, and the construction of the subtorus `(ker α)°`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct Matrix MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

/-! ### The character isomorphism of a torus -/

section TorusChar

variable {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- The coordinate ring of a torus `T = Spec (A ⧸ I)` is the group algebra of `X(T)`, by an
isomorphism sending each group-like element to the corresponding basis vector. -/
lemma exists_torusCharEquiv (I : Ideal A) [I.IsHopfIdeal k]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))) :
    ∃ e : (A ⧸ I) ≃ₐc[k] AddMonoidAlgebra k (CharLattice k I),
      ∀ x : GroupLike k (A ⧸ I),
        e x.val = AddMonoidAlgebra.single (Additive.ofMul x : CharLattice k I) (1 : k) := by
  obtain ⟨r, ⟨e0⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus hT
  let m : GroupLike k (A ⧸ I) ≃* Multiplicative (DiagM.{u} r) :=
    (groupLikeMulEquiv e0).trans (groupLikeAddMonoidAlgebraEquiv k (DiagM.{u} r))
  let F : CharLattice k I ≃+ DiagM.{u} r := MulEquiv.toAdditiveLeft m
  let f1 : AddMonoidAlgebra k (DiagM.{u} r) →ₐc[k] AddMonoidAlgebra k (CharLattice k I) :=
    AddMonoidAlgebra.mapDomainBialgHom k F.symm.toAddMonoidHom
  let f2 : AddMonoidAlgebra k (CharLattice k I) →ₐc[k] AddMonoidAlgebra k (DiagM.{u} r) :=
    AddMonoidAlgebra.mapDomainBialgHom k F.toAddMonoidHom
  have h12 : ∀ z, f1 (f2 z) = z := fun z => by
    dsimp only [f1, f2]
    rw [AddMonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom]
    have : F.symm.toAddMonoidHom.comp F.toAddMonoidHom = AddMonoidHom.id _ := AddMonoidHom.ext fun z => F.symm_apply_apply z
    rw [this, AddMonoidAlgebra.mapDomainBialgHom_id]; rfl
  have h21 : ∀ z, f2 (f1 z) = z := fun z => by
    dsimp only [f1, f2]
    rw [AddMonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom]
    have : F.toAddMonoidHom.comp F.symm.toAddMonoidHom = AddMonoidHom.id _ := AddMonoidHom.ext fun z => F.apply_symm_apply z
    rw [this, AddMonoidAlgebra.mapDomainBialgHom_id]; rfl
  let g : (A ⧸ I) →ₐc[k] AddMonoidAlgebra k (CharLattice k I) := f1.comp e0.toBialgHom
  have hg : Function.Bijective g := by
    rw [Function.bijective_iff_has_inverse]
    refine ⟨fun z => e0.symm (f2 z), fun z => ?_, fun z => ?_⟩
    · change e0.symm (f2 (f1 (e0 z))) = z
      rw [h21, e0.symm_apply_apply]
    · change f1 (e0 (e0.symm (f2 z))) = z
      rw [e0.apply_symm_apply, h12]
  refine ⟨BialgEquiv.ofBijective g hg, fun x => ?_⟩
  change f1 (e0 x.val) = _
  have h := (groupLikeAddMonoidAlgebraEquiv k (DiagM.{u} r)).symm_apply_apply
    (groupLikeMap e0.toBialgHom x)
  have h' : e0 x.val = AddMonoidAlgebra.single (F (Additive.ofMul x)) (1 : k) :=
    (congrArg GroupLike.val h).symm
  rw [h']
  dsimp only [f1]
  rw [AddMonoidAlgebra.mapDomainBialgHom_single]
  exact congrArg (fun z => AddMonoidAlgebra.single z (1 : k)) (F.symm_apply_apply _)

/-- The isomorphism `A ⧸ I ≃ k[X(T)]` for a torus `T = Spec (A ⧸ I)`. -/
noncomputable def torusCharEquiv (I : Ideal A) [I.IsHopfIdeal k]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))) :
    (A ⧸ I) ≃ₐc[k] AddMonoidAlgebra k (CharLattice k I) :=
  (exists_torusCharEquiv I hT).choose

lemma torusCharEquiv_groupLike (I : Ideal A) [I.IsHopfIdeal k]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))) (x : GroupLike k (A ⧸ I)) :
    torusCharEquiv I hT x.val =
      AddMonoidAlgebra.single (Additive.ofMul x : CharLattice k I) (1 : k) :=
  (exists_torusCharEquiv I hT).choose_spec x

/-- The comorphism `A → k[X(T)]` of the inclusion of a torus `T = Spec (A ⧸ I)` in `G`. -/
noncomputable def torusChar (I : Ideal A) [I.IsHopfIdeal k]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))) :
    A →ₐc[k] AddMonoidAlgebra k (CharLattice k I) :=
  (torusCharEquiv I hT).toBialgHom.comp (Bialgebra.Quotient.mkBialgHom (R := k) I)

lemma torusChar_apply (I : Ideal A) [I.IsHopfIdeal k]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))) (a : A) :
    torusChar I hT a = torusCharEquiv I hT (Ideal.Quotient.mk I a) := rfl

lemma torusChar_eq_zero_iff (I : Ideal A) [I.IsHopfIdeal k]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))) (a : A) :
    torusChar I hT a = 0 ↔ a ∈ I := by
  rw [torusChar_apply, ← Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · intro h
    have h2 := congrArg (torusCharEquiv I hT).symm h
    rwa [BialgEquiv.symm_apply_apply, map_zero] at h2
  · intro h; rw [h, map_zero]

lemma centralizerIdeal_eq_diagCentralizerIdeal_torusChar (I : Ideal A) [I.IsHopfIdeal k]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))) :
    centralizerIdeal k A I = diagCentralizerIdeal k A (torusChar I hT) := by
  have h := centralizerIdeal_eq_diagCentralizerIdeal (M := CharLattice k I) I (torusCharEquiv I hT)
  rw [h]; rfl

end TorusChar

/-! ### Weight projections for a diagonalisable subgroup -/

section DiagWeights

variable {A M N : Type u} [CommRing A] [HopfAlgebra k A] [AddCommGroup M] [AddCommGroup N]

omit [IsAlgClosed k] in
open Classical in
/-- The weight projections on `Lie G` are orthogonal idempotents. -/
lemma pdDiagWeightProj_comp (φ : A →ₐc[k] AddMonoidAlgebra k M) (m n : M)
    (D : PointDerivation k A) :
    pdDiagWeightProj φ m (pdDiagWeightProj φ n D) =
      if m = n then pdDiagWeightProj φ n D else 0 := by
  ext a
  change D (diagConjCoeff φ n (diagConjCoeff φ m a)) = _
  rw [diagConjCoeff_comp]
  by_cases h : m = n
  · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]; rfl
  · rw [ite_eq_right h, ite_eq_right h, map_zero]; rfl

omit [IsAlgClosed k] in
/-- The universal conjugation orbit of a weight vector is concentrated in its weight. -/
lemma diagUnivOrbit_diagConjCoeff (φ : A →ₐc[k] AddMonoidAlgebra k M) (m : M) (a : A) :
    diagUnivOrbit φ (diagConjCoeff φ m a) = AddMonoidAlgebra.single m (diagConjCoeff φ m a) := by
  classical
  apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro q
  change diagConjCoeff φ q (diagConjCoeff φ m a) = _
  rw [diagConjCoeff_comp, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

omit [IsAlgClosed k] in
/-- Conjugation orbits for the composite of `φ : A → k[M]` with the map `k[M] → k[N]` induced
by `f : M →+ N`. -/
lemma diagOrbitHom_mapDomain (T : Type u) [CommRing T] [Algebra k T]
    (φ : A →ₐc[k] AddMonoidAlgebra k M) (f : M →+ N) (φ' : A →ₐc[k] AddMonoidAlgebra k N)
    (h : ∀ a, φ' a = AddMonoidAlgebra.mapDomainAlgHom k k f (φ a)) (g : WithConv (A →ₐ[k] T)) :
    diagOrbitHom T φ' g =
      convPost k A (AddMonoidAlgebra.mapDomainAlgHom k T f) (diagOrbitHom T φ g) := by
  dsimp only [diagOrbitHom, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [map_mul, map_mul, map_inv]
  have hchar : diagCharT T φ' =
      convPost k A (AddMonoidAlgebra.mapDomainAlgHom k T f) (diagCharT T φ) := by
    apply WithConv.ext; apply AlgHom.ext; intro a
    rw [convPost_ofConv_apply]
    change AddMonoidAlgebra.mapAlgHom N (Algebra.ofId k T) (φ' a) =
      AddMonoidAlgebra.mapDomainAlgHom k T f
        (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k T) (φ a))
    rw [h a]
    have hcomp : (AddMonoidAlgebra.mapAlgHom N (Algebra.ofId k T)).comp
          (AddMonoidAlgebra.mapDomainAlgHom k k f) =
        (AddMonoidAlgebra.mapDomainAlgHom k T f).comp
          (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k T)) := by
      apply AddMonoidAlgebra.algHom_ext
      · intro n
        simp only [AlgHom.comp_apply, AddMonoidAlgebra.mapAlgHom_single,
          AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single, map_one]
      · exact Subsingleton.elim _ _
    exact AlgHom.congr_fun hcomp (φ a)
  have hconst : convPost k A (AddMonoidAlgebra.singleZeroAlgHom (M := N)) g =
      convPost k A (AddMonoidAlgebra.mapDomainAlgHom k T f)
        (convPost k A AddMonoidAlgebra.singleZeroAlgHom g) := by
    apply WithConv.ext; apply AlgHom.ext; intro a
    rw [convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply]
    change AddMonoidAlgebra.single (0 : N) (g.ofConv a) =
      AddMonoidAlgebra.mapDomainAlgHom k T f (AddMonoidAlgebra.single (0 : M) (g.ofConv a))
    rw [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single, map_zero]
  rw [hchar, hconst]

omit [IsAlgClosed k] in
open Classical in
/-- A vector of weight `m` for `φ : A → k[M]` has weight `f m` for the composite of `φ` with
the map `k[M] → k[N]` induced by `f : M →+ N`. -/
lemma diagConjCoeff_mapDomain_diagConjCoeff
    (φ : A →ₐc[k] AddMonoidAlgebra k M) (f : M →+ N) (φ' : A →ₐc[k] AddMonoidAlgebra k N)
    (h : ∀ a, φ' a = AddMonoidAlgebra.mapDomainAlgHom k k f (φ a)) (m : M) (n : N) (a : A) :
    diagConjCoeff φ' n (diagConjCoeff φ m a) =
      if f m = n then diagConjCoeff φ m a else 0 := by
  change ((diagOrbitHom A φ' (WithConv.toConv (AlgHom.id k A))).ofConv
    (diagConjCoeff φ m a)).coeff n = _
  rw [diagOrbitHom_mapDomain A φ f φ' h, convPost_ofConv_apply]
  change (AddMonoidAlgebra.mapDomainAlgHom k A f (diagUnivOrbit φ (diagConjCoeff φ m a))).coeff n = _
  rw [diagUnivOrbit_diagConjCoeff, AddMonoidAlgebra.mapDomainAlgHom_apply,
    AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

omit [IsAlgClosed k] in
open Classical in
/-- Compatibility of the weight projections on `Lie G` for `φ : A → k[M]` and for its composite
with the map `k[M] → k[N]` induced by `f : M →+ N`. -/
lemma pdDiagWeightProj_mapDomain_comp
    (φ : A →ₐc[k] AddMonoidAlgebra k M) (f : M →+ N) (φ' : A →ₐc[k] AddMonoidAlgebra k N)
    (h : ∀ a, φ' a = AddMonoidAlgebra.mapDomainAlgHom k k f (φ a)) (m : M) (n : N)
    (D : PointDerivation k A) :
    pdDiagWeightProj φ m (pdDiagWeightProj φ' n D) =
      if f m = n then pdDiagWeightProj φ m D else 0 := by
  ext a
  change D (diagConjCoeff φ' n (diagConjCoeff φ m a)) = _
  rw [diagConjCoeff_mapDomain_diagConjCoeff φ f φ' h]
  by_cases hmn : f m = n
  · rw [ite_eq_left hmn, ite_eq_left hmn]; rfl
  · rw [ite_eq_right hmn, ite_eq_right hmn, map_zero]; rfl

end DiagWeights

/-! ### Weight spaces of a torus on the Lie algebra -/

section TorusWeights

variable {A : Type u} [CommRing A] [HopfAlgebra k A]
variable (I : Ideal A) [I.IsHopfIdeal k] (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))

/-- The projection of `Lie G = PointDerivation k A` onto the `α`-weight space of the torus
`T = Spec (A ⧸ I)`, for `α ∈ X(T)`: it sends `D` to `D ∘ diagConjCoeff (torusChar I hT) α`. -/
noncomputable def torusWeightProj (α : CharLattice k I) :
    PointDerivation k A →ₗ[k] PointDerivation k A :=
  pdDiagWeightProj (M := CharLattice k I) (torusChar I hT) α

lemma torusWeightProj_apply (α : CharLattice k I) (D : PointDerivation k A) (a : A) :
    torusWeightProj I hT α D a =
      D (diagConjCoeff (M := CharLattice k I) (torusChar I hT) α a) := rfl

open Classical in
/-- The weight projections for `T` are orthogonal idempotents. -/
lemma torusWeightProj_comp (α β : CharLattice k I) (D : PointDerivation k A) :
    torusWeightProj I hT α (torusWeightProj I hT β D) =
      if α = β then torusWeightProj I hT β D else 0 :=
  pdDiagWeightProj_comp (M := CharLattice k I) (torusChar I hT) α β D

lemma exists_finset_torusWeightProj_eq_zero [Algebra.FiniteType k A] :
    ∃ S : Finset (CharLattice k I), ∀ (D : PointDerivation k A) (α : CharLattice k I),
      α ∉ S → torusWeightProj I hT α D = 0 :=
  exists_finset_pdDiagWeightProj_eq_zero (M := CharLattice k I) (torusChar I hT)

lemma torusWeightProj_sum {S : Finset (CharLattice k I)}
    (hS : ∀ (D : PointDerivation k A) (α : CharLattice k I), α ∉ S →
      torusWeightProj I hT α D = 0) (D : PointDerivation k A) :
    ∑ α ∈ S, torusWeightProj I hT α D = D :=
  pdDiagWeightProj_sum (M := CharLattice k I) (torusChar I hT) hS D

lemma torusWeightProj_zero_mem_kill (D : PointDerivation k A) :
    torusWeightProj I hT 0 D ∈ pointDerivationKill (k := k) (centralizerIdeal k A I) := by
  rw [centralizerIdeal_eq_diagCentralizerIdeal_torusChar I hT]
  exact pdDiagWeightProj_zero_mem_kill (M := CharLattice k I) (torusChar I hT) D

lemma torusWeightProj_eq_zero_of_mem_kill {D : PointDerivation k A}
    (hD : D ∈ pointDerivationKill (k := k) (centralizerIdeal k A I)) {α : CharLattice k I}
    (hα : α ≠ 0) : torusWeightProj I hT α D = 0 := by
  rw [centralizerIdeal_eq_diagCentralizerIdeal_torusChar I hT] at hD
  ext a
  exact hD _ (Ideal.subset_span ⟨a, α, hα, rfl⟩)

/-- The `α`-weight space of the torus `T = Spec (A ⧸ I)` on `Lie G = PointDerivation k A`, for
`α ∈ X(T)`: the image of the weight projection `torusWeightProj I hT α`. The sign
convention is that of `pdWeightProj`, see `torusWeightProj_pdWeightProj`. -/
noncomputable def pdWeightSpace (α : CharLattice k I) : Submodule k (PointDerivation k A) :=
  LinearMap.range (torusWeightProj I hT α)

lemma mem_pdWeightSpace_iff (α : CharLattice k I) (D : PointDerivation k A) :
    D ∈ pdWeightSpace I hT α ↔ torusWeightProj I hT α D = D := by
  constructor
  · rintro ⟨E, rfl⟩; rw [torusWeightProj_comp, ite_eq_left rfl]
  · intro h; exact ⟨D, h⟩

lemma torusWeightProj_mem_pdWeightSpace (α : CharLattice k I) (D : PointDerivation k A) :
    torusWeightProj I hT α D ∈ pdWeightSpace I hT α := ⟨D, rfl⟩

lemma torusWeightProj_eq_zero_of_mem_pdWeightSpace {α β : CharLattice k I} (h : α ≠ β)
    {D : PointDerivation k A} (hD : D ∈ pdWeightSpace I hT β) :
    torusWeightProj I hT α D = 0 := by
  obtain ⟨E, rfl⟩ := hD; rw [torusWeightProj_comp, ite_eq_right h]

/-- The weight spaces of `T` on `Lie G` are independent. -/
theorem iSupIndep_pdWeightSpace : iSupIndep (pdWeightSpace I hT) := by
  intro α
  rw [Submodule.disjoint_def]
  intro D hD hD'
  have hker : (⨆ β, ⨆ (_ : β ≠ α), pdWeightSpace I hT β) ≤
      LinearMap.ker (torusWeightProj I hT α) :=
    iSup₂_le fun β hβ E hE => LinearMap.mem_ker.mpr
      (torusWeightProj_eq_zero_of_mem_pdWeightSpace I hT (Ne.symm hβ) hE)
  rw [← (mem_pdWeightSpace_iff I hT α D).mp hD]
  exact LinearMap.mem_ker.mp (hker hD')

/-- A sum of weight spaces of `T` on `Lie G` consists of the vectors whose components in the
other weight spaces vanish. -/
theorem mem_iSup_pdWeightSpace_iff [Algebra.FiniteType k A] (q : CharLattice k I → Prop)
    (D : PointDerivation k A) :
    D ∈ (⨆ α, ⨆ (_ : q α), pdWeightSpace I hT α) ↔
      ∀ α, ¬ q α → torusWeightProj I hT α D = 0 := by
  constructor
  · intro hD α hα
    have hker : (⨆ β, ⨆ (_ : q β), pdWeightSpace I hT β) ≤
        LinearMap.ker (torusWeightProj I hT α) :=
      iSup₂_le fun β hβ E hE => LinearMap.mem_ker.mpr
        (torusWeightProj_eq_zero_of_mem_pdWeightSpace I hT
          (fun h => hα (by rw [h]; exact hβ)) hE)
    exact LinearMap.mem_ker.mp (hker hD)
  · intro h
    obtain ⟨S, hS⟩ := exists_finset_torusWeightProj_eq_zero I hT
    rw [← torusWeightProj_sum I hT hS D]
    refine Submodule.sum_mem _ fun α _ => ?_
    by_cases hα : q α
    · exact Submodule.mem_iSup_of_mem α (Submodule.mem_iSup_of_mem hα ⟨D, rfl⟩)
    · rw [h α hα]; exact Submodule.zero_mem _

/-- `Lie G` is the sum of the weight spaces of `T`. -/
theorem iSup_pdWeightSpace [Algebra.FiniteType k A] : ⨆ α, pdWeightSpace I hT α = ⊤ := by
  rw [eq_top_iff]; intro D _
  have h := (mem_iSup_pdWeightSpace_iff I hT (fun _ => True) D).mpr (fun α h => absurd trivial h)
  simpa using h

/-- The roots of `G` with respect to the torus `T`: the nonzero `α ∈ X(T)` whose weight space on
`Lie G` is nonzero. -/
def rootSet : Set (CharLattice k I) := {α | α ≠ 0 ∧ pdWeightSpace I hT α ≠ ⊥}

lemma mem_rootSet_iff (α : CharLattice k I) :
    α ∈ rootSet I hT ↔ α ≠ 0 ∧ pdWeightSpace I hT α ≠ ⊥ := Iff.rfl

/-- There are finitely many roots. -/
theorem finite_rootSet [Algebra.FiniteType k A] : (rootSet I hT).Finite := by
  obtain ⟨S, hS⟩ := exists_finset_torusWeightProj_eq_zero I hT
  refine S.finite_toSet.subset fun α hα => ?_
  by_contra hαS
  exact hα.2 (LinearMap.range_eq_bot.mpr (LinearMap.ext fun D => hS D α hαS))

/-- The zero weight space of `T` on `Lie G` is `Lie C_G(T)`. -/
theorem pdWeightSpace_zero [Algebra.FiniteType k A] :
    pdWeightSpace I hT 0 = pointDerivationKill (k := k) (centralizerIdeal k A I) := by
  apply le_antisymm
  · rintro _ ⟨D, rfl⟩
    exact torusWeightProj_zero_mem_kill I hT D
  · intro D hD
    obtain ⟨S, hS⟩ := exists_finset_torusWeightProj_eq_zero I hT
    rw [← torusWeightProj_sum I hT hS D]
    refine Submodule.sum_mem _ fun α _ => ?_
    by_cases hα : α = 0
    · rw [hα]; exact ⟨D, rfl⟩
    · rw [torusWeightProj_eq_zero_of_mem_kill I hT hD hα]; exact Submodule.zero_mem _

/-! ### Cocharacters through the torus -/

/-- The additive map `X(T) → ℤ` of a cocharacter through `T`, with values lifted to
`ULift ℤ`. -/
noncomputable def cocharLatticeULift (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hc : CocharFactorsThrough I c) : CharLattice k I →+ ULift.{u} ℤ :=
  (AddEquiv.ulift (α := ℤ)).symm.toAddMonoidHom.comp (cocharLatticeOf I c hc)

/-- A cocharacter `c` through the torus `T` is the composite of `T → G` with the map
`k[X(T)] → k[ℤ]` given by the class of `c` in `Y(T)`. -/
lemma cocharULift_eq_mapDomain (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hc : CocharFactorsThrough I c) (a : A) :
    cocharULift c a = AddMonoidAlgebra.mapDomainAlgHom (M := CharLattice k I) k k
      (cocharLatticeULift I c hc) (torusChar I hT a) := by
  have key : (gmHopfToULiftT k k).comp (cocharQuot I c hc).toAlgHom =
      (AddMonoidAlgebra.mapDomainAlgHom (M := CharLattice k I) k k
        (cocharLatticeULift I c hc)).comp (torusCharEquiv I hT).toBialgHom.toAlgHom := by
    apply algHom_ext_groupLike (M := CharLattice k I) (torusCharEquiv I hT)
    intro x
    change gmHopfToULiftT k k (cocharQuot I c hc x.val) =
      AddMonoidAlgebra.mapDomainAlgHom (M := CharLattice k I) k k (cocharLatticeULift I c hc)
        (torusCharEquiv I hT x.val)
    rw [cocharQuot_groupLike, torusCharEquiv_groupLike, gmHopfToULiftT_single,
      AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
    rfl
  exact AlgHom.congr_fun key (Ideal.Quotient.mk I a)

open Classical in
/-- **Weights of a cocharacter through `T`**: the `α`-component of the weight-`n` component
for `c` of `D ∈ Lie G` is the `α`-component of `D` if `⟨α, c⟩ = n`, and zero otherwise. -/
theorem torusWeightProj_pdWeightProj (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hc : CocharFactorsThrough I c) (α : CharLattice k I) (n : ℤ) (D : PointDerivation k A) :
    torusWeightProj I hT α (pdWeightProj c n D) =
      if cocharLatticeOf I c hc α = n then torusWeightProj I hT α D else 0 := by
  have h1 : pdWeightProj c n D = pdDiagWeightProj (cocharULift c) (ULift.up n) D := by
    ext a; rw [pdWeightProj_apply, dynCoeff_eq_diagConjCoeff]; rfl
  rw [h1]
  change pdDiagWeightProj (M := CharLattice k I) (torusChar I hT) α _ =
    if _ then pdDiagWeightProj (M := CharLattice k I) (torusChar I hT) α D else 0
  rw [pdDiagWeightProj_mapDomain_comp (M := CharLattice k I) (torusChar I hT)
    (cocharLatticeULift I c hc) (cocharULift c) (cocharULift_eq_mapDomain I hT c hc)]
  by_cases h : cocharLatticeOf I c hc α = n
  · rw [ite_eq_left h, ite_eq_left (by rw [← h]; rfl)]
  · have h2 : ¬ (cocharLatticeULift I c hc α = ULift.up n) := fun h' =>
      h (congrArg ULift.down h')
    rw [ite_eq_right h, ite_eq_right h2]

/-- The weight-`n` component for `c` of `D ∈ Lie G` is the sum of its `α`-components over the
`α` with `⟨α, c⟩ = n`. -/
theorem pdWeightProj_eq_sum [Algebra.FiniteType k A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c) (n : ℤ)
    {S : Finset (CharLattice k I)}
    (hS : ∀ (D : PointDerivation k A) (α : CharLattice k I), α ∉ S →
      torusWeightProj I hT α D = 0)
    [DecidablePred fun α : CharLattice k I => cocharLatticeOf I c hc α = n]
    (D : PointDerivation k A) :
    pdWeightProj c n D =
      ∑ α ∈ S.filter (fun α => cocharLatticeOf I c hc α = n),
        torusWeightProj I hT α D := by
  classical
  conv_lhs => rw [← torusWeightProj_sum I hT hS (pdWeightProj c n D)]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [torusWeightProj_pdWeightProj I hT c hc]
  congr

/-- Vanishing of the components of `D ∈ Lie G` for `c` in a set of weights, in terms of the
components for `T`. -/
theorem forall_pdWeightProj_eq_zero_iff [Algebra.FiniteType k A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)
    (p : ℤ → Prop) (D : PointDerivation k A) :
    (∀ n, p n → pdWeightProj c n D = 0) ↔
      ∀ α, p (cocharLatticeOf I c hc α) → torusWeightProj I hT α D = 0 := by
  classical
  constructor
  · intro h α hα
    have h1 := torusWeightProj_pdWeightProj I hT c hc α (cocharLatticeOf I c hc α) D
    rw [ite_eq_left rfl, h _ hα, map_zero] at h1
    exact h1.symm
  · intro h n hn
    obtain ⟨S, hS⟩ := exists_finset_torusWeightProj_eq_zero I hT
    rw [← torusWeightProj_sum I hT hS (pdWeightProj c n D)]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [torusWeightProj_pdWeightProj I hT c hc]
    by_cases e : cocharLatticeOf I c hc α = n
    · rw [ite_eq_left e]; exact h α (by rw [e]; exact hn)
    · rw [ite_eq_right e]

/-- `Lie L_G(c)` is the sum of the weight spaces of `T` with `⟨α, c⟩ = 0`. -/
theorem pointDerivationKill_dynamicLeviIdeal_eq_iSup [Algebra.FiniteType k A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c) :
    pointDerivationKill (k := k) (dynamicLeviIdeal k A c) =
      ⨆ α, ⨆ (_ : cocharLatticeOf I c hc α = 0), pdWeightSpace I hT α := by
  ext D
  exact (mem_pointDerivationKill_dynamicLevi_iff c D).trans
    ((forall_pdWeightProj_eq_zero_iff I hT c hc (fun n => n ≠ 0) D).trans
      (mem_iSup_pdWeightSpace_iff I hT _ D).symm)

/-- `Lie P_G(c)` is the sum of the weight spaces of `T` with `⟨α, c⟩ ≥ 0`. -/
theorem pointDerivationKill_dynamicParabolicIdeal_eq_iSup [Algebra.FiniteType k A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c) :
    pointDerivationKill (k := k) (dynamicParabolicIdeal k A c) =
      ⨆ α, ⨆ (_ : 0 ≤ cocharLatticeOf I c hc α), pdWeightSpace I hT α := by
  ext D
  have h3 : (∀ α, cocharLatticeOf I c hc α < 0 → torusWeightProj I hT α D = 0) ↔
      (∀ α, ¬ 0 ≤ cocharLatticeOf I c hc α → torusWeightProj I hT α D = 0) :=
    forall_congr' fun α => by rw [not_le]
  exact (mem_pointDerivationKill_dynamicParabolic_iff c D).trans
    ((forall_pdWeightProj_eq_zero_iff I hT c hc (fun n => n < 0) D).trans
      (h3.trans (mem_iSup_pdWeightSpace_iff I hT _ D).symm))

/-- `Lie U_G(c)` is the sum of the weight spaces of `T` with `⟨α, c⟩ > 0`. -/
theorem pointDerivationKill_dynamicUnipotentIdeal_eq_iSup [Algebra.FiniteType k A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c) :
    pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c) =
      ⨆ α, ⨆ (_ : 0 < cocharLatticeOf I c hc α), pdWeightSpace I hT α := by
  ext D
  have h3 : (∀ α, cocharLatticeOf I c hc α ≤ 0 → torusWeightProj I hT α D = 0) ↔
      (∀ α, ¬ 0 < cocharLatticeOf I c hc α → torusWeightProj I hT α D = 0) :=
    forall_congr' fun α => by rw [not_lt]
  exact (mem_pointDerivationKill_dynamicUnipotent_iff c D).trans
    ((forall_pdWeightProj_eq_zero_iff I hT c hc (fun n => n ≤ 0) D).trans
      (h3.trans (mem_iSup_pdWeightSpace_iff I hT _ D).symm))

/-- `Lie U_G(-c)` is the sum of the weight spaces of `T` with `⟨α, c⟩ < 0`. -/
theorem pointDerivationKill_dynamicUnipotentIdeal_neg_eq_iSup [Algebra.FiniteType k A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c) :
    pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c.neg) =
      ⨆ α, ⨆ (_ : cocharLatticeOf I c hc α < 0), pdWeightSpace I hT α := by
  ext D
  have h3 : (∀ α, 0 ≤ cocharLatticeOf I c hc α → torusWeightProj I hT α D = 0) ↔
      (∀ α, ¬ cocharLatticeOf I c hc α < 0 → torusWeightProj I hT α D = 0) :=
    forall_congr' fun α => by rw [not_lt]
  exact (mem_pointDerivationKill_dynamicUnipotent_neg_iff c D).trans
    ((forall_pdWeightProj_eq_zero_iff I hT c hc (fun n => 0 ≤ n) D).trans
      (h3.trans (mem_iSup_pdWeightSpace_iff I hT _ D).symm))

end TorusWeights

/-! ### Lattice lemmas -/

section Lattice

variable {X : Type*} [AddZeroClass X]

/-- For additive maps `y₀, y₁ : X → ℤ` and a finite set `F`, the map `M • y₀ + y₁` for `M` large
has the sign of `y₀` at each point of `F` where `y₀` does not vanish, and the value of `y₁` at
the others. -/
lemma exists_nat_forall_smul_add_sign (F : Finset X) (y₀ y₁ : X →+ ℤ) :
    ∃ N : ℕ, ∀ M ≥ N, ∀ α ∈ F, (0 < y₀ α → 0 < (M • y₀ + y₁) α) ∧
      (y₀ α < 0 → (M • y₀ + y₁) α < 0) ∧ (y₀ α = 0 → (M • y₀ + y₁) α = y₁ α) := by
  refine ⟨(∑ β ∈ F, |y₁ β|).toNat + 1, fun M hM α hα => ?_⟩
  have h0 : (0 : ℤ) ≤ ∑ β ∈ F, |y₁ β| := Finset.sum_nonneg fun β _ => abs_nonneg _
  have h1 : |y₁ α| ≤ ∑ β ∈ F, |y₁ β| :=
    Finset.single_le_sum (f := fun β => |y₁ β|) (fun β _ => abs_nonneg _) hα
  have h2 : |y₁ α| < (M : ℤ) := by
    have : ((∑ β ∈ F, |y₁ β|).toNat : ℤ) = ∑ β ∈ F, |y₁ β| := Int.toNat_of_nonneg h0
    have hM' : (((∑ β ∈ F, |y₁ β|).toNat + 1 : ℕ) : ℤ) ≤ M := by exact_mod_cast hM
    push_cast at hM'
    omega
  have h3 : (M • y₀ + y₁) α = M * y₀ α + y₁ α := by
    rw [AddMonoidHom.add_apply, AddMonoidHom.smul_apply, nsmul_eq_mul]
  have h4 := abs_lt.mp h2
  have hM0 : (0 : ℤ) ≤ M := Int.natCast_nonneg M
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h3]; nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ y₀ α from h) hM0]
  · rw [h3]; nlinarith [mul_le_mul_of_nonneg_left (show y₀ α ≤ -1 by omega) hM0]
  · rw [h3, h, mul_zero, zero_add]

/-- If additive maps to `ℤ` separate the points of `X` from `0`, then some additive map to `ℤ`
vanishes at no point of a given finite set of nonzero elements. -/
lemma exists_addMonoidHom_forall_ne_zero (sep : ∀ x : X, x ≠ 0 → ∃ y : X →+ ℤ, y x ≠ 0)
    (F : Finset X) (hF : ∀ α ∈ F, α ≠ 0) : ∃ y : X →+ ℤ, ∀ α ∈ F, y α ≠ 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0, fun α hα => absurd hα (Finset.notMem_empty α)⟩
  | insert a s ha ih =>
    obtain ⟨y, hy⟩ := ih fun α hα => hF α (Finset.mem_insert_of_mem hα)
    obtain ⟨z, hz⟩ := sep a (hF a (Finset.mem_insert_self a s))
    obtain ⟨N, hN⟩ := exists_nat_forall_smul_add_sign (insert a s) y z
    refine ⟨N • y + z, fun α hα => ?_⟩
    obtain ⟨hpos, hneg, hzero⟩ := hN N le_rfl α hα
    rcases lt_trichotomy (y α) 0 with h | h | h
    · exact (hneg h).ne
    · rw [hzero h]
      rcases Finset.mem_insert.mp hα with rfl | hα'
      · exact hz
      · exact absurd h (hy α hα')
    · exact (hpos h).ne'

end Lattice

/-! ### Subgroups with full Lie algebra, and cocharacters of subgroups -/

section Subgroup

variable {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]

/-- A reduced closed subgroup of a connected group `G` with Lie algebra `Lie G` is `G`. -/
theorem eq_bot_of_pointDerivationKill_eq_top [IsDomain A] [Algebra.FiniteType k A]
    (J : Ideal A) [J.IsHopfIdeal k] [_root_.IsReduced (A ⧸ J)]
    (h : pointDerivationKill (k := k) J = ⊤) : J = ⊥ := by
  by_contra hne
  have _ : Algebra.FiniteType k (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
  have hdimA := algDim_eq_finrank_pointDerivation (k := k) (A := A)
  have hdimJ := algDim_eq_finrank_pointDerivation (k := k) (A := A ⧸ J)
  have htop : J ≠ ⊤ := fun h => by
    have h1 : (1 : A) ∈ J.restrictScalars k := by
      rw [Submodule.restrictScalars_mem, h]; exact Submodule.mem_top
    have h2 := Submodule.IsCoideal.counit_eq_zero (I := J.restrictScalars k) h1
    rw [Bialgebra.counit_one] at h2
    exact one_ne_zero h2
  have hlt := algDim_quotient_lt_of_ne_bot (k := k) hne htop
  rw [← hdimA, ← hdimJ, (pointDerivationQuotEquiv (k := k) J).finrank_eq, h, finrank_top] at hlt
  exact lt_irrefl _ hlt

omit [IsAlgClosed k] in
/-- Pullback of `T`-points along a homomorphism of Hopf algebras. -/
noncomputable def pointsPullHom (f : A →ₐc[k] B) (T : Type u) [CommRing T] [Algebra k T] :
    WithConv (B →ₐ[k] T) →* WithConv (A →ₐ[k] T) where
  toFun g := WithConv.toConv (g.ofConv.comp f.toAlgHom)
  map_one' := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro b
    exact congrArg (algebraMap k T) (LinearMap.congr_fun f.counit_comp b)
  map_mul' g₁ g₂ := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro b
    have h1 := LinearMap.congr_fun f.map_comp_comul b
    simp only [LinearMap.comp_apply] at h1
    change (TensorProduct.map f.toLinearMap f.toLinearMap) (Coalgebra.comul (R := k) b) =
      Coalgebra.comul (R := k) (f b) at h1
    change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map g₁.ofConv g₂.ofConv)
      (Coalgebra.comul (R := k) (f b))) =
      (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map (g₁.ofConv.comp f.toAlgHom)
        (g₂.ofConv.comp f.toAlgHom)) (Coalgebra.comul (R := k) b))
    rw [← h1]
    have h2 : (Algebra.TensorProduct.lmul' k (S := T)).toLinearMap ∘ₗ
        (TensorProduct.map g₁.ofConv.toLinearMap g₂.ofConv.toLinearMap ∘ₗ
          TensorProduct.map f.toLinearMap f.toLinearMap) =
        (Algebra.TensorProduct.lmul' k (S := T)).toLinearMap ∘ₗ
          TensorProduct.map (g₁.ofConv.comp f.toAlgHom).toLinearMap
            (g₂.ofConv.comp f.toAlgHom).toLinearMap := by
      apply TensorProduct.ext'; intro x y; rfl
    exact LinearMap.congr_fun h2 (Coalgebra.comul (R := k) b)

omit [IsAlgClosed k] in
lemma pointsPullHom_ofConv_apply (f : A →ₐc[k] B) (T : Type u) [CommRing T] [Algebra k T]
    (g : WithConv (B →ₐ[k] T)) (a : A) : (pointsPullHom f T g).ofConv a = g.ofConv (f a) := rfl

variable (J : Ideal A) [J.IsHopfIdeal k]

omit [IsAlgClosed k] in
/-- A cocharacter of `G` factoring through the closed subgroup `H = Spec (A ⧸ J)`, as a
cocharacter of `H`. -/
noncomputable def cocharRestrict (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hc : CocharFactorsThrough J c) : Cocharacter k ((Spec ↧(A ⧸ J)).asOver (Spec ↧k)) :=
  ⟨hopfSpecHom k (CommHopfAlgCat.ofHom (cocharQuot J c hc))⟩

omit [IsAlgClosed k] in
/-- The comorphism of `cocharRestrict J c hc` is induced by that of `c`. -/
lemma cocharAlg_cocharRestrict (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hc : CocharFactorsThrough J c) (a : A) :
    cocharAlg k (cocharRestrict J c hc) (Ideal.Quotient.mk J a) = cocharAlg k c a := by
  have h1 : cocharAlg k (cocharRestrict J c hc) = (cocharQuot J c hc).toAlgHom := by
    apply WithConv.toConv_injective
    apply (Spec.mapMulEquiv (R := k) (S := A ⧸ J) (T := GmHopf k)).injective
    rw [mapMulEquiv_cocharAlg]
    ext1; rfl
  rw [h1]; exact cocharQuot_mk J c hc a

omit [IsAlgClosed k] in
/-- Conjugation orbits under a cocharacter of `H = Spec (A ⧸ J)` are computed in `G`. -/
lemma pointsPullHom_orbitHom_cocharRestrict (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hc : CocharFactorsThrough J c) (T : Type u) [CommRing T] [Algebra k T]
    (g : WithConv ((A ⧸ J) →ₐ[k] T)) :
    pointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) J) (GmHopf T)
        (orbitHom k T (cocharRestrict J c hc) g) =
      orbitHom k T c (pointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) J) T g) := by
  dsimp only [orbitHom, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [map_mul, map_mul, map_inv]
  have hchar : pointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) J) (GmHopf T)
      (cocharT k T (cocharRestrict J c hc)) = cocharT k T c := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    change laurentMap k (Algebra.ofId k T)
        (cocharAlg k (cocharRestrict J c hc) (Ideal.Quotient.mk J a)) =
      laurentMap k (Algebra.ofId k T) (cocharAlg k c a)
    rw [cocharAlg_cocharRestrict]
  have hconst : pointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) J) (GmHopf T)
      (convPost k (A ⧸ J) (laurentConst k T) g) =
      convPost k A (laurentConst k T)
        (pointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) J) T g) := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    rw [pointsPullHom_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply,
      pointsPullHom_ofConv_apply]
  rw [hchar, hconst]

omit [IsAlgClosed k] in
/-- The weight components for a cocharacter of `H = Spec (A ⧸ J)` are induced from those on
`A`. -/
lemma dynCoeff_cocharRestrict (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hc : CocharFactorsThrough J c) (n : ℤ) (a : A) :
    dynCoeff k (cocharRestrict J c hc) n (Ideal.Quotient.mk J a) =
      Ideal.Quotient.mk J (dynCoeff k c n a) := by
  have h := pointsPullHom_orbitHom_cocharRestrict J c hc (A ⧸ J)
    (WithConv.toConv (AlgHom.id k (A ⧸ J)))
  have h2 : ((pointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) J) (GmHopf (A ⧸ J))
      (orbitHom k (A ⧸ J) (cocharRestrict J c hc)
        (WithConv.toConv (AlgHom.id k (A ⧸ J))))).ofConv a).coeff n =
      ((orbitHom k (A ⧸ J) c (pointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) J) (A ⧸ J)
        (WithConv.toConv (AlgHom.id k (A ⧸ J))))).ofConv a).coeff n := by rw [h]
  rw [pointsPullHom_ofConv_apply, orbitHom_coeff, orbitHom_coeff,
    pointsPullHom_ofConv_apply] at h2
  exact h2

omit [IsAlgClosed k] in
/-- The inclusion `Lie H → Lie G` for the closed subgroup `H = Spec (A ⧸ J)`. -/
noncomputable def pdRestrict (D : PointDerivation k (A ⧸ J)) : PointDerivation k A :=
  (pointDerivationQuotEquiv (k := k) J D).1

omit [IsAlgClosed k] in
lemma pdRestrict_apply (D : PointDerivation k (A ⧸ J)) (a : A) :
    pdRestrict J D a = D (Ideal.Quotient.mk J a) := rfl

omit [IsAlgClosed k] in
lemma pdRestrict_mem (D : PointDerivation k (A ⧸ J)) :
    pdRestrict J D ∈ pointDerivationKill (k := k) J :=
  (pointDerivationQuotEquiv (k := k) J D).2

omit [IsAlgClosed k] in
/-- The weight components for a cocharacter of `H = Spec (A ⧸ J)` on `Lie H` are the
restrictions of those on `Lie G`. -/
lemma pdWeightProj_cocharRestrict (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hc : CocharFactorsThrough J c) (n : ℤ) (D : PointDerivation k (A ⧸ J)) (a : A) :
    pdWeightProj (k := k) (A := A ⧸ J) (cocharRestrict J c hc) n D (Ideal.Quotient.mk J a) =
      pdWeightProj c n (pdRestrict J D) a := by
  rw [pdWeightProj_apply, pdWeightProj_apply, dynCoeff_cocharRestrict, pdRestrict_apply]

omit [IsAlgClosed k] in
/-- `L_H(c) ⊇ H ∩ L_G(c)` for a cocharacter `c` of the closed subgroup `H = Spec (A ⧸ J)`. -/
lemma dynamicLeviIdeal_le_comap_cocharRestrict (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hc : CocharFactorsThrough J c) :
    dynamicLeviIdeal k A c ≤
      (dynamicLeviIdeal k (A ⧸ J) (cocharRestrict J c hc)).comap (Ideal.Quotient.mk J) := by
  unfold dynamicLeviIdeal
  rw [Ideal.span_le]
  rintro _ ⟨a, n, hn, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_comap, ← dynCoeff_cocharRestrict J c hc n a]
  exact Ideal.subset_span ⟨_, n, hn, rfl⟩

omit [IsAlgClosed k] in
/-- `Lie L_H(c) = Lie H ∩ Lie L_G(c)` for a cocharacter `c` of the closed subgroup
`H = Spec (A ⧸ J)`. -/
lemma mem_pointDerivationKill_dynamicLeviIdeal_cocharRestrict_iff
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough J c)
    (D : PointDerivation k (A ⧸ J)) :
    D ∈ pointDerivationKill (k := k) (dynamicLeviIdeal k (A ⧸ J) (cocharRestrict J c hc)) ↔
      pdRestrict J D ∈ pointDerivationKill (k := k) (dynamicLeviIdeal k A c) := by
  constructor
  · intro h
    refine (mem_pointDerivationKill_dynamicLevi_iff c _).mpr fun n hn => ?_
    have h' := (mem_pointDerivationKill_dynamicLevi_iff _ D).mp h n hn
    ext a; rw [← pdWeightProj_cocharRestrict J c hc, h']; rfl
  · intro h
    refine (mem_pointDerivationKill_dynamicLevi_iff _ D).mpr fun n hn => ?_
    have h' := (mem_pointDerivationKill_dynamicLevi_iff c _).mp h n hn
    ext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [pdWeightProj_cocharRestrict J c hc, h']; rfl

/-- A connected closed subgroup `H = Spec (A ⧸ J)` of `G` containing the image of the
cocharacter `c`, with `Lie H ⊆ Lie L_G(c)`, is contained in `L_G(c)`. -/
theorem dynamicLeviIdeal_le_of_pointDerivationKill_le [Algebra.FiniteType k A] [IsDomain (A ⧸ J)]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough J c)
    (h : pointDerivationKill (k := k) J ≤ pointDerivationKill (k := k) (dynamicLeviIdeal k A c)) :
    dynamicLeviIdeal k A c ≤ J := by
  have _ : Algebra.FiniteType k (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
  have _ : IsDomain ((A ⧸ J) ⧸ dynamicLeviIdeal k (A ⧸ J) (cocharRestrict J c hc)) :=
    isDomain_dynamicLevi _
  have hbot : dynamicLeviIdeal k (A ⧸ J) (cocharRestrict J c hc) = ⊥ := by
    apply eq_bot_of_pointDerivationKill_eq_top (k := k)
    rw [eq_top_iff]
    intro D _
    rw [mem_pointDerivationKill_dynamicLeviIdeal_cocharRestrict_iff]
    exact h (pdRestrict_mem J D)
  intro a ha
  have h1 := dynamicLeviIdeal_le_comap_cocharRestrict J c hc ha
  rw [hbot] at h1
  exact Ideal.Quotient.eq_zero_iff_mem.mp h1

end Subgroup

/-! ### Comparison of Levi subgroups containing a torus, and regular cocharacters -/

section Comparison

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
variable (I : Ideal A) [I.IsHopfIdeal k] (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))

/-- Containment of sums of weight spaces of `T` is tested on the weights of `T` on `Lie G`. -/
theorem iSup_pdWeightSpace_le_iff (q q' : CharLattice k I → Prop) :
    (⨆ α, ⨆ (_ : q α), pdWeightSpace I hT α) ≤ (⨆ α, ⨆ (_ : q' α), pdWeightSpace I hT α) ↔
      ∀ α, pdWeightSpace I hT α ≠ ⊥ → q α → q' α := by
  constructor
  · intro h α hα hq
    by_contra hq'
    obtain ⟨D, hD, hD0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα
    have h1 : D ∈ ⨆ β, ⨆ (_ : q' β), pdWeightSpace I hT β :=
      h (Submodule.mem_iSup_of_mem α (Submodule.mem_iSup_of_mem hq hD))
    have h2 := (mem_iSup_pdWeightSpace_iff I hT q' D).mp h1 α hq'
    rw [(mem_pdWeightSpace_iff I hT α D).mp hD] at h2
    exact hD0 h2
  · intro h
    refine iSup₂_le fun α hα => ?_
    by_cases hb : pdWeightSpace I hT α = ⊥
    · rw [hb]; exact bot_le
    · exact le_iSup₂_of_le α (h α hb hα) le_rfl

/-- **Comparison of Levi subgroups containing `T`**: for cocharacters `c`, `c'` through the torus
`T` of the connected group `G`, `L_G(c') ≤ L_G(c)` iff every root vanishing on `c'` vanishes on
`c`. -/
theorem dynamicLeviIdeal_le_dynamicLeviIdeal_iff [IsDomain A] [IsDomain (A ⧸ I)]
    (c c' : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hc : CocharFactorsThrough I c) (hc' : CocharFactorsThrough I c') :
    dynamicLeviIdeal k A c ≤ dynamicLeviIdeal k A c' ↔
      ∀ α ∈ rootSet I hT, cocharLatticeOf I c' hc' α = 0 → cocharLatticeOf I c hc α = 0 := by
  have key : pointDerivationKill (k := k) (dynamicLeviIdeal k A c') ≤
        pointDerivationKill (k := k) (dynamicLeviIdeal k A c) ↔
      ∀ α ∈ rootSet I hT, cocharLatticeOf I c' hc' α = 0 → cocharLatticeOf I c hc α = 0 := by
    rw [pointDerivationKill_dynamicLeviIdeal_eq_iSup I hT c hc,
      pointDerivationKill_dynamicLeviIdeal_eq_iSup I hT c' hc', iSup_pdWeightSpace_le_iff]
    constructor
    · intro h α hα; exact h α hα.2
    · intro h α hα hα'
      by_cases h0 : α = 0
      · rw [h0, map_zero]
      · exact h α ⟨h0, hα⟩ hα'
  rw [← key]
  constructor
  · intro h D hD x hx; exact hD x (h hx)
  · intro h
    have _ : IsDomain (A ⧸ dynamicLeviIdeal k A c') := isDomain_dynamicLevi c'
    have hle : dynamicLeviIdeal k A c' ≤ I :=
      dynamicLeviIdeal_le_of_cocharFactorsThrough ⟨inferInstance, inferInstance, hT⟩ hc'
    exact dynamicLeviIdeal_le_of_pointDerivationKill_le _ c (fun a ha => hc a (hle ha)) h

/-- For cocharacters `c`, `c'` through the torus `T` of the connected group `G`:
`L_G(c) = L_G(c')` iff `c` and `c'` vanish on the same roots. -/
theorem dynamicLeviIdeal_eq_dynamicLeviIdeal_iff [IsDomain A] [IsDomain (A ⧸ I)]
    (c c' : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hc : CocharFactorsThrough I c) (hc' : CocharFactorsThrough I c') :
    dynamicLeviIdeal k A c = dynamicLeviIdeal k A c' ↔
      ∀ α ∈ rootSet I hT, cocharLatticeOf I c hc α = 0 ↔ cocharLatticeOf I c' hc' α = 0 := by
  rw [le_antisymm_iff, dynamicLeviIdeal_le_dynamicLeviIdeal_iff I hT c c' hc hc',
    dynamicLeviIdeal_le_dynamicLeviIdeal_iff I hT c' c hc' hc]
  exact ⟨fun h α hα => ⟨h.2 α hα, h.1 α hα⟩, fun h => ⟨fun α hα => (h α hα).2, fun α hα => (h α hα).1⟩⟩

/-- `y ∈ Y(T)` is regular if it vanishes on no root of `G` with respect to `T`. -/
def IsRegularCochar (y : CocharLattice k I) : Prop := ∀ α ∈ rootSet I hT, y α ≠ 0

omit [Algebra.FiniteType k A] in
include hT in
/-- Some element of `Y(T)` vanishes at no point of a given finite set of nonzero characters. -/
theorem exists_cocharLattice_forall_ne_zero (F : Finset (CharLattice k I))
    (hF : ∀ α ∈ F, α ≠ 0) : ∃ y : CocharLattice k I, ∀ α ∈ F, y α ≠ 0 :=
  exists_addMonoidHom_forall_ne_zero (fun _ hx => exists_cocharLattice_apply_ne_zero I hT hx) F hF

/-- Regular elements of `Y(T)` exist. -/
theorem exists_isRegularCochar : ∃ y : CocharLattice k I, IsRegularCochar I hT y := by
  obtain ⟨y, hy⟩ := exists_cocharLattice_forall_ne_zero I hT (finite_rootSet I hT).toFinset
    fun α hα => ((finite_rootSet I hT).mem_toFinset.mp hα).1
  exact ⟨y, fun α hα => hy α ((finite_rootSet I hT).mem_toFinset.mpr hα)⟩

/-- For `y₀ ∈ Y(T)` and `y₁ ∈ Y(T)` regular, `M • y₀ + y₁` for `M` large is regular, has the
sign of `y₀` on each root where `y₀` does not vanish, and agrees with `y₁` on the other roots. -/
theorem exists_nat_forall_isRegularCochar_smul_add (y₀ y₁ : CocharLattice k I)
    (h₁ : IsRegularCochar I hT y₁) :
    ∃ N : ℕ, ∀ M ≥ N, IsRegularCochar I hT (M • y₀ + y₁) ∧
      ∀ α ∈ rootSet I hT, (0 < y₀ α → 0 < (M • y₀ + y₁) α) ∧
        (y₀ α < 0 → (M • y₀ + y₁) α < 0) ∧ (y₀ α = 0 → (M • y₀ + y₁) α = y₁ α) := by
  obtain ⟨N, hN⟩ := exists_nat_forall_smul_add_sign (finite_rootSet I hT).toFinset y₀ y₁
  refine ⟨N, fun M hM => ?_⟩
  have h : ∀ α ∈ rootSet I hT, (0 < y₀ α → 0 < (M • y₀ + y₁) α) ∧
      (y₀ α < 0 → (M • y₀ + y₁) α < 0) ∧ (y₀ α = 0 → (M • y₀ + y₁) α = y₁ α) :=
    fun α hα => hN M hM α ((finite_rootSet I hT).mem_toFinset.mpr hα)
  refine ⟨fun α hα => ?_, h⟩
  obtain ⟨hpos, hneg, hzero⟩ := h α hα
  rcases lt_trichotomy (y₀ α) 0 with h0 | h0 | h0
  · exact (hneg h0).ne
  · rw [hzero h0]; exact h₁ α hα
  · exact (hpos h0).ne'

end Comparison

section Reductive

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]

/-- In a connected reductive group `G` with maximal torus `T`, the zero weight space of `T` on
`Lie G` is `Lie T`. -/
theorem pdWeightSpace_zero_of_isReductive
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I) :
    pdWeightSpace I hT.isTorus 0 = pointDerivationKill (k := k) I := by
  rw [pdWeightSpace_zero, centralizerIdeal_maximalTorus_eq_self hred I hT.isTorus hT.forall_eq]

/-- In a connected reductive group `G` with maximal torus `T`: `L_G(c) = T` for every
cocharacter `c` through `T` whose class in `Y(T)` is regular. -/
theorem dynamicLeviIdeal_eq_of_isRegularCochar
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)
    (hreg : IsRegularCochar I hT.isTorus (cocharLatticeOf I c hc)) :
    dynamicLeviIdeal k A c = I := by
  apply le_antisymm (dynamicLeviIdeal_le_of_cocharFactorsThrough hT.toIsTorusIdeal hc)
  obtain ⟨c₀, h₀⟩ := exists_cochar_centralizer_isTorus_eq_dynamicLevi I hT.isTorus
  rw [centralizerIdeal_maximalTorus_eq_self hred I hT.isTorus hT.forall_eq] at h₀
  have hc₀ : CocharFactorsThrough I c₀ :=
    cocharFactorsThrough_of_dynamicLeviIdeal_le c₀ hT (le_of_eq h₀.symm)
  rw [h₀]
  exact (dynamicLeviIdeal_le_dynamicLeviIdeal_iff I hT.isTorus c₀ c hc₀ hc).mpr
    fun α hα h => absurd h (hreg α hα)

end Reductive

/-! ### Cocharacters vanishing on a given character -/

section RankOne

/-- A version of `exists_addMonoidHom_forall_ne_zero` inside a family `P` of additive maps
closed under `(y, z) ↦ N • y + z`. -/
lemma exists_addMonoidHom_forall_ne_zero_of_closed {X : Type*} [AddZeroClass X]
    (P : (X →+ ℤ) → Prop) (h0 : P 0) (hP : ∀ (N : ℕ) (y z : X →+ ℤ), P y → P z → P (N • y + z))
    (F : Finset X) (sep : ∀ x ∈ F, ∃ y : X →+ ℤ, P y ∧ y x ≠ 0) :
    ∃ y : X →+ ℤ, P y ∧ ∀ α ∈ F, y α ≠ 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0, h0, fun α hα => absurd hα (Finset.notMem_empty α)⟩
  | insert a s ha ih =>
    obtain ⟨y, hyP, hy⟩ := ih fun x hx => sep x (Finset.mem_insert_of_mem hx)
    obtain ⟨z, hzP, hz⟩ := sep a (Finset.mem_insert_self a s)
    obtain ⟨N, hN⟩ := exists_nat_forall_smul_add_sign (insert a s) y z
    refine ⟨N • y + z, hP N y z hyP hzP, fun α hα => ?_⟩
    obtain ⟨hpos, hneg, hzero⟩ := hN N le_rfl α hα
    rcases lt_trichotomy (y α) 0 with h | h | h
    · exact (hneg h).ne
    · rw [hzero h]
      rcases Finset.mem_insert.mp hα with rfl | hα'
      · exact hz
      · exact absurd h (hy α hα')
    · exact (hpos h).ne'

/-- In `ℤ ^ r`: if no nonzero multiple of `b` is a multiple of `a`, then some additive map to
`ℤ` vanishes at `a` and not at `b`. -/
lemma exists_addMonoidHom_pi_eq_zero_ne_zero {r : ℕ} (a b : Fin r → ℤ)
    (h : ∀ m n : ℤ, m ≠ 0 → m • b ≠ n • a) :
    ∃ y : (Fin r → ℤ) →+ ℤ, y a = 0 ∧ y b ≠ 0 := by
  by_contra hne
  have hall : ∀ y : (Fin r → ℤ) →+ ℤ, y a = 0 → y b = 0 := fun y hy => by
    by_contra hb; exact hne ⟨y, hy, hb⟩
  by_cases ha : a = 0
  · have hb : b ≠ 0 := fun hb => h 1 0 one_ne_zero (by rw [hb, ha, smul_zero, smul_zero])
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
    exact hi (hall (Pi.evalAddMonoidHom (fun _ => ℤ) i) (by rw [ha]; rfl))
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    refine h (a i) (b i) hi (funext fun j => ?_)
    have hj := hall (a i • Pi.evalAddMonoidHom (fun _ => ℤ) j -
        a j • Pi.evalAddMonoidHom (fun _ => ℤ) i)
      (by
        rw [AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, AddMonoidHom.smul_apply,
          Pi.evalAddMonoidHom_apply, Pi.evalAddMonoidHom_apply, smul_eq_mul, smul_eq_mul]
        ring)
    rw [AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, AddMonoidHom.smul_apply,
      Pi.evalAddMonoidHom_apply, Pi.evalAddMonoidHom_apply, smul_eq_mul, smul_eq_mul] at hj
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    linarith

variable {A : Type u} [CommRing A] [HopfAlgebra k A]
variable (I : Ideal A) [I.IsHopfIdeal k] (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))

include hT in
/-- For `α ∈ X(T)` and finitely many `β ∈ X(T)` with no nonzero multiple in `ℤ α`, some
`y ∈ Y(T)` vanishes at `α` and at none of the `β`. -/
theorem exists_cocharLattice_eq_zero_forall_ne_zero (α : CharLattice k I)
    (F : Finset (CharLattice k I)) (hF : ∀ β ∈ F, ∀ m n : ℤ, m ≠ 0 → m • β ≠ n • α) :
    ∃ y : CocharLattice k I, y α = 0 ∧ ∀ β ∈ F, y β ≠ 0 := by
  obtain ⟨r, ⟨φ⟩⟩ := exists_charLattice_addEquiv I hT
  refine exists_addMonoidHom_forall_ne_zero_of_closed (fun y : CocharLattice k I => y α = 0)
    rfl (fun N y z hy hz => ?_) F fun β hβ => ?_
  · change (N • y + z) α = 0
    rw [AddMonoidHom.add_apply, AddMonoidHom.smul_apply, hy, hz, smul_zero, add_zero]
  · obtain ⟨y', hy'a, hy'b⟩ := exists_addMonoidHom_pi_eq_zero_ne_zero (φ α) (φ β)
      fun m n hm hmn => hF β hβ m n hm (φ.injective (by rw [map_zsmul, map_zsmul]; exact hmn))
    exact ⟨y'.comp φ.toAddMonoidHom, hy'a, hy'b⟩

/-- **The Levi subgroup attached to a character**: for `α ∈ X(T)` there is a cocharacter `c`
through `T` with `⟨α, c⟩ = 0` such that a root `β` vanishes on `c` iff a nonzero multiple of `β`
lies in `ℤ α`. Then `Lie L_G(c)` is the sum of the weight spaces for the `β ∈ X(T)` with a
nonzero multiple in `ℤ α`. (If `α ≠ 0` then `L_G(c)` is the centraliser of the subtorus
`(ker α)°` of `T`; this is not proved here.) -/
theorem exists_cochar_forall_rootSet_eq_zero_iff [Algebra.FiniteType k A] (α : CharLattice k I) :
    ∃ (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c),
      cocharLatticeOf I c hc α = 0 ∧
      (∀ β ∈ rootSet I hT, cocharLatticeOf I c hc β = 0 ↔ ∃ m n : ℤ, m ≠ 0 ∧ m • β = n • α) ∧
      pointDerivationKill (k := k) (dynamicLeviIdeal k A c) =
        ⨆ β, ⨆ (_ : ∃ m n : ℤ, m ≠ 0 ∧ m • β = n • α), pdWeightSpace I hT β := by
  classical
  obtain ⟨y, hyα, hy⟩ := exists_cocharLattice_eq_zero_forall_ne_zero I hT α
    ((finite_rootSet I hT).toFinset.filter fun β => ¬ ∃ m n : ℤ, m ≠ 0 ∧ m • β = n • α)
    fun β hβ m n hm hmn => (Finset.mem_filter.mp hβ).2 ⟨m, n, hm, hmn⟩
  obtain ⟨c, hc, rfl⟩ := exists_cocharLatticeOf_eq I hT y
  have hmul : ∀ β : CharLattice k I, (∃ m n : ℤ, m ≠ 0 ∧ m • β = n • α) →
      cocharLatticeOf I c hc β = 0 := by
    rintro β ⟨m, n, hm, hmn⟩
    have h1 := congrArg (cocharLatticeOf I c hc) hmn
    rw [map_zsmul, map_zsmul, hyα, smul_zero, smul_eq_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left hm
  have hroot : ∀ β ∈ rootSet I hT, cocharLatticeOf I c hc β = 0 ↔
      ∃ m n : ℤ, m ≠ 0 ∧ m • β = n • α := fun β hβ =>
    ⟨fun h0 => by
      by_contra hnot
      exact hy β (Finset.mem_filter.mpr ⟨(finite_rootSet I hT).mem_toFinset.mpr hβ, hnot⟩) h0,
     hmul β⟩
  refine ⟨c, hc, hyα, hroot, ?_⟩
  rw [pointDerivationKill_dynamicLeviIdeal_eq_iSup I hT c hc]
  apply le_antisymm
  · rw [iSup_pdWeightSpace_le_iff]
    intro β hβ h0
    by_cases hz : β = 0
    · exact ⟨1, 0, one_ne_zero, by rw [hz]; exact (one_zsmul _).trans (zero_zsmul _).symm⟩
    · exact (hroot β ⟨hz, hβ⟩).mp h0
  · rw [iSup_pdWeightSpace_le_iff]
    intro β _ h; exact hmul β h

end RankOne

/-! ### Comparison of parabolic subgroups containing a torus -/

section Parabolic

variable {A : Type u} [CommRing A] [HopfAlgebra k A]
variable (J : Ideal A) [J.IsHopfIdeal k]

omit [IsAlgClosed k] in
/-- `P_H(c) ⊇ H ∩ P_G(c)` for a cocharacter `c` of the closed subgroup `H = Spec (A ⧸ J)`. -/
lemma dynamicParabolicIdeal_le_comap_cocharRestrict
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough J c) :
    dynamicParabolicIdeal k A c ≤
      (dynamicParabolicIdeal k (A ⧸ J) (cocharRestrict J c hc)).comap (Ideal.Quotient.mk J) := by
  unfold dynamicParabolicIdeal
  rw [Ideal.span_le]
  rintro _ ⟨a, n, hn, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_comap, ← dynCoeff_cocharRestrict J c hc n a]
  exact Ideal.subset_span ⟨_, n, hn, rfl⟩

omit [IsAlgClosed k] in
/-- `Lie P_H(c) = Lie H ∩ Lie P_G(c)` for a cocharacter `c` of the closed subgroup
`H = Spec (A ⧸ J)`. -/
lemma mem_pointDerivationKill_dynamicParabolicIdeal_cocharRestrict_iff
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough J c)
    (D : PointDerivation k (A ⧸ J)) :
    D ∈ pointDerivationKill (k := k)
        (dynamicParabolicIdeal k (A ⧸ J) (cocharRestrict J c hc)) ↔
      pdRestrict J D ∈ pointDerivationKill (k := k) (dynamicParabolicIdeal k A c) := by
  constructor
  · intro h
    refine (mem_pointDerivationKill_dynamicParabolic_iff c _).mpr fun n hn => ?_
    have h' := (mem_pointDerivationKill_dynamicParabolic_iff _ D).mp h n hn
    ext a; rw [← pdWeightProj_cocharRestrict J c hc, h']; rfl
  · intro h
    refine (mem_pointDerivationKill_dynamicParabolic_iff _ D).mpr fun n hn => ?_
    have h' := (mem_pointDerivationKill_dynamicParabolic_iff c _).mp h n hn
    ext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [pdWeightProj_cocharRestrict J c hc, h']; rfl

/-- A connected closed subgroup `H = Spec (A ⧸ J)` of `G` containing the image of the
cocharacter `c`, with `Lie H ⊆ Lie P_G(c)`, is contained in `P_G(c)`. -/
theorem dynamicParabolicIdeal_le_of_pointDerivationKill_le [Algebra.FiniteType k A]
    [IsDomain (A ⧸ J)]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough J c)
    (h : pointDerivationKill (k := k) J ≤
      pointDerivationKill (k := k) (dynamicParabolicIdeal k A c)) :
    dynamicParabolicIdeal k A c ≤ J := by
  have _ : Algebra.FiniteType k (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
  have _ : IsDomain ((A ⧸ J) ⧸ dynamicParabolicIdeal k (A ⧸ J) (cocharRestrict J c hc)) :=
    isDomain_dynamicParabolic _
  have hbot : dynamicParabolicIdeal k (A ⧸ J) (cocharRestrict J c hc) = ⊥ := by
    apply eq_bot_of_pointDerivationKill_eq_top (k := k)
    rw [eq_top_iff]
    intro D _
    rw [mem_pointDerivationKill_dynamicParabolicIdeal_cocharRestrict_iff]
    exact h (pdRestrict_mem J D)
  intro a ha
  have h1 := dynamicParabolicIdeal_le_comap_cocharRestrict J c hc ha
  rw [hbot] at h1
  exact Ideal.Quotient.eq_zero_iff_mem.mp h1

variable [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))

/-- **Comparison of parabolic subgroups containing `T`**: for cocharacters `c`, `c'` through the
torus `T` of the connected group `G`, `P_G(c') ≤ P_G(c)` iff every root that is non-negative on
`c'` is non-negative on `c`. -/
theorem dynamicParabolicIdeal_le_dynamicParabolicIdeal_iff
    (c c' : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hc : CocharFactorsThrough I c) (hc' : CocharFactorsThrough I c') :
    dynamicParabolicIdeal k A c ≤ dynamicParabolicIdeal k A c' ↔
      ∀ α ∈ rootSet I hT, 0 ≤ cocharLatticeOf I c' hc' α → 0 ≤ cocharLatticeOf I c hc α := by
  have key : pointDerivationKill (k := k) (dynamicParabolicIdeal k A c') ≤
        pointDerivationKill (k := k) (dynamicParabolicIdeal k A c) ↔
      ∀ α ∈ rootSet I hT, 0 ≤ cocharLatticeOf I c' hc' α → 0 ≤ cocharLatticeOf I c hc α := by
    rw [pointDerivationKill_dynamicParabolicIdeal_eq_iSup I hT c hc,
      pointDerivationKill_dynamicParabolicIdeal_eq_iSup I hT c' hc', iSup_pdWeightSpace_le_iff]
    constructor
    · intro h α hα; exact h α hα.2
    · intro h α hα hα'
      by_cases h0 : α = 0
      · rw [h0, map_zero]
      · exact h α ⟨h0, hα⟩ hα'
  rw [← key]
  constructor
  · intro h D hD x hx; exact hD x (h hx)
  · intro h
    have _ : IsDomain (A ⧸ dynamicParabolicIdeal k A c') := isDomain_dynamicParabolic c'
    have hle : dynamicParabolicIdeal k A c' ≤ I :=
      (dynamicParabolicIdeal_le_dynamicLeviIdeal k A c').trans
        (dynamicLeviIdeal_le_of_cocharFactorsThrough ⟨inferInstance, inferInstance, hT⟩ hc')
    exact dynamicParabolicIdeal_le_of_pointDerivationKill_le _ c
      (fun a ha => hc a (hle ha)) h

/-- For cocharacters `c`, `c'` through the torus `T` of the connected group `G`:
`P_G(c) = P_G(c')` iff `c` and `c'` are non-negative on the same roots. -/
theorem dynamicParabolicIdeal_eq_dynamicParabolicIdeal_iff
    (c c' : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hc : CocharFactorsThrough I c) (hc' : CocharFactorsThrough I c') :
    dynamicParabolicIdeal k A c = dynamicParabolicIdeal k A c' ↔
      ∀ α ∈ rootSet I hT,
        0 ≤ cocharLatticeOf I c hc α ↔ 0 ≤ cocharLatticeOf I c' hc' α := by
  rw [le_antisymm_iff, dynamicParabolicIdeal_le_dynamicParabolicIdeal_iff I hT c c' hc hc',
    dynamicParabolicIdeal_le_dynamicParabolicIdeal_iff I hT c' c hc' hc]
  exact ⟨fun h α hα => ⟨h.2 α hα, h.1 α hα⟩,
    fun h => ⟨fun α hα => (h α hα).2, fun α hα => (h α hα).1⟩⟩

end Parabolic

/-! ### Cocharacters of a quotient group -/

section Quotient

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A] (J : Ideal A) [J.IsHopfIdeal k]

/-- A cocharacter of `K = Spec (A ⧸ J)`, as a cocharacter of `G = Spec A`. -/
noncomputable def cocharOfQuotient (γ : Cocharacter k ((Spec ↧(A ⧸ J)).asOver (Spec ↧k))) :
    Cocharacter k ((Spec ↧A).asOver (Spec ↧k)) :=
  ⟨hopfSpecHom k (CommHopfAlgCat.ofHom
    ((cocharBialgHom γ).comp (Bialgebra.Quotient.mkBialgHom (R := k) J)))⟩

lemma cocharAlg_cocharOfQuotient (γ : Cocharacter k ((Spec ↧(A ⧸ J)).asOver (Spec ↧k))) (a : A) :
    cocharAlg k (cocharOfQuotient J γ) a = cocharAlg k γ (Ideal.Quotient.mk J a) := by
  have h1 : cocharAlg k (cocharOfQuotient J γ) =
      ((cocharBialgHom γ).comp (Bialgebra.Quotient.mkBialgHom (R := k) J)).toAlgHom := by
    apply WithConv.toConv_injective
    apply (Spec.mapMulEquiv (R := k) (S := A) (T := GmHopf k)).injective
    rw [mapMulEquiv_cocharAlg]
    ext1; rfl
  rw [h1, ← cocharBialgHom_toAlgHom γ]
  rfl

lemma cocharFactorsThrough_cocharOfQuotient (γ : Cocharacter k ((Spec ↧(A ⧸ J)).asOver (Spec ↧k)))
    {I : Ideal A} {I' : Ideal (A ⧸ J)} (hI : ∀ a ∈ I, Ideal.Quotient.mk J a ∈ I')
    (hγ : CocharFactorsThrough I' γ) : CocharFactorsThrough I (cocharOfQuotient J γ) :=
  fun a ha => by rw [cocharAlg_cocharOfQuotient]; exact hγ _ (hI a ha)

/-- A cocharacter of `K = Spec (A ⧸ J)`, viewed in `G`, factors through `K`. -/
lemma cocharFactorsThrough_cocharOfQuotient_self
    (γ : Cocharacter k ((Spec ↧(A ⧸ J)).asOver (Spec ↧k))) :
    CocharFactorsThrough J (cocharOfQuotient J γ) := fun a ha => by
  rw [cocharAlg_cocharOfQuotient, Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]

lemma cocharRestrict_cocharOfQuotient (γ : Cocharacter k ((Spec ↧(A ⧸ J)).asOver (Spec ↧k)))
    (h : CocharFactorsThrough J (cocharOfQuotient J γ)) :
    cocharRestrict J (cocharOfQuotient J γ) h = γ := by
  have e : cocharAlg k (cocharRestrict J (cocharOfQuotient J γ) h) = cocharAlg k γ := by
    ext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [cocharAlg_cocharRestrict, cocharAlg_cocharOfQuotient]
  apply Cocharacter.ext
  calc (cocharRestrict J (cocharOfQuotient J γ) h).hom
      = Spec.mapMulEquiv (WithConv.toConv (cocharAlg k (cocharRestrict J (cocharOfQuotient J γ) h))) :=
        (mapMulEquiv_cocharAlg k _).symm
    _ = Spec.mapMulEquiv (WithConv.toConv (cocharAlg k γ)) := by rw [e]
    _ = γ.hom := mapMulEquiv_cocharAlg k _

end Quotient

end GroupScheme
end AlgebraicGeometry
