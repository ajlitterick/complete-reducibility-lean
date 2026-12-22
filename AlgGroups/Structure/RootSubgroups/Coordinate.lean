import AlgGroups.Structure.RootSubgroups.Basic
import AlgGroups.Structure.RootSubgroups.Polynomial
import AlgGroups.Structure.LeviCentre
import AlgGroups.Structure.SolvableTori
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# The coordinate of a root subgroup

Setting of `AlgGroups.Structure.RootSubgroups.Basic`: `G = Spec A` connected reductive over
`k = k̄`, `T = Spec (A ⧸ I)` a maximal torus, `α ∈ Φ(G, T)` a root, `U_α = Spec (A ⧸ I_{U_α})`
the root subgroup (`I_{U_α} = rootSubgroupIdeal I hT α`).

## Main definitions and statements

* (S1.d) `rootSubgroupQuotBialgEquiv`: the bridge `rootSubgroupQuotEquiv` as a bialgebra
  isomorphism `k[U_α] ≃ k[U_{C_α}(λ_α)]`.
* (S1.d) `rootSubgroupBialgEquiv hred hT hα : GaHopf k ≃ₐc[k] A ⧸ I_{U_α}`, the comorphism of an
  isomorphism `x_α : 𝔾ₐ ≅ U_α`, and `rootCoord hred hT hα`, the image of `X`; it is homogeneous of
  positive degree for the `λ_α`-grading (`rootCoord_mem_uniGradeSubmodule`).
* (S1.e) `torusPtChar t ht : X(T) → k`, the evaluation `χ ↦ χ(t)` of characters at a `k`-point `t`
  of `T`, and `Ad_of_mem_pdWeightSpace`: `Ad(t) D = α(t) D` for `D ∈ 𝔤_α`.
* (S1.e) `rootConj t ht`: the automorphism of `k[U_α]` induced by `conj_t`, and
  `rootConj_rootCoord`: `conj_t (x) = α(t) x` for the coordinate `x = rootCoord`.
* (S1.e) `rootPt a`: the `k`-point `x_α(a)` of `G`, and `torusPt_mul_rootPt_mul_inv`:
  `t · x_α(a) · t⁻¹ = x_α(α(t) a)`, the convention of `RootSubgroup.conj_eq`.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry

namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

section Bridge

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k]

omit [IsDomain A] in
/-- The coefficient ring `A ⧸ J` of the Levi subgroup `C_α` is of finite type. -/
lemma finiteType_rootLeviQuot (hT : IsMaxTorusIdeal k A I) (α : CharLattice k I) :
    Algebra.FiniteType k (A ⧸ rootLeviIdeal I hT α) :=
  Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective

omit [IsDomain A] in
lemma rootCochar_factors_rootLevi (hT : IsMaxTorusIdeal k A I) (α : CharLattice k I) :
    CocharFactorsThrough (rootLeviIdeal I hT α) (rootCochar I hT α) :=
  cocharFactorsThrough_rootLeviIdeal I hT α (rootCochar_factors I hT α)

/-- **Bridge (bialgebra form).** `rootSubgroupQuotEquiv` is an isomorphism of bialgebras
`k[U_α] ≅ k[U_{C_α}(λ_α)]`. -/
noncomputable def rootSubgroupQuotBialgEquiv (hT : IsMaxTorusIdeal k A I) (α : CharLattice k I) :
    (A ⧸ rootSubgroupIdeal I hT α) ≃ₐc[k]
      (A ⧸ rootLeviIdeal I hT α) ⧸ dynamicUnipotentIdeal k (A ⧸ rootLeviIdeal I hT α)
        (cocharRestrict (rootLeviIdeal I hT α) (rootCochar I hT α)
          (rootCochar_factors_rootLevi I hT α)) :=
  BialgEquiv.ofAlgEquiv
    (rootSubgroupQuotEquiv I hT α (rootCochar I hT α) (rootCochar_factors_rootLevi I hT α))
    (by
      apply Ideal.Quotient.algHom_ext
      ext a
      rfl)
    (by
      apply Ideal.Quotient.algHom_ext
      apply AlgHom.toLinearMap_injective
      apply LinearMap.ext
      intro a
      change Algebra.TensorProduct.map _ _ (Coalgebra.comul (R := k) (Ideal.Quotient.mk _ a)) =
        Coalgebra.comul (R := k) (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ a))
      rw [Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk]
      generalize Coalgebra.comul (R := k) a = z
      induction z using TensorProduct.inductionOn with
      | tmul p q => rfl
      | add p q hp hq => simp only [map_add] at hp hq ⊢; rw [hp, hq])

omit [IsDomain A] in
lemma rootSubgroupQuotBialgEquiv_mk (hT : IsMaxTorusIdeal k A I) (α : CharLattice k I) (a : A) :
    rootSubgroupQuotBialgEquiv I hT α (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (Ideal.Quotient.mk (rootLeviIdeal I hT α) a) :=
  rfl

end Bridge

/-! ### S1.d: `U_α ≅ 𝔾ₐ` -/

section Coordinate

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k]

/-- **S1.d.** `k[U_α] ≅ k[𝔾ₐ]` as bialgebras, the image of `X` in `k[U_{C_α}(λ_α)]` being
homogeneous of positive degree for the `λ_α`-grading. -/
theorem exists_rootSubgroupBialgEquiv (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) :
    ∃ (n₀ : ℕ) (e : GaHopf k ≃ₐc[k] A ⧸ rootSubgroupIdeal I hT α), 0 < n₀ ∧
      rootSubgroupQuotBialgEquiv I hT α (e (GaHopf.X k)) ∈
        uniGradeSubmodule (k := k) (A := A ⧸ rootLeviIdeal I hT α)
          (cocharRestrict (rootLeviIdeal I hT α) (rootCochar I hT α)
          (rootCochar_factors_rootLevi I hT α)) n₀ := by
  have _ := finiteType_rootLeviQuot I hT α
  have _ : _root_.IsReduced (A ⧸ rootLeviIdeal I hT α) := inferInstance
  set c' := cocharRestrict (rootLeviIdeal I hT α) (rootCochar I hT α)
    (rootCochar_factors_rootLevi I hT α)
  have hd : Module.finrank k (PointDerivation k
      ((A ⧸ rootLeviIdeal I hT α) ⧸ dynamicUnipotentIdeal k (A ⧸ rootLeviIdeal I hT α) c')) = 1 := by
    have _ : Algebra.FiniteType k
        ((A ⧸ rootLeviIdeal I hT α) ⧸ dynamicUnipotentIdeal k (A ⧸ rootLeviIdeal I hT α) c') :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
    have _ : _root_.IsReduced
        ((A ⧸ rootLeviIdeal I hT α) ⧸ dynamicUnipotentIdeal k (A ⧸ rootLeviIdeal I hT α) c') :=
      isReduced_dynamicUnipotent c'
    rw [algDim_eq_finrank_pointDerivation,
      ← algDim_eq_of_ringEquiv (rootSubgroupQuotBialgEquiv I hT α).toAlgEquiv.toRingEquiv]
    exact algDim_rootSubgroupIdeal I hred hT hα
  obtain ⟨n₀, x, e, hn₀, hx, hex⟩ := bialgEquiv_gaHopf_dynamicUnipotent c' hd
  refine ⟨n₀, e.trans (rootSubgroupQuotBialgEquiv I hT α).symm, hn₀, ?_⟩
  change rootSubgroupQuotBialgEquiv I hT α ((rootSubgroupQuotBialgEquiv I hT α).symm
    (e (GaHopf.X k))) ∈ _
  rw [BialgEquiv.apply_symm_apply, hex]
  exact hx

/-- **S1.d.** The comorphism `k[U_α] → k[𝔾ₐ]`, inverted: `x_α : 𝔾ₐ ≅ U_α`. -/
noncomputable def rootSubgroupBialgEquiv (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) :
    GaHopf k ≃ₐc[k] A ⧸ rootSubgroupIdeal I hT α :=
  (exists_rootSubgroupBialgEquiv I hred hT hα).choose_spec.choose

/-- The `λ_α`-degree of the coordinate of `U_α`. -/
noncomputable def rootCoordDeg (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) : ℕ :=
  (exists_rootSubgroupBialgEquiv I hred hT hα).choose

/-- **The coordinate `x` of `U_α`**: `k[U_α] = k[x]`, `x` primitive. -/
noncomputable def rootCoord (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) :
    A ⧸ rootSubgroupIdeal I hT α :=
  rootSubgroupBialgEquiv I hred hT hα (GaHopf.X k)

lemma rootCoordDeg_pos (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) :
    0 < rootCoordDeg I hred hT hα :=
  (exists_rootSubgroupBialgEquiv I hred hT hα).choose_spec.choose_spec.1

/-- The coordinate is homogeneous of positive degree for the `λ_α`-grading of `k[U_{C_α}(λ_α)]`. -/
lemma rootCoord_mem_uniGradeSubmodule (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) :
    rootSubgroupQuotBialgEquiv I hT α (rootCoord I hred hT hα) ∈
      uniGradeSubmodule (k := k) (A := A ⧸ rootLeviIdeal I hT α) (cocharRestrict (rootLeviIdeal I hT α) (rootCochar I hT α)
        (rootCochar_factors_rootLevi I hT α)) (rootCoordDeg I hred hT hα) :=
  (exists_rootSubgroupBialgEquiv I hred hT hα).choose_spec.choose_spec.2

end Coordinate

/-! ### S1.e: the action of `T(k)` on `Lie G` and on the coordinate of `U_α` -/

section TorusPoints

variable {A : Type u} [CommRing A] [HopfAlgebra k A]
variable (I : Ideal A) [I.IsHopfIdeal k]

/-- For a `k`-point `t` of `T = Spec (A ⧸ I)` (a `k`-point of `G` killing `I`), the evaluation
`χ ↦ χ(t)` of characters `χ ∈ X(T)` at `t`. -/
noncomputable def torusPtChar (t : WithConv (A →ₐ[k] k)) (ht : ∀ a ∈ I, t.ofConv a = 0) :
    Multiplicative (CharLattice k I) →* k where
  toFun m := Ideal.Quotient.liftₐ I t.ofConv ht (Additive.toMul (Multiplicative.toAdd m)).val
  map_one' := by simp
  map_mul' m n := by simp

omit [IsAlgClosed k] in
lemma torusPtChar_ofAdd (t : WithConv (A →ₐ[k] k)) (ht : ∀ a ∈ I, t.ofConv a = 0)
    (χ : CharLattice k I) :
    torusPtChar I t ht (Multiplicative.ofAdd χ) =
      Ideal.Quotient.liftₐ I t.ofConv ht (Additive.toMul χ).val := rfl

/-- A `k`-point of a torus `T` is the point of `T` given by evaluating characters at it. -/
lemma diagPoint_torusPtChar (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    (t : WithConv (A →ₐ[k] k)) (ht : ∀ a ∈ I, t.ofConv a = 0) :
    diagPoint (M := CharLattice k I) (torusChar I hT) (torusPtChar I t ht) = t := by
  have key : (AddMonoidAlgebra.lift k k (CharLattice k I) (torusPtChar I t ht)).comp
      (torusCharEquiv I hT).toBialgHom.toAlgHom = Ideal.Quotient.liftₐ I t.ofConv ht := by
    apply algHom_ext_groupLike (M := CharLattice k I) (torusCharEquiv I hT)
    intro x
    change AddMonoidAlgebra.lift k k (CharLattice k I) (torusPtChar I t ht)
      (torusCharEquiv I hT x.val) = _
    rw [torusCharEquiv_groupLike, AddMonoidAlgebra.lift_single, one_smul]
    rfl
  apply WithConv.ofConv_injective
  ext a
  exact AlgHom.congr_fun key (Ideal.Quotient.mk I a)

/-- Conjugation by the point `d = diagPoint φ ξ` of a diagonalisable subgroup scales a weight
vector of weight `m` by `ξ(m)`. -/
lemma conjAlgEquiv_diagPoint_diagConjCoeff [Algebra.FiniteType k A] [_root_.IsReduced A]
    {M : Type u} [AddCommGroup M] (φ : A →ₐc[k] AddMonoidAlgebra k M) (ξ : Multiplicative M →* k)
    (m : M) (a : A) :
    conjAlgEquiv (diagPoint φ ξ) (diagConjCoeff φ m a) =
      ξ (Multiplicative.ofAdd m) • diagConjCoeff φ m a := by
  classical
  apply sub_eq_zero.mp
  refine (isNilpotent_of_forall_algHom_eq_zero (k := k) fun h_alg => ?_).eq_zero
  let h : WithConv (A →ₐ[k] k) := WithConv.toConv h_alg
  rw [map_sub, map_smul, sub_eq_zero]
  have h1 := AlgHom.congr_fun (comp_conjAlgEquiv h (diagPoint φ ξ)) (diagConjCoeff φ m a)
  change h.ofConv (conjAlgEquiv (diagPoint φ ξ) (diagConjCoeff φ m a)) =
    (diagPoint φ ξ * h * (diagPoint φ ξ)⁻¹).ofConv (diagConjCoeff φ m a) at h1
  change h.ofConv (conjAlgEquiv (diagPoint φ ξ) (diagConjCoeff φ m a)) =
    ξ (Multiplicative.ofAdd m) • h.ofConv (diagConjCoeff φ m a)
  rw [h1, diagPoint_conj, convPost_ofConv_apply]
  have h2 : (diagOrbitHom k φ h).ofConv (diagConjCoeff φ m a) =
      AddMonoidAlgebra.single m (h.ofConv (diagConjCoeff φ m a)) := by
    apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro q
    rw [diagOrbitHom_coeff, diagConjCoeff_comp, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hq : m = q
    · subst hq; simp
    · simp [hq, Ne.symm hq]
  rw [h2, AddMonoidAlgebra.lift_single, smul_eq_mul, smul_eq_mul, mul_comm]

/-- **Weights of `T(k)` on `Lie G`.** For `D` in the `α`-weight space `𝔤_α` and `t ∈ T(k)`,
`D ∘ conj_t = α(t) D`, i.e. `Ad(t) D = α(t) D`. -/
theorem pointDerivation_conjAlgEquiv_of_mem_pdWeightSpace [Algebra.FiniteType k A]
    [_root_.IsReduced A] (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    (t : WithConv (A →ₐ[k] k)) (ht : ∀ a ∈ I, t.ofConv a = 0) {α : CharLattice k I}
    {D : PointDerivation k A} (hD : D ∈ pdWeightSpace I hT α) (a : A) :
    D (conjAlgEquiv t a) = torusPtChar I t ht (Multiplicative.ofAdd α) * D a := by
  classical
  set φ := torusChar I hT
  set ξ := torusPtChar I t ht
  have hpt : diagPoint φ ξ = t := diagPoint_torusPtChar I hT t ht
  have hproj := (mem_pdWeightSpace_iff I hT α D).1 hD
  have hDm : ∀ m : CharLattice k I, D (diagConjCoeff φ m a) = torusWeightProj I hT m D a :=
    fun _ => rfl
  have hne : ∀ m : CharLattice k I, m ≠ α → D (diagConjCoeff φ m a) = 0 := by
    intro m hm
    rw [hDm, ← hproj, torusWeightProj_comp, ite_eq_right hm]
    rfl
  have heq : D (diagConjCoeff φ α a) = D a := by
    rw [hDm, hproj]
  rw [← hpt]
  conv_lhs => rw [← diagConjCoeff_sum φ a]
  rw [map_sum, map_sum]
  simp_rw [conjAlgEquiv_diagPoint_diagConjCoeff, map_smul, smul_eq_mul]
  rw [Finset.sum_eq_single α (fun m _ hm => by rw [hne m hm, mul_zero]) (fun hα => ?_), heq]
  have h0 : diagConjCoeff φ α a = 0 := Finsupp.notMem_support_iff.mp hα
  rw [h0, map_zero, mul_zero]

/-- **Weights of `T(k)` on `Lie G`** (`Ad` form): `Ad(t) D = α(t) • D` for `D ∈ 𝔤_α`. -/
theorem Ad_of_mem_pdWeightSpace [Algebra.FiniteType k A]
    [_root_.IsReduced A] (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    (t : WithConv (A →ₐ[k] k)) (ht : ∀ a ∈ I, t.ofConv a = 0) {α : CharLattice k I}
    {D : PointDerivation k A} (hD : D ∈ pdWeightSpace I hT α) :
    Ad t D = torusPtChar I t ht (Multiplicative.ofAdd α) • D := by
  ext a
  rw [Ad_apply, pointDerivation_conjAlgEquiv_of_mem_pdWeightSpace I hT t ht hD a]
  rfl

end TorusPoints

section RootConj

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k]

omit [IsDomain A] [I.IsHopfIdeal k] in
/-- A `k`-point of `T` lies in the Levi subgroup `L_G(λ)` of a cocharacter `λ` through `T`. -/
lemma mem_leviSubgroup_of_torus (hT : IsMaxTorusIdeal k A I)
    {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} (hc : CocharFactorsThrough I c)
    (t : WithConv (A →ₐ[k] k)) (ht : ∀ a ∈ I, t.ofConv a = 0) : t ∈ leviSubgroup k k c :=
  (killsIdeal_levi_iff k t).mp fun x hx =>
    ht x (dynamicLeviIdeal_le_of_cocharFactorsThrough hT.toIsTorusIdeal hc hx)

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
/-- Conjugation by `g ∈ L_G(λ)(k)` preserves `I_{U_G(λ)}`. -/
lemma conjAlgEquiv_mem_dynamicUnipotentIdeal {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
    {g : WithConv (A →ₐ[k] k)} (hg : g ∈ leviSubgroup k k c) {a : A}
    (ha : a ∈ dynamicUnipotentIdeal k A c) : conjAlgEquiv g a ∈ dynamicUnipotentIdeal k A c := by
  have hle : dynamicUnipotentIdeal k A c ≤
      (dynamicUnipotentIdeal k A c).comap (conjAlgEquiv g : A →+* A) := by
    refine Ideal.span_le.2 fun x hx => ?_
    rw [SetLike.mem_coe, Ideal.mem_comap]
    rcases hx with ⟨b, n, hn, rfl⟩ | ⟨b, rfl⟩
    · change conjAlgEquiv g (dynCoeff k c n b) ∈ _
      rw [← dynCoeff_conjAlgEquiv hg]
      exact Ideal.subset_span (Or.inl ⟨_, n, hn, rfl⟩)
    · change conjAlgEquiv g (dynCoeff k c 0 b - algebraMap k A (Coalgebra.counit (R := k) b)) ∈ _
      rw [map_sub, AlgEquiv.commutes, ← dynCoeff_conjAlgEquiv hg, ← counit_conjAlgEquiv g b]
      exact Ideal.subset_span (Or.inr ⟨_, rfl⟩)
  exact hle ha

omit [IsDomain A] in
/-- **`T` normalises `U_α`**: conjugation by `t ∈ T(k)` preserves `I_{U_α}`. -/
lemma conjAlgEquiv_mem_rootSubgroupIdeal (hT : IsMaxTorusIdeal k A I) (α : CharLattice k I)
    (t : WithConv (A →ₐ[k] k)) (ht : ∀ a ∈ I, t.ofConv a = 0) {a : A}
    (ha : a ∈ rootSubgroupIdeal I hT α) : conjAlgEquiv t a ∈ rootSubgroupIdeal I hT α := by
  have hlevi := mem_leviSubgroup_of_torus I hT (rootCochar_factors I hT α) t ht
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 ha
  rw [map_add]
  refine Ideal.add_mem _ (Ideal.mem_sup_left ?_) (Ideal.mem_sup_right ?_)
  · exact conjAlgEquiv_mem (rootLeviIdeal I hT α)
      (fun x hx => ht x (rootLeviIdeal_le I hT α hx)) hy
  · exact conjAlgEquiv_mem_dynamicUnipotentIdeal hlevi hz

/-- The automorphism `conj_t` of `k[U_α]` induced by `t ∈ T(k)`. -/
noncomputable def rootConj (hT : IsMaxTorusIdeal k A I) (α : CharLattice k I)
    (t : WithConv (A →ₐ[k] k)) (ht : ∀ a ∈ I, t.ofConv a = 0) :
    (A ⧸ rootSubgroupIdeal I hT α) →ₐ[k] (A ⧸ rootSubgroupIdeal I hT α) :=
  Ideal.quotientMapₐ (rootSubgroupIdeal I hT α) (conjAlgEquiv t).toAlgHom
    fun _ ha => conjAlgEquiv_mem_rootSubgroupIdeal I hT α t ht ha

omit [IsDomain A] in
lemma rootConj_mk (hT : IsMaxTorusIdeal k A I) (α : CharLattice k I)
    (t : WithConv (A →ₐ[k] k)) (ht : ∀ a ∈ I, t.ofConv a = 0) (a : A) :
    rootConj I hT α t ht (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (conjAlgEquiv t a) := rfl

omit [IsDomain A] in
lemma rootConj_inv_rootConj (hT : IsMaxTorusIdeal k A I) (α : CharLattice k I)
    (t : WithConv (A →ₐ[k] k)) (ht : ∀ a ∈ I, t.ofConv a = 0)
    (b : A ⧸ rootSubgroupIdeal I hT α) :
    rootConj I hT α t⁻¹ (fun _ hx => inv_ofConv_eq_zero I ht hx) (rootConj I hT α t ht b) = b := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [rootConj_mk, rootConj_mk]
  congr 1
  have h := conjAlgEquiv_mul_eq_trans t t⁻¹
  rw [mul_inv_cancel] at h
  rw [← AlgEquiv.trans_apply, ← h, conjAlgEquiv_one']

omit [IsDomain A] in
lemma counit_rootConj (hT : IsMaxTorusIdeal k A I) (α : CharLattice k I)
    (t : WithConv (A →ₐ[k] k)) (ht : ∀ a ∈ I, t.ofConv a = 0)
    (b : A ⧸ rootSubgroupIdeal I hT α) :
    Coalgebra.counit (R := k) (rootConj I hT α t ht b) = Coalgebra.counit (R := k) b := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [rootConj_mk, Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk, counit_conjAlgEquiv]

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
/-- A point derivation vanishing at `a₀` vanishes on `k[a₀]`. -/
lemma pointDerivation_aeval_eq_zero {D : PointDerivation k A} {a₀ : A} (h : D a₀ = 0)
    (P : Polynomial k) : D (Polynomial.aeval a₀ P) = 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | monomial n r =>
    rw [Polynomial.aeval_monomial, PointDerivation.apply_mul, PointDerivation.apply_pow, h,
      PointDerivation.apply_algebraMap]
    ring

/-- `conj_t` scales the coordinate of `U_α`: `conj_t (x) = s x` for some `s ∈ k`
(automorphisms of `k[x]` preserving the counit are `x ↦ s x`). -/
lemma exists_rootConj_rootCoord (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
    (t : WithConv (A →ₐ[k] k)) (ht : ∀ a ∈ I, t.ofConv a = 0) :
    ∃ s : k, rootConj I hT α t ht (rootCoord I hred hT hα) = s • rootCoord I hred hT hα := by
  set e := rootSubgroupBialgEquiv I hred hT hα
  have ht' : ∀ a ∈ I, (t⁻¹).ofConv a = 0 := fun _ hx => inv_ofConv_eq_zero I ht hx
  set p : GaHopf k := e.symm (rootConj I hT α t ht (e (GaHopf.X k))) with hp
  set q : GaHopf k := e.symm (rootConj I hT α t⁻¹ ht' (e (GaHopf.X k))) with hq
  -- `ψ' = e⁻¹ ∘ conj_{t⁻¹} ∘ e` is `aeval q`, and `ψ' p = X`
  have hψ' : ((e.symm : A ⧸ rootSubgroupIdeal I hT α →ₐ[k] GaHopf k).comp
      ((rootConj I hT α t⁻¹ ht').comp (e : GaHopf k →ₐ[k] A ⧸ rootSubgroupIdeal I hT α))) =
      GaHopf.aeval k q := by
    apply GaHopf.algHom_ext k
    rw [GaHopf.aeval_X]
    rfl
  have hpq : GaHopf.aeval k q p = GaHopf.X k := by
    rw [← hψ']
    change e.symm (rootConj I hT α t⁻¹ ht' (e (e.symm (rootConj I hT α t ht (e (GaHopf.X k)))))) = _
    rw [BialgEquiv.apply_symm_apply, rootConj_inv_rootConj, BialgEquiv.symm_apply_apply]
  set P : Polynomial k := (GaHopf.equivPoly k).symm p with hP
  set Q : Polynomial k := (GaHopf.equivPoly k).symm q with hQ
  have hcomp : P.comp Q = Polynomial.X := hpq
  have hdeg : P.natDegree = 1 := by
    have h := congrArg Polynomial.natDegree hcomp
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X] at h
    exact Nat.eq_one_of_mul_eq_one_right h
  have hcounit : Coalgebra.counit (R := k) p = 0 := by
    rw [hp, CoalgHomClass.counit_comp_apply, counit_rootConj, CoalgHomClass.counit_comp_apply,
      GaHopf.counit_X]
  have h0 : P.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact hcounit
  have hpX : p = P.coeff 1 • GaHopf.X k := by
    have h := Polynomial.eq_X_add_C_of_natDegree_le_one hdeg.le
    rw [h0, map_zero, add_zero, Polynomial.C_mul'] at h
    exact h
  refine ⟨P.coeff 1, ?_⟩
  change rootConj I hT α t ht (e (GaHopf.X k)) = _ • e (GaHopf.X k)
  rw [← map_smul, ← hpX, hp, BialgEquiv.apply_symm_apply]

/-- **S1.e (coordinates).** For `t ∈ T(k)`, conjugation by `t` multiplies the coordinate `x` of
`U_α` by `α(t)`: `conj_t (x) = α(t) • x`, where `conj_t` is the comorphism of `g ↦ t g t⁻¹`
(`h ∘ conj_t = t h t⁻¹` on points). The scalar is identified through `Lie U_α = 𝔤_α`, on which
`Ad(t)` acts by `α(t)` (`pointDerivation_conjAlgEquiv_of_mem_pdWeightSpace`). -/
theorem rootConj_rootCoord (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
    (t : WithConv (A →ₐ[k] k)) (ht : ∀ a ∈ I, t.ofConv a = 0) :
    rootConj I hT α t ht (rootCoord I hred hT hα) =
      torusPtChar I t ht (Multiplicative.ofAdd α) • rootCoord I hred hT hα := by
  obtain ⟨s, hs⟩ := exists_rootConj_rootCoord I hred hT hα t ht
  rw [hs]
  congr 1
  obtain ⟨D, hD, hD0⟩ := (Submodule.ne_bot_iff _).1 hα.2
  have hDK : D ∈ pointDerivationKill (k := k) (rootSubgroupIdeal I hT α) := by
    rw [pointDerivationKill_rootSubgroupIdeal I hred hT hα]; exact hD
  set e := rootSubgroupBialgEquiv I hred hT hα
  obtain ⟨a₀, ha₀⟩ := Ideal.Quotient.mk_surjective (rootCoord I hred hT hα)
  have hDa₀ : D a₀ ≠ 0 := by
    intro h
    apply hD0
    ext a
    set P : Polynomial k := (GaHopf.equivPoly k).symm (e.symm (Ideal.Quotient.mk _ a))
    have he : (e : GaHopf k →ₐ[k] A ⧸ rootSubgroupIdeal I hT α) =
        GaHopf.aeval k (rootCoord I hred hT hα) := by
      apply GaHopf.algHom_ext k
      rw [GaHopf.aeval_X]
      rfl
    have h1 : Ideal.Quotient.mk (rootSubgroupIdeal I hT α) a =
        Ideal.Quotient.mk _ (Polynomial.aeval a₀ P) := by
      have h2 : Ideal.Quotient.mk (rootSubgroupIdeal I hT α) a =
          (e : GaHopf k →ₐ[k] A ⧸ rootSubgroupIdeal I hT α) (e.symm (Ideal.Quotient.mk _ a)) :=
        (BialgEquiv.apply_symm_apply _ _).symm
      rw [h2, he]
      change Polynomial.aeval (rootCoord I hred hT hα) P = _
      rw [← ha₀, ← Ideal.Quotient.mkₐ_eq_mk k, Polynomial.aeval_algHom_apply]
    rw [Ideal.Quotient.eq] at h1
    have h3 := hDK _ h1
    rw [map_sub, pointDerivation_aeval_eq_zero h, sub_zero] at h3
    exact h3
  have hconj : D (conjAlgEquiv t a₀) = s * D a₀ := by
    have h1 : Ideal.Quotient.mk (rootSubgroupIdeal I hT α) (conjAlgEquiv t a₀) =
        Ideal.Quotient.mk _ (s • a₀) := by
      have h2 := rootConj_mk I hT α t ht a₀
      rw [← h2, ha₀, hs, ← ha₀]
      exact (map_smul (Ideal.Quotient.mkₐ k (rootSubgroupIdeal I hT α)) s a₀).symm
    rw [Ideal.Quotient.eq] at h1
    have h3 := hDK _ h1
    rw [map_sub, sub_eq_zero, map_smul, smul_eq_mul] at h3
    exact h3
  have hw := pointDerivation_conjAlgEquiv_of_mem_pdWeightSpace I hT.isTorus t ht hD a₀
  rw [hconj] at hw
  exact mul_right_cancel₀ hDa₀ hw

/-- **The root homomorphism on `k`-points**: `x_α(a) ∈ G(k)` for `a ∈ k`, the composite
`A → k[U_α] ≅ k[𝔾ₐ] → k`, `X ↦ a`. -/
noncomputable def rootPt (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) (a : k) :
    WithConv (A →ₐ[k] k) :=
  WithConv.toConv ((GaHopf.aeval k a).comp
    (((rootSubgroupBialgEquiv I hred hT hα).symm : A ⧸ rootSubgroupIdeal I hT α →ₐ[k] GaHopf k).comp
      (Ideal.Quotient.mkₐ k (rootSubgroupIdeal I hT α))))

/-- **S1.e (points).** For `t ∈ T(k)` and `a ∈ k`: `t · x_α(a) · t⁻¹ = x_α(α(t) a)` in `G(k)`
(the convention of `RootSubgroup.conj_eq`). -/
theorem torusPt_mul_rootPt_mul_inv (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
    (t : WithConv (A →ₐ[k] k)) (ht : ∀ a ∈ I, t.ofConv a = 0) (a : k) :
    t * rootPt I hred hT hα a * t⁻¹ =
      rootPt I hred hT hα (torusPtChar I t ht (Multiplicative.ofAdd α) * a) := by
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
  have hev : (GaHopf.aeval k a).comp (GaHopf.aeval k (s • GaHopf.X k)) =
      GaHopf.aeval k (s * a) := by
    apply GaHopf.algHom_ext k
    rw [AlgHom.comp_apply, GaHopf.aeval_X, map_smul, GaHopf.aeval_X, GaHopf.aeval_X, smul_eq_mul]
  apply WithConv.ofConv_injective
  rw [← comp_conjAlgEquiv]
  ext b
  change GaHopf.aeval k a (e.symm (Ideal.Quotient.mk _ (conjAlgEquiv t b))) =
    GaHopf.aeval k (s * a) (e.symm (Ideal.Quotient.mk _ b))
  rw [← rootConj_mk I hT α t ht b]
  have h1 := AlgHom.congr_fun hψ (e.symm (Ideal.Quotient.mk _ b))
  change e.symm (rootConj I hT α t ht (e (e.symm (Ideal.Quotient.mk _ b)))) = _ at h1
  rw [BialgEquiv.apply_symm_apply] at h1
  rw [h1, ← hev]
  rfl

/-- The comorphism `A → k[U_α] ≅ k[𝔾ₐ]` of the root subgroup `x_α : 𝔾ₐ → G`. -/
noncomputable def rootComorph (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) :
    A →ₐ[k] GaHopf k :=
  ((rootSubgroupBialgEquiv I hred hT hα).symm : A ⧸ rootSubgroupIdeal I hT α →ₐ[k] GaHopf k).comp
    (Ideal.Quotient.mkₐ k (rootSubgroupIdeal I hT α))

lemma counit_rootComorph (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) (a : A) :
    Coalgebra.counit (R := k) (rootComorph I hred hT hα a) = Coalgebra.counit (R := k) a := by
  change Coalgebra.counit (R := k)
    ((rootSubgroupBialgEquiv I hred hT hα).symm (Ideal.Quotient.mk _ a)) = _
  rw [CoalgHomClass.counit_comp_apply, Bialgebra.Quotient.counit_mk]

lemma rootComorph_surjective (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) :
    Function.Surjective (rootComorph I hred hT hα) := by
  intro q
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective ((rootSubgroupBialgEquiv I hred hT hα) q)
  refine ⟨a, ?_⟩
  change (rootSubgroupBialgEquiv I hred hT hα).symm (Ideal.Quotient.mk _ a) = q
  rw [ha, BialgEquiv.symm_apply_apply]

end RootConj

end GroupScheme

end AlgebraicGeometry
