import AlgGroups.Structure.Disconnected.WeylDatum
import AlgGroups.Structure.BialgEquivTransport
import AlgGroups.Structure.Dynamic.ParabolicsInParabolic
import AlgGroups.Structure.Lie.SubgroupRoots

/-!
# The root datum of a disconnected reductive group

Let `G = Spec A` be reductive, possibly disconnected, and `T = Spec (A ⧸ I)` a maximal torus of `G`. Then
`T ≤ G°` and the roots of `(G, T)` and `(G°, T)` agree. The root datum of `(G°, T)` is carried to `X(T)`,
and `W(G, T) = N_G(T)/C_G(T)`, which can be larger than the Weyl group of the root datum, acts on it.

First let `K = Spec (A ⧸ J)` be a closed subgroup containing `T`, and let `I₀ ⊆ A ⧸ J` be the ideal of `T` in
`K`, given by the hypothesis `h : I₀.comap (mk J) = I` (so `I₀ = I.map (mk J)` is allowed, by
`comap_map_mk_of_le`):
* `subgroupTorusEquiv`, `subgroupCharEquiv`, `subgroupCocharEquiv`: `A ⧸ I ≃ (A ⧸ J) ⧸ I₀`, `X(T) ≃ X(T)`,
  `Y(T) ≃ Y(T)`, the lattices being taken in `G` and in `K`;
* `subgroupLieMap_mem_pdWeightSpace_iff`: weight spaces of `T` on `Lie K` and `Lie G`;
* `subgroupWeylHom`, `subgroupCharEquiv_subgroupWeylHom_smul`, `subgroupCocharEquiv_smul`: `W(K, T) → W(G, T)`,
  compatible with the actions;
* `cocharLatticeOf_cocharRestrict_subgroupCharEquiv`: classes of cocharacters.

For `K = G°`, `J = identityComponentIdeal k A`:
* `isMaxTorusIdeal_identityComponent_iff`: `T` is a maximal torus of `G` iff it is one of `G°`;
* `pointDerivationKill_identityComponentIdeal`: `Lie G° = Lie G`;
* `subgroupCharEquiv_mem_rootSet_iff`, `rootSetIdentityEquiv`: the roots agree.

Main results:
* `discRootDatum`: the root datum of `(G°, T)` on `X(T)`; `discRootDatum_root`, `discRootDatum_coroot_apply`;
* `isWDatum_discRootDatum`, `isReduced_discRootDatum`, `exists_discRootDatum`;
* `IsWDatum.coroot_eq`, `coroot_apply_eq_reductiveRootDatum`: a datum on `X(T)` with these roots and this
  action has the coroots of `discRootDatum`.
-/

universe u

open CategoryTheory AlgebraicGeometry WithConv RootPairing

namespace AlgebraicGeometry
namespace GroupScheme

attribute [local instance] finiteType_quotient

/-! ### A torus in a closed subgroup `K = Spec (A ⧸ J)` -/

section Subgroup

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]
variable (J : Ideal A) [J.IsHopfIdeal k] (I : Ideal A) [I.IsHopfIdeal k]
  (I₀ : Ideal (A ⧸ J)) [I₀.IsHopfIdeal k] (h : I₀.comap (Ideal.Quotient.mk J) = I)

variable (k) in
/-- The isomorphism `A ⧸ I ≃ (A ⧸ J) ⧸ I₀` of coordinate rings of `T`, as a subgroup of `G` and of `K`. -/
noncomputable def subgroupTorusEquiv : (A ⧸ I) ≃ₐc[k] ((A ⧸ J) ⧸ I₀) :=
  quotBialgEquivOfSurjective I
    ((Bialgebra.Quotient.mkBialgHom (R := k) I₀).comp (Bialgebra.Quotient.mkBialgHom (R := k) J))
    (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective)
    (fun _ => Ideal.Quotient.eq_zero_iff_mem.trans (by rw [← h]; exact Iff.rfl))

lemma subgroupTorusEquiv_mk (a : A) :
    subgroupTorusEquiv k J I I₀ h (Ideal.Quotient.mk I a) =
      Ideal.Quotient.mk I₀ (Ideal.Quotient.mk J a) := rfl

variable (k) in
/-- `X(T) ≃ X(T)`, for `T` as a subgroup of `G` and of `K`. -/
noncomputable def subgroupCharEquiv : CharLattice k I ≃+ CharLattice k I₀ :=
  (groupLikeMulEquiv (subgroupTorusEquiv k J I I₀ h)).toAdditive

lemma subgroupCharEquiv_val (x : CharLattice k I) :
    (Additive.toMul (subgroupCharEquiv k J I I₀ h x)).val =
      subgroupTorusEquiv k J I I₀ h (Additive.toMul x).val := rfl

variable (k) in
/-- `Y(T) ≃ Y(T)`, `y ↦ y ∘ ψ` for `ψ = subgroupCharEquiv`, from the lattice of `K` to that of `G`. -/
noncomputable def subgroupCocharEquiv : CocharLattice k I₀ ≃+ CocharLattice k I where
  toFun y := y.comp (subgroupCharEquiv k J I I₀ h).toAddMonoidHom
  invFun y := y.comp (subgroupCharEquiv k J I I₀ h).symm.toAddMonoidHom
  left_inv y := AddMonoidHom.ext fun x => by
    change y (subgroupCharEquiv k J I I₀ h ((subgroupCharEquiv k J I I₀ h).symm x)) = y x
    rw [AddEquiv.apply_symm_apply]
  right_inv y := AddMonoidHom.ext fun x => by
    change y ((subgroupCharEquiv k J I I₀ h).symm (subgroupCharEquiv k J I I₀ h x)) = y x
    rw [AddEquiv.symm_apply_apply]
  map_add' _ _ := rfl

lemma subgroupCocharEquiv_apply (y : CocharLattice k I₀) (x : CharLattice k I) :
    subgroupCocharEquiv k J I I₀ h y x = y (subgroupCharEquiv k J I I₀ h x) := rfl

omit [I₀.IsHopfIdeal k] in
include h in
/-- A cocharacter of `K` factors through `T` iff it does so as a cocharacter of `G`. -/
lemma cocharFactorsThrough_cocharRestrict_iff (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hcJ : CocharFactorsThrough J c) :
    CocharFactorsThrough (k := k) (A := A ⧸ J) I₀ (cocharRestrict J c hcJ) ↔
      CocharFactorsThrough I c := by
  subst h
  constructor
  · intro hc a ha
    rw [← cocharAlg_cocharRestrict J c hcJ]
    exact hc _ ha
  · intro hc z hz
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [cocharAlg_cocharRestrict J c hcJ]
    exact hc a hz

/-- The classes in `Y(T)` of a cocharacter of `T`, computed in `K` and in `G`, correspond. -/
theorem cocharLatticeOf_cocharRestrict_subgroupCharEquiv
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hcJ : CocharFactorsThrough J c)
    (hc₀ : CocharFactorsThrough (k := k) (A := A ⧸ J) I₀ (cocharRestrict J c hcJ))
    (hc : CocharFactorsThrough I c) :
    subgroupCocharEquiv k J I I₀ h
      (cocharLatticeOf (k := k) (A := A ⧸ J) I₀ (cocharRestrict J c hcJ) hc₀) =
      cocharLatticeOf I c hc := by
  refine AddMonoidHom.ext fun x => ?_
  rw [subgroupCocharEquiv_apply]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (Additive.toMul x).val
  have h1 := cocharQuot_groupLike I c hc (Additive.toMul x)
  have h2 := cocharQuot_groupLike (k := k) (A := A ⧸ J) I₀ (cocharRestrict J c hcJ) hc₀
    (Additive.toMul (subgroupCharEquiv k J I I₀ h x))
  rw [← ha, cocharQuot_mk] at h1
  rw [subgroupCharEquiv_val, ← ha, subgroupTorusEquiv_mk, cocharQuot_mk,
    cocharAlg_cocharRestrict] at h2
  exact AddMonoidAlgebra.single_left_injective one_ne_zero (h2.symm.trans h1)

variable [IsAlgClosed k]
variable (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
  (hT₀ : IsTorus k ((Spec ↧((A ⧸ J) ⧸ I₀)).asOver (Spec ↧k)))

/-- `torusChar` for `T` in `K` and in `G`. -/
lemma torusChar_mk_eq_mapDomain (a : A) :
    torusChar I₀ hT₀ (Ideal.Quotient.mk J a) =
      AddMonoidAlgebra.mapDomainAlgHom (M := CharLattice k I) k k
        (subgroupCharEquiv k J I I₀ h).toAddMonoidHom (torusChar I hT a) :=
  torusChar_map_eq_mapDomain (Bialgebra.Quotient.mkBialgHom (R := k) J) I I₀ h.ge hT hT₀ a

/-- `Lie K → Lie G` intertwines the weight projections of `T`. -/
theorem torusWeightProj_subgroupLieMap (α : CharLattice k I) (D : PointDerivation k (A ⧸ J)) :
    torusWeightProj I hT α (subgroupLieMap k J D) =
      subgroupLieMap k J (torusWeightProj I₀ hT₀ (subgroupCharEquiv k J I I₀ h α) D) :=
  torusWeightProj_map_of_injective (Bialgebra.Quotient.mkBialgHom (R := k) J) I I₀ h.ge hT hT₀
    (subgroupCharEquiv k J I I₀ h).injective α D

/-- `D ∈ Lie K` has weight `ψ α` for `T` iff its image in `Lie G` has weight `α`. -/
theorem subgroupLieMap_mem_pdWeightSpace_iff (α : CharLattice k I) (D : PointDerivation k (A ⧸ J)) :
    subgroupLieMap k J D ∈ pdWeightSpace I hT α ↔
      D ∈ pdWeightSpace I₀ hT₀ (subgroupCharEquiv k J I I₀ h α) := by
  rw [mem_pdWeightSpace_iff, mem_pdWeightSpace_iff,
    torusWeightProj_subgroupLieMap J I I₀ h hT hT₀]
  exact (subgroupLieMap_injective J).eq_iff

/-- If `Lie K = Lie G`, the roots of `(G, T)` and `(K, T)` correspond. -/
theorem subgroupCharEquiv_mem_rootSet_iff_of_kill_eq_top
    (hJ : pointDerivationKill (k := k) J = ⊤) (α : CharLattice k I) :
    subgroupCharEquiv k J I I₀ h α ∈ rootSet I₀ hT₀ ↔ α ∈ rootSet I hT := by
  have h0 : subgroupCharEquiv k J I I₀ h α ≠ 0 ↔ α ≠ 0 :=
    not_congr (map_eq_zero_iff _ (subgroupCharEquiv k J I I₀ h).injective)
  rw [mem_rootSet_iff, mem_rootSet_iff, h0]
  refine and_congr_right fun _ => ?_
  rw [Submodule.ne_bot_iff, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨D, hD, hD0⟩
    exact ⟨subgroupLieMap k J D, (subgroupLieMap_mem_pdWeightSpace_iff J I I₀ h hT hT₀ α D).2 hD,
      fun h' => hD0 (subgroupLieMap_injective J (h'.trans (map_zero _).symm))⟩
  · rintro ⟨D, hD, hD0⟩
    have hDJ : D ∈ LinearMap.range (subgroupLieMap k J) := by
      rw [range_subgroupLieMap, hJ]; trivial
    obtain ⟨D', rfl⟩ := hDJ
    exact ⟨D', (subgroupLieMap_mem_pdWeightSpace_iff J I I₀ h hT hT₀ α D').1 hD,
      fun h' => hD0 (by rw [h', map_zero])⟩

/-! ### The Weyl groups -/

variable [Algebra.FiniteType k A] [_root_.IsReduced (A ⧸ I)] [_root_.IsReduced ((A ⧸ J) ⧸ I₀)]

omit [IsAlgClosed k] [J.IsHopfIdeal k] [I.IsHopfIdeal k] [I₀.IsHopfIdeal k]
  [Algebra.FiniteType k A] [_root_.IsReduced (A ⧸ I)] [_root_.IsReduced ((A ⧸ J) ⧸ I₀)] in
include h in
/-- A point of `K` lies in `T` iff its image in `G` does. -/
lemma killsIdeal_kPointsPullHom_mk_iff [J.IsHopfIdeal k] (x : WithConv ((A ⧸ J) →ₐ[k] k)) :
    KillsIdeal k A I (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) J) x) ↔
      KillsIdeal k (A ⧸ J) I₀ x := by
  subst h
  constructor
  · intro hx z hz
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact hx a hz
  · intro hx a ha
    exact hx _ ha

omit [I.IsHopfIdeal k] [I₀.IsHopfIdeal k] in
include h in
/-- `N_K(T)(k) ≤ N_G(T)(k)`. -/
lemma kPointsPullHom_mk_mem_normalizerPoints {n : WithConv ((A ⧸ J) →ₐ[k] k)}
    (hn : n ∈ normalizerPoints k I₀) :
    kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) J) n ∈ normalizerPoints k I := by
  have hk := killsIdeal_kPointsPullHom_mk_iff (k := k) J I I₀ h
  rw [mem_normalizerPoints_iff] at hn ⊢
  intro x hx
  obtain ⟨y, rfl⟩ := exists_kPointsPullHom_mk_eq J (g := x) fun a ha =>
    hx a (by rw [← h, Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact I₀.zero_mem)
  rw [← map_inv, ← map_mul, ← map_mul, ← map_mul, ← map_mul, hk, hk]
  exact hn y ((hk y).1 hx)

omit [I.IsHopfIdeal k] [I₀.IsHopfIdeal k] in
include h in
/-- `C_K(T)(k) ≤ C_G(T)(k)`. -/
lemma kPointsPullHom_mk_mem_centralizerPoints {n : WithConv ((A ⧸ J) →ₐ[k] k)}
    (hn : n ∈ centralizerPoints k I₀) :
    kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) J) n ∈ centralizerPoints k I := by
  rw [mem_centralizerPoints_iff] at hn ⊢
  intro x hx
  obtain ⟨y, rfl⟩ := exists_kPointsPullHom_mk_eq J (g := x) fun a ha =>
    hx a (by rw [← h, Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact I₀.zero_mem)
  rw [← map_inv, ← map_mul, ← map_mul,
    hn y ((killsIdeal_kPointsPullHom_mk_iff J I I₀ h y).1 hx)]

variable (k) in
/-- The inclusion `N_K(T)(k) → N_G(T)(k)`. -/
noncomputable def subgroupNormalizerHom : normalizerPoints k I₀ →* normalizerPoints k I :=
  ((kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) J)).comp
    (normalizerPoints k I₀).subtype).codRestrict _
    fun n => kPointsPullHom_mk_mem_normalizerPoints J I I₀ h n.2

variable (k) in
/-- The homomorphism `W(K, T) → W(G, T)`. -/
noncomputable def subgroupWeylHom : WeylGroup k I₀ →* WeylGroup k I :=
  QuotientGroup.map _ _ (subgroupNormalizerHom k J I I₀ h) fun _ hn =>
    Subgroup.mem_comap.2 <| Subgroup.mem_subgroupOf.2
      (kPointsPullHom_mk_mem_centralizerPoints J I I₀ h (Subgroup.mem_subgroupOf.1 hn))

omit [I.IsHopfIdeal k] [I₀.IsHopfIdeal k] in
lemma subgroupWeylHom_mk (n : normalizerPoints k I₀) :
    subgroupWeylHom k J I I₀ h (QuotientGroup.mk n) =
      QuotientGroup.mk (subgroupNormalizerHom k J I I₀ h n) := rfl

/-- `ψ : X(T) ≃ X(T)` is equivariant for `W(K, T) → W(G, T)`. -/
theorem subgroupCharEquiv_subgroupWeylHom_smul [_root_.IsReduced A] [_root_.IsReduced (A ⧸ J)]
    (w : WeylGroup k I₀) (x : CharLattice k I) :
    subgroupCharEquiv k J I I₀ h (subgroupWeylHom k J I I₀ h w • x) =
      w • subgroupCharEquiv k J I I₀ h x := by
  induction w using QuotientGroup.induction_on with | _ n => ?_
  rw [subgroupWeylHom_mk]
  apply Additive.toMul.injective
  apply GroupLike.val_injective
  change subgroupTorusEquiv k J I I₀ h
      (quotConj I (subgroupNormalizerHom k J I I₀ h n)⁻¹ (Additive.toMul x).val) =
    quotConj I₀ n⁻¹ (subgroupTorusEquiv k J I I₀ h (Additive.toMul x).val)
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (Additive.toMul x).val
  rw [← ha, quotConj_mk, subgroupTorusEquiv_mk, subgroupTorusEquiv_mk, quotConj_mk, ← map_inv]
  exact congrArg _ (mk_conjAlgEquiv_pointsPullHom J n⁻¹.1 a)

/-- `Y(T) ≃ Y(T)` is equivariant for `W(K, T) → W(G, T)`. -/
theorem subgroupCocharEquiv_smul [_root_.IsReduced A] [_root_.IsReduced (A ⧸ J)]
    (w : WeylGroup k I₀) (y : CocharLattice k I₀) :
    subgroupCocharEquiv k J I I₀ h (w • y) =
      subgroupWeylHom k J I I₀ h w • subgroupCocharEquiv k J I I₀ h y := by
  refine AddMonoidHom.ext fun x => ?_
  rw [subgroupCocharEquiv_apply, weylGroup_smul_cocharLattice_apply,
    weylGroup_smul_cocharLattice_apply, subgroupCocharEquiv_apply, ← map_inv,
    subgroupCharEquiv_subgroupWeylHom_smul]

end Subgroup

/-- A root datum is reduced if proportional roots are equal or opposite. -/
private lemma isReduced_of_zsmul_eq {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (P : RootDatum ι X Y) (hP : ∀ i j (m n : ℤ), m ≠ 0 → m • P.root i = n • P.root j →
      P.root i = P.root j ∨ P.root i = -P.root j) : P.IsReduced := by
  constructor
  intro i j hnot
  rw [LinearIndependent.pair_iff] at hnot
  push Not at hnot
  obtain ⟨s, t, hst, hne⟩ := hnot
  by_cases hs : s = 0
  · rcases hP j i t (-s) (hne hs) (by
      rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm]; exact hst) with e | e
    · exact Or.inl e.symm
    · exact Or.inr (by rw [e, neg_neg])
  · exact hP i j s (-t) hs (by rw [neg_smul, eq_neg_iff_add_eq_zero]; exact hst)

private lemma pairing_map_aux {ι ι' X X' Y Y' : Type*} [AddCommGroup X] [AddCommGroup X']
    [AddCommGroup Y] [AddCommGroup Y'] (P : RootDatum ι X Y) (e : ι ≃ ι') (f : X ≃ₗ[ℤ] X')
    (g : Y ≃ₗ[ℤ] Y') (i j : ι') : (P.map e f g).pairing i j = P.pairing (e.symm i) (e.symm j) := by
  change P.toLinearMap (f.symm (f (P.root (e.symm i)))) (g.symm (g (P.coroot (e.symm j)))) = _
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  rfl

/-! ### The identity component -/

section Identity

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]

/-- A torus of `G` lies in `G°`. -/
lemma identityComponentIdeal_le_of_isTorusIdeal {I : Ideal A} (hT : IsTorusIdeal k A I) :
    identityComponentIdeal k A ≤ I := by
  have _ := hT.isHopfIdeal
  have _ : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime I).mp hT.isDomain
  exact identityComponentIdeal_le_of_isPrime I

/-- `T` is a maximal torus of `G` iff it is a maximal torus of `G°`. -/
theorem isMaxTorusIdeal_identityComponent_iff {I : Ideal A}
    {I₀ : Ideal (A ⧸ identityComponentIdeal k A)}
    (h : I₀.comap (Ideal.Quotient.mk (identityComponentIdeal k A)) = I) :
    IsMaxTorusIdeal k (A ⧸ identityComponentIdeal k A) I₀ ↔ IsMaxTorusIdeal k A I := by
  constructor
  · intro hT
    exact h ▸ hT.comap_identityComponentIdeal
  · intro hT
    have h1 := hT.map_mk (identityComponentIdeal k A)
      (identityComponentIdeal_le_of_isTorusIdeal hT.toIsTorusIdeal)
    rwa [← h, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at h1

/-- For a maximal torus `T = Spec (A ⧸ I)` of `G`, the ideal `I₀` of `T` in `G°`. -/
theorem exists_isMaxTorusIdeal_identityComponent {I : Ideal A} (hT : IsMaxTorusIdeal k A I) :
    ∃ I₀ : Ideal (A ⧸ identityComponentIdeal k A),
      I₀.comap (Ideal.Quotient.mk (identityComponentIdeal k A)) = I ∧
      IsMaxTorusIdeal k (A ⧸ identityComponentIdeal k A) I₀ :=
  have h := comap_map_mk_of_le (identityComponentIdeal_le_of_isTorusIdeal hT.toIsTorusIdeal)
  ⟨_, h, (isMaxTorusIdeal_identityComponent_iff h).2 hT⟩

variable (k A) in
/-- `Lie G° = Lie G`. -/
theorem pointDerivationKill_identityComponentIdeal [_root_.IsReduced A] :
    pointDerivationKill (k := k) (identityComponentIdeal k A) = ⊤ := by
  have _ : Module.Finite k (PointDerivation k A) := inferInstance
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [← (pointDerivationQuotEquiv (k := k) (identityComponentIdeal k A)).finrank_eq,
    algDim_eq_finrank_pointDerivation, algDim_eq_finrank_pointDerivation,
    algDim_quotient_identityComponentIdeal]

variable (k A) in
/-- `Lie G° → Lie G` is bijective. -/
theorem bijective_subgroupLieMap_identityComponentIdeal [_root_.IsReduced A] :
    Function.Bijective (subgroupLieMap k (identityComponentIdeal k A)) :=
  ⟨subgroupLieMap_injective _, LinearMap.range_eq_top.1 (by
    rw [range_subgroupLieMap, pointDerivationKill_identityComponentIdeal])⟩

variable [_root_.IsReduced A] {I : Ideal A} [I.IsHopfIdeal k]
  {I₀ : Ideal (A ⧸ identityComponentIdeal k A)} [I₀.IsHopfIdeal k]
  (h : I₀.comap (Ideal.Quotient.mk (identityComponentIdeal k A)) = I)

/-- The roots of `(G, T)` and `(G°, T)` correspond. -/
theorem subgroupCharEquiv_mem_rootSet_iff (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    (hT₀ : IsTorus k ((Spec ↧((A ⧸ identityComponentIdeal k A) ⧸ I₀)).asOver (Spec ↧k)))
    (α : CharLattice k I) :
    subgroupCharEquiv k _ I I₀ h α ∈ rootSet I₀ hT₀ ↔ α ∈ rootSet I hT :=
  subgroupCharEquiv_mem_rootSet_iff_of_kill_eq_top _ I I₀ h hT hT₀
    (pointDerivationKill_identityComponentIdeal k A) α

/-- The bijection between the roots of `(G, T)` and `(G°, T)`. -/
noncomputable def rootSetIdentityEquiv (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    (hT₀ : IsTorus k ((Spec ↧((A ⧸ identityComponentIdeal k A) ⧸ I₀)).asOver (Spec ↧k))) :
    rootSet I hT ≃ rootSet I₀ hT₀ :=
  (subgroupCharEquiv k _ I I₀ h).toEquiv.subtypeEquiv fun α =>
    (subgroupCharEquiv_mem_rootSet_iff h hT hT₀ α).symm

lemma rootSetIdentityEquiv_val (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    (hT₀ : IsTorus k ((Spec ↧((A ⧸ identityComponentIdeal k A) ⧸ I₀)).asOver (Spec ↧k)))
    (i : rootSet I hT) :
    (rootSetIdentityEquiv h hT hT₀ i).1 = subgroupCharEquiv k _ I I₀ h i.1 := rfl

/-! ### The root datum -/

variable [IsDomain (A ⧸ I)] [IsDomain ((A ⧸ identityComponentIdeal k A) ⧸ I₀)]
  (hred₀ : IsReductive k ((Spec ↧(A ⧸ identityComponentIdeal k A)).asOver (Spec ↧k)))
  (hT : IsMaxTorusIdeal k A I) (hT₀ : IsMaxTorusIdeal k (A ⧸ identityComponentIdeal k A) I₀)

/-- The root datum of `(G°, T)`, on the character lattice of `T` as a subgroup of `G`. -/
noncomputable def discRootDatum :
    RootDatum (rootSet I hT.isTorus) (CharLattice k I) (CharLattice k I →+ ℤ) :=
  (reductiveRootDatum I₀ hred₀ hT₀).map (rootSetIdentityEquiv h hT.isTorus hT₀.isTorus).symm
    (subgroupCharEquiv k _ I I₀ h).symm.toIntLinearEquiv (subgroupCocharEquiv k _ I I₀ h).toIntLinearEquiv

omit [IsDomain (A ⧸ I)] in
lemma discRootDatum_root (i : rootSet I hT.isTorus) :
    (discRootDatum h hred₀ hT hT₀).root i = i.1 :=
  (subgroupCharEquiv k _ I I₀ h).symm_apply_apply i.1

omit [IsDomain (A ⧸ I)] in
lemma discRootDatum_coroot_apply (i : rootSet I hT.isTorus) (x : CharLattice k I) :
    (discRootDatum h hred₀ hT hT₀).coroot i x =
      (reductiveRootDatum I₀ hred₀ hT₀).coroot (rootSetIdentityEquiv h hT.isTorus hT₀.isTorus i)
        (subgroupCharEquiv k _ I I₀ h x) := rfl

omit [IsDomain (A ⧸ I)] in
lemma discRootDatum_pairing (i j : rootSet I hT.isTorus) :
    (discRootDatum h hred₀ hT hT₀).pairing i j =
      (reductiveRootDatum I₀ hred₀ hT₀).pairing (rootSetIdentityEquiv h hT.isTorus hT₀.isTorus i)
        (rootSetIdentityEquiv h hT.isTorus hT₀.isTorus j) := by
  rw [discRootDatum, pairing_map_aux]
  rfl

omit [IsDomain (A ⧸ I)] in
/-- The root datum of `(G°, T)` is reduced. -/
theorem isReduced_discRootDatum : (discRootDatum h hred₀ hT hT₀).IsReduced := by
  refine isReduced_of_zsmul_eq _ fun i j m n hm hmn => ?_
  rw [discRootDatum_root, discRootDatum_root] at hmn ⊢
  set ψ := subgroupCharEquiv k _ I I₀ h with hψ
  have hi := (subgroupCharEquiv_mem_rootSet_iff h hT.isTorus hT₀.isTorus i.1).2 i.2
  have hj := (subgroupCharEquiv_mem_rootSet_iff h hT.isTorus hT₀.isTorus j.1).2 j.2
  have h' : m • ψ i.1 = n • ψ j.1 :=
    (map_zsmul ψ m i.1).symm.trans ((congrArg ψ hmn).trans (map_zsmul ψ n j.1))
  rcases eq_or_eq_neg_of_mem_rootSet_of_zsmul_eq' I₀ hred₀ hT₀ hj hi hm h' with e | e
  · exact Or.inl (ψ.injective e)
  · exact Or.inr (ψ.injective (e.trans (map_neg ψ j.1).symm))

/-- Every root of `(G, T)` has its reflection in the image of `W(G°, T)` in `W(G, T)`. -/
theorem exists_subgroupWeylHom_smul_eq (i : rootSet I hT.isTorus) :
    ∃ w : WeylGroup k I₀, ∀ x : CharLattice k I, subgroupWeylHom k _ I I₀ h w • x =
      x - (discRootDatum h hred₀ hT hT₀).coroot i x • i.1 := by
  have hi := (subgroupCharEquiv_mem_rootSet_iff h hT.isTorus hT₀.isTorus i.1).2 i.2
  refine ⟨(weylRootDatum I₀ hred₀ hT₀).s (subgroupCharEquiv k _ I I₀ h i.1), fun x => ?_⟩
  apply (subgroupCharEquiv k _ I I₀ h).injective
  rw [subgroupCharEquiv_subgroupWeylHom_smul, (weylRootDatum_s_smul I₀ hred₀ hT₀ hi).2, map_sub,
    map_zsmul]
  rfl

/-- `W(G, T) = N_G(T)/C_G(T)` acts on the root datum of `(G°, T)` and contains its reflections. -/
theorem isWDatum_discRootDatum :
    IsWDatum (WeylGroup k I) (discRootDatum h hred₀ hT hT₀) := by
  have _ : Finite (WeylGroup k I) := finite_weylGroup I hT.isTorus
  have _ : Module.Free ℤ (CharLattice k I) := free_charLattice I hT.isTorus
  set P := discRootDatum h hred₀ hT hT₀ with hP
  have hroot : ∀ i, P.root i = i.1 := discRootDatum_root h hred₀ hT hT₀
  have h2 : ∀ i, P.coroot i i.1 = 2 := fun i =>
    (weylRootDatum_s_smul I₀ hred₀ hT₀
      ((subgroupCharEquiv_mem_rootSet_iff h hT.isTorus hT₀.isTorus i.1).2 i.2)).1
  have hrefl : ∀ i, ∃ w : WeylGroup k I, ∀ x, w • x = x - P.coroot i x • i.1 := fun i =>
    let ⟨w, hw⟩ := exists_subgroupWeylHom_smul_eq h hred₀ hT hT₀ i
    ⟨_, hw⟩
  refine ⟨fun i j => ?_, fun w i => ?_, fun i => ?_⟩
  · rw [hroot, hP, discRootDatum_pairing]; rfl
  · let j : rootSet I hT.isTorus := ⟨w • i.1, smul_mem_rootSet I hT.isTorus w i.2⟩
    obtain ⟨r, hr⟩ := hrefl i
    obtain ⟨r', hr'⟩ := hrefl j
    refine ⟨j, by rw [hroot, hroot], fun x => ?_⟩
    have key := coroot_eq_of_reflections (W := WeylGroup k I) (X := CharLattice k I)
      (fun n x h => smul_eq_zero.mp h) j.2.1
      (a := (P.coroot i).comp (DistribSMul.toAddMonoidHom (CharLattice k I) w⁻¹)) (b := P.coroot j)
      (by change P.coroot i (w⁻¹ • w • i.1) = 2; rw [inv_smul_smul, h2]) (h2 j)
      (w := w * r * w⁻¹) (w' := r') (fun x => by
        change (w * r * w⁻¹) • x = x - P.coroot i (w⁻¹ • x) • w • i.1
        rw [mul_smul, mul_smul, hr, smul_sub, smul_inv_smul, smul_comm w]) hr'
    rw [← key]
    change P.coroot i (w⁻¹ • w • x) = _
    rw [inv_smul_smul]
  · rw [hroot]; exact hrefl i

end Identity

/-- **G1.** The root datum of `(G°, T)` on `X(T)`, `T` a maximal torus of `G`, with the action of
`W = N_G(T)/C_G(T)`. -/
theorem exists_discRootDatum {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A]
    [HopfAlgebra k A] [Algebra.FiniteType k A] [_root_.IsReduced A]
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    {I_T : Ideal A} [I_T.IsHopfIdeal k] [IsDomain (A ⧸ I_T)] (hT : IsMaxTorusIdeal k A I_T) :
    ∃ P : RootDatum (rootSet I_T hT.isTorus) (CharLattice k I_T) (CharLattice k I_T →+ ℤ),
      (∀ i, P.root i = i.1) ∧ P.IsReduced ∧ IsWDatum (WeylGroup k I_T) P := by
  obtain ⟨I₀, h, hT₀⟩ := exists_isMaxTorusIdeal_identityComponent hT
  have _ := hT₀.isHopfIdeal
  have _ := hT₀.isDomain
  have hred₀ := isReductive_quotient_identityComponentIdeal hred
  exact ⟨discRootDatum h hred₀ hT hT₀, discRootDatum_root h hred₀ hT hT₀,
    isReduced_discRootDatum h hred₀ hT hT₀, isWDatum_discRootDatum h hred₀ hT hT₀⟩

/-! ### Uniqueness of the coroots -/

/-- Two root data on `X` with the same roots, on which the finite group `W` acts containing the reflections,
have the same coroots. -/
theorem IsWDatum.coroot_eq {ι X W : Type*} [Group W] [Finite W] [AddCommGroup X] [Module.Free ℤ X]
    [DistribMulAction W X] {P Q : RootDatum ι X (X →+ ℤ)} (hP : IsWDatum W P) (hQ : IsWDatum W Q)
    {i j : ι} (hij : P.root i = Q.root j) : P.coroot i = Q.coroot j := by
  obtain ⟨w, hw⟩ := hP.refl i
  obtain ⟨w', hw'⟩ := hQ.refl j
  refine coroot_eq_of_reflections (fun n x h => smul_eq_zero.mp h) (P.ne_zero i) ?_ ?_ hw
    (w' := w') (fun x => by rw [hij]; exact hw' x)
  · rw [← hP.std, P.pairing_same]
  · rw [hij, ← hQ.std, Q.pairing_same]

/-- The coroots of any root datum `P` as in `exists_discRootDatum` are those of `(G°, T)`. -/
theorem coroot_apply_eq_reductiveRootDatum {k : Type u} [Field k] [IsAlgClosed k] {A : Type u}
    [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [_root_.IsReduced A]
    {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    {I₀ : Ideal (A ⧸ identityComponentIdeal k A)} [I₀.IsHopfIdeal k]
    [IsDomain ((A ⧸ identityComponentIdeal k A) ⧸ I₀)]
    (h : I₀.comap (Ideal.Quotient.mk (identityComponentIdeal k A)) = I)
    (hred₀ : IsReductive k ((Spec ↧(A ⧸ identityComponentIdeal k A)).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) (hT₀ : IsMaxTorusIdeal k (A ⧸ identityComponentIdeal k A) I₀)
    {P : RootDatum (rootSet I hT.isTorus) (CharLattice k I) (CharLattice k I →+ ℤ)}
    (hroot : ∀ i, P.root i = i.1) (hP : IsWDatum (WeylGroup k I) P)
    (i : rootSet I hT.isTorus) (x : CharLattice k I) :
    P.coroot i x =
      (reductiveRootDatum I₀ hred₀ hT₀).coroot (rootSetIdentityEquiv h hT.isTorus hT₀.isTorus i)
        (subgroupCharEquiv k _ I I₀ h x) := by
  have _ : Finite (WeylGroup k I) := finite_weylGroup I hT.isTorus
  have _ : Module.Free ℤ (CharLattice k I) := free_charLattice I hT.isTorus
  rw [hP.coroot_eq (isWDatum_discRootDatum h hred₀ hT hT₀) (i := i) (j := i)
    (by rw [hroot, discRootDatum_root]), discRootDatum_coroot_apply]

end GroupScheme
end AlgebraicGeometry
