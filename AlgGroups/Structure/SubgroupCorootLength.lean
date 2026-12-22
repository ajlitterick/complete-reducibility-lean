import AlgGroups.Structure.SubtorusForm
import AlgGroups.Structure.CitedGaribaldi
import AlgGroups.Structure.RootDatumBridge
import AlgGroups.Structure.RootSubgroups.WeylConj
import AlgGroups.Structure.Lie.SubgroupRoots
import AlgGroups.Structure.Lie.RootFormValue
import AlgGroups.RootData.RootLength

/-!
# Coroot lengths of a simple subgroup measured by the Weyl-invariant form of `G`

Let `G = Spec A` be connected reductive with maximal torus `T = Spec (A ⧸ I)` and `W(G)`-invariant
form `B = weylInvariantForm` on `Y(T) ⊗ ℚ`.  Let `K = Spec (A ⧸ I_K)` be a connected reductive
closed subgroup with maximal torus `T_K = Spec ((A ⧸ I_K) ⧸ T_K) ≤ T`.

* `subtorusRestrictBialgHom`, `charRestrict`: the restriction `X(T) → X(T_K)` of characters.
* `cocharLatticeOf_eq_comp_charRestrict`: if the cocharacter `c` of `G` is the image of the
  cocharacter `γ` of `T_K`, then `[c] = [γ] ∘ res` in `Y(T)`.
* `charRestrictRat`, `subgroupCorootForm`: the restriction `Y(T_K) ⊗ ℚ → Y(T) ⊗ ℚ` and the
  pull-back of `B` along it; `subgroupCorootForm_reflectionPerm`: it is invariant under the
  reflections of the root datum of `K`.
* `exists_nat_weylInvariantForm_coroot_lift_eq_mul`: if the root system of `K` is irreducible
  (`RootsIrreducible`, i.e. `K` is simple) and `β^∨` is a coroot of `K` of minimal `B`-length,
  then for every root `η` of `K` and every cocharacter `c` of `G` realising `η^∨`,
  `B(c, c) = m B(c_β, c_β)` with `m ∈ {1, 2, 3}`.  The form `B` restricted to `Y(T_K)` is
  `W(K)`-invariant (`weylInvariantForm_cocharLatticeOf_cocharConj`: an element of `N_K(T_K)` acts
  on `Y(T_K)` as an element of `W(G)`), so this is
  `RootPairing.exists_nat_form_coroot_eq_mul_of_minimal` for the root datum of `K`.
-/

universe u

open CategoryTheory AlgebraicGeometry WithConv

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A]

section Restrict

variable {I : Ideal A} [I.IsHopfIdeal k]
variable {IK : Ideal A} [IK.IsHopfIdeal k] {TK : Ideal (A ⧸ IK)} [TK.IsHopfIdeal k]

omit [IsAlgClosed k] in
/-- The comorphism `A ⧸ I → (A ⧸ I_K) ⧸ T_K` of the inclusion `T_K ≤ T`. -/
noncomputable def subtorusRestrictBialgHom (hle : I ≤ TK.comap (Ideal.Quotient.mk IK)) :
    (A ⧸ I) →ₐc[k] ((A ⧸ IK) ⧸ TK) :=
  quotLiftBialgHom I ((Bialgebra.Quotient.mkBialgHom (R := k) TK).comp
    (Bialgebra.Quotient.mkBialgHom (R := k) IK))
    (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hle ha))

omit [IsAlgClosed k] in
/-- The restriction `X(T) → X(T_K)` of characters to the subtorus `T_K ≤ T`. -/
noncomputable def charRestrict (hle : I ≤ TK.comap (Ideal.Quotient.mk IK)) :
    CharLattice k I →+ CharLattice k TK :=
  MonoidHom.toAdditive (groupLikeMap (subtorusRestrictBialgHom (k := k) hle))

omit [IsAlgClosed k] in
/-- **Classes of lifted cocharacters**: if the cocharacter `c` of `G` (through `T`) is the image
of the cocharacter `γ` of `K` (through `T_K`), then `[c] = [γ] ∘ res` in `Y(T)`. -/
theorem cocharLatticeOf_eq_comp_charRestrict (hle : I ≤ TK.comap (Ideal.Quotient.mk IK))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)
    (γ : Cocharacter k ((Spec ↧(A ⧸ IK)).asOver (Spec ↧k))) (hγ : CocharFactorsThrough TK γ)
    (hlift : ∀ a, cocharAlg k c a = cocharAlg k γ (Ideal.Quotient.mk IK a)) :
    cocharLatticeOf I c hc = (cocharLatticeOf TK γ hγ).comp (charRestrict (k := k) hle) := by
  ext x
  have hcomp : ∀ z : A ⧸ I,
      cocharQuot TK γ hγ (subtorusRestrictBialgHom (k := k) hle z) = cocharQuot I c hc z := by
    intro z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [cocharQuot_mk I c hc, hlift]
    exact cocharQuot_mk TK γ hγ (Ideal.Quotient.mk IK a)
  have h1 := cocharQuot_groupLike I c hc (Additive.toMul x)
  have h2 := cocharQuot_groupLike TK γ hγ (groupLikeMap (subtorusRestrictBialgHom (k := k) hle)
    (Additive.toMul x))
  change cocharQuot TK γ hγ (subtorusRestrictBialgHom (k := k) hle (Additive.toMul x).val) = _ at h2
  rw [hcomp, h1] at h2
  change cocharLatticeOf I c hc x = cocharLatticeOf TK γ hγ (charRestrict (k := k) hle x)
  exact AddMonoidAlgebra.single_left_injective (one_ne_zero (α := k)) h2

end Restrict

section CorootLength

variable [Algebra.FiniteType k A] [IsDomain A]
variable {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (IK : Ideal A) [IK.IsHopfIdeal k] [IsDomain (A ⧸ IK)]
variable (TK : Ideal (A ⧸ IK)) [TK.IsHopfIdeal k] [IsDomain ((A ⧸ IK) ⧸ TK)]

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] [IsDomain (A ⧸ IK)] in
/-- `cocharEval` of the image in `G` of a cocharacter of `K`. -/
lemma cocharEval_eq_pointsPullHom_of_lift
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (γ : Cocharacter k ((Spec ↧(A ⧸ IK)).asOver (Spec ↧k)))
    (hlift : ∀ a, cocharAlg k c a = cocharAlg k γ (Ideal.Quotient.mk IK a)) (t : kˣ) :
    cocharEval (k := k) c t =
      pointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) IK) k (cocharEval (k := k) γ t) := by
  apply WithConv.ofConv_injective
  refine AlgHom.ext fun a => ?_
  change laurentEvalT (k := k) k t (cocharAlg k c a) =
    laurentEvalT (k := k) k t (cocharAlg k γ (Ideal.Quotient.mk IK a))
  rw [hlift]

omit [IsDomain A] in
/-- The image in `G(k)` of an element of `N_K(T_K)(k)` normalises `T_K`. -/
lemma comap_conjAlgEquiv_pointsPullHom_comap_mk (n : normalizerPoints k TK) :
    Ideal.comap (conjAlgEquiv (pointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) IK) k
        n.1)).toRingHom (TK.comap (Ideal.Quotient.mk IK)) = TK.comap (Ideal.Quotient.mk IK) := by
  have h := comap_conjAlgEquiv_eq_of_mem_normalizerPoints TK n.2
  ext a
  simp only [Ideal.mem_comap]
  change Ideal.Quotient.mk IK (conjAlgEquiv _ a) ∈ TK ↔ _
  rw [mk_conjAlgEquiv_pointsPullHom IK n.1 a]
  conv_rhs => rw [← h]
  rfl

omit [IsDomain A] [IsDomain (A ⧸ I)] in
/-- Conjugating the image `c` in `G` of a cocharacter `γ` of `T_K` by the image of
`n ∈ N_K(T_K)(k)` gives a cocharacter through `T` of class `(w • [γ]) ∘ res`, `w` the class of `n`
in `W(K)`. -/
lemma exists_cocharLatticeOf_cocharConj_pointsPullHom
    (hTK : IsMaxTorusIdeal k (A ⧸ IK) TK) (hle : I ≤ TK.comap (Ideal.Quotient.mk IK))
    (n : normalizerPoints k TK)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (γ : Cocharacter k ((Spec ↧(A ⧸ IK)).asOver (Spec ↧k))) (hγ : CocharFactorsThrough TK γ)
    (hl : ∀ a, cocharAlg k c a = cocharAlg k γ (Ideal.Quotient.mk IK a)) :
    ∃ hc' : CocharFactorsThrough I
        (cocharConj (pointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) IK) k n.1) c),
      cocharLatticeOf I
          (cocharConj (pointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) IK) k n.1) c) hc' =
        ((QuotientGroup.mk n : WeylGroup k TK) • cocharLatticeOf TK γ hγ).comp
          (charRestrict (k := k) hle) := by
  have := finiteType_quotient (k := k) IK
  obtain ⟨hσ, hσeq⟩ := exists_cocharConj_cocharLatticeOf TK hTK n γ hγ
  obtain ⟨c', hl'⟩ := exists_cochar_map_of_subgroup (k := k) IK (cocharConj n.1 γ)
  have hc' : CocharFactorsThrough I c' := fun a ha => by rw [hl']; exact hσ _ (hle ha)
  have hev : ∀ t : kˣ, cocharEval (k := k)
      (cocharConj (pointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) IK) k n.1) c) t =
      cocharEval (k := k) c' t ^ 0 * cocharEval (k := k) c' t := by
    intro t
    rw [pow_zero, one_mul, cocharEval_cocharConj,
      cocharEval_eq_pointsPullHom_of_lift IK c' _ hl', cocharEval_cocharConj,
      cocharEval_eq_pointsPullHom_of_lift IK c γ hl, map_mul, map_mul, map_inv]
  obtain ⟨hσ', hσ'eq⟩ := BMR.cocharFactorsThrough_and_cocharLatticeOf_of_cocharEval I c' c' _
    hc' hc' 0 hev
  refine ⟨hσ', ?_⟩
  rw [hσ'eq, zero_smul, zero_add, cocharLatticeOf_eq_comp_charRestrict hle c' hc' _ hσ hl', hσeq]

/-- The restriction `Y(T_K) ⊗ ℚ → Y(T) ⊗ ℚ`, `v ↦ v ∘ res`, for `T_K ≤ T`. -/
noncomputable def charRestrictRat (hle : I ≤ TK.comap (Ideal.Quotient.mk IK)) :
    (CharLattice k TK →+ ℚ) →ₗ[ℚ] (CharLattice k I →+ ℚ) where
  toFun v := v.comp (charRestrict (k := k) hle)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The Weyl-invariant form of `G` pulled back to `Y(T_K) ⊗ ℚ` along `charRestrictRat`. -/
noncomputable def subgroupCorootForm (hT : IsMaxTorusIdeal k A I)
    (hle : I ≤ TK.comap (Ideal.Quotient.mk IK)) :
    LinearMap.BilinForm ℚ (CharLattice k TK →+ ℚ) :=
  (weylInvariantForm hT).compl₁₂ (charRestrictRat IK TK hle) (charRestrictRat IK TK hle)

omit [IsDomain (A ⧸ IK)] [IsDomain ((A ⧸ IK) ⧸ TK)] in
lemma subgroupCorootForm_isSymm (hT : IsMaxTorusIdeal k A I)
    (hle : I ≤ TK.comap (Ideal.Quotient.mk IK)) : (subgroupCorootForm IK TK hT hle).IsSymm :=
  ⟨fun x y => (weylInvariantForm_isSymm hT).eq (charRestrictRat IK TK hle x)
    (charRestrictRat IK TK hle y)⟩

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] [IsDomain (A ⧸ I)] [IsDomain (A ⧸ IK)]
  [IsDomain ((A ⧸ IK) ⧸ TK)] in
/-- The class in `Y(T) ⊗ ℚ` of the image of a cocharacter `γ` of `T_K` is `charRestrictRat [γ]`. -/
lemma cocharToRat_cocharLatticeOf_eq_charRestrictRat (hle : I ≤ TK.comap (Ideal.Quotient.mk IK))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)
    (γ : Cocharacter k ((Spec ↧(A ⧸ IK)).asOver (Spec ↧k))) (hγ : CocharFactorsThrough TK γ)
    (hl : ∀ a, cocharAlg k c a = cocharAlg k γ (Ideal.Quotient.mk IK a)) :
    cocharToRat (cocharLatticeOf I c hc) = charRestrictRat IK TK hle (cocharToRat
      (cocharLatticeOf TK γ hγ)) := by
  rw [cocharLatticeOf_eq_comp_charRestrict hle c hc γ hγ hl]
  rfl

omit [IsDomain A] [IsDomain (A ⧸ I)] [I.IsHopfIdeal k] [IsDomain (A ⧸ IK)]
  [IsDomain ((A ⧸ IK) ⧸ TK)] in
/-- Every element of `Y(T_K)` is the class of a cocharacter of `T_K` whose image in `G` factors
through `T`. -/
lemma exists_cochar_lift_of_cocharLattice (hTK : IsMaxTorusIdeal k (A ⧸ IK) TK)
    (hle : I ≤ TK.comap (Ideal.Quotient.mk IK)) (y : CocharLattice k TK) :
    ∃ (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
      (_ : CocharFactorsThrough I c) (γ : Cocharacter k ((Spec ↧(A ⧸ IK)).asOver (Spec ↧k)))
      (hγ : CocharFactorsThrough TK γ), cocharLatticeOf TK γ hγ = y ∧
        ∀ a, cocharAlg k c a = cocharAlg k γ (Ideal.Quotient.mk IK a) := by
  have := finiteType_quotient (k := k) IK
  obtain ⟨γ, hγ, hγy⟩ := exists_cocharLatticeOf_eq TK hTK.isTorus y
  obtain ⟨c, hcl⟩ := exists_cochar_map_of_subgroup IK γ
  exact ⟨c, fun a ha => by rw [hcl]; exact hγ _ (hle ha), γ, hγ, hγy, hcl⟩

/-- **`W(K)`-invariance of the form on the coroots of `K`**: `subgroupCorootForm` is invariant
under the reflections of the root datum of `K` (an element of `N_K(T_K)` acts on `Y(T_K)` as an
element of `W(G)`, `weylInvariantForm_cocharLatticeOf_cocharConj`). -/
theorem subgroupCorootForm_reflectionPerm (hT : IsMaxTorusIdeal k A I)
    (hKred : IsReductive k ((Spec ↧(A ⧸ IK)).asOver (Spec ↧k)))
    (hTK : IsMaxTorusIdeal k (A ⧸ IK) TK) (hle : I ≤ TK.comap (Ideal.Quotient.mk IK))
    (i j l : rootSet TK hTK.isTorus) :
    haveI := finiteType_quotient (k := k) IK
    subgroupCorootForm IK TK hT hle
        (cocharToRat ((reductiveRootDatum TK hKred hTK).coroot
          ((reductiveRootDatum TK hKred hTK).reflectionPerm i j)))
        (cocharToRat ((reductiveRootDatum TK hKred hTK).coroot
          ((reductiveRootDatum TK hKred hTK).reflectionPerm i l))) =
      subgroupCorootForm IK TK hT hle
        (cocharToRat ((reductiveRootDatum TK hKred hTK).coroot j))
        (cocharToRat ((reductiveRootDatum TK hKred hTK).coroot l)) := by
  have := finiteType_quotient (k := k) IK
  have := finite_weylGroup TK hTK.isTorus
  have := moduleFinite_charLattice TK hTK.isTorus
  have := free_charLattice TK hTK.isTorus
  set D := weylRootDatum TK hKred hTK with hD
  set P := reductiveRootDatum TK hKred hTK with hP
  set L := charRestrictRat (k := k) IK TK hle with hL
  have hTKG := hTK.toIsTorusIdeal.comap_mk IK
  have := hTKG.isHopfIdeal
  have := hTKG.isDomain
  obtain ⟨n, hn⟩ := QuotientGroup.mk_surjective (D.s i.1)
  have hgIS := comap_conjAlgEquiv_pointsPullHom_comap_mk IK TK n
  have key : ∀ j : rootSet TK hTK.isTorus, ∃ (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
      (hc : CocharFactorsThrough I c)
      (hcS : CocharFactorsThrough (TK.comap (Ideal.Quotient.mk IK)) c)
      (hc' : CocharFactorsThrough I (cocharConj
        (pointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) IK) k n.1) c)),
      cocharToRat (cocharLatticeOf I c hc) = L (cocharToRat (P.coroot j)) ∧
      cocharToRat (cocharLatticeOf I (cocharConj
        (pointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) IK) k n.1) c) hc') =
          L (cocharToRat (P.coroot (P.reflectionPerm i j))) := by
    intro j
    obtain ⟨c, hc, γ, hγ, hγy, hl⟩ :=
      exists_cochar_lift_of_cocharLattice IK TK hTK hle (D.coroot j.1)
    obtain ⟨hc', e'⟩ := exists_cocharLatticeOf_cocharConj_pointsPullHom IK TK hTK hle n c γ hγ hl
    refine ⟨c, hc, fun a ha => by rw [hl]; exact hγ _ ha, hc', ?_, ?_⟩
    · rw [cocharToRat_cocharLatticeOf_eq_charRestrictRat IK TK hle c hc γ hγ hl, hγy]; rfl
    · rw [e', hγy, hn]
      have hw : D.s i.1 • D.coroot j.1 = D.coroot (D.s i.1 • j.1) := by
        refine AddMonoidHom.ext fun x => ?_
        change D.coroot j.1 ((D.s i.1)⁻¹ • x) = _
        exact (D.coroot_smul_eq (D.s i.1) j.2 x).symm
      rw [hw]
      rfl
  obtain ⟨cj, hcj, hcjS, hcj', ej, ej'⟩ := key j
  obtain ⟨cl, hcl, hclS, hcl', el, el'⟩ := key l
  have h := weylInvariantForm_cocharLatticeOf_cocharConj (TK.comap (Ideal.Quotient.mk IK)) hT
    hTKG.isTorus hle _ hgIS cj cl hcj hcjS hcj' hcl hclS hcl'
  rw [ej, ej', el, el'] at h
  exact h

/-- **The `B`-lengths of the coroots of a simple subgroup** (see the module docstring).  `K` is
simple: its root system is irreducible (`RootsIrreducible`).  `β` is a root of `K` whose coroot,
realised by the cocharacter `cβ` of `G`, has minimal non-zero `B`-length among the coroots of `K`.
Then the `B`-length of every coroot `η^∨` of `K`, realised by `c`, is `1`, `2` or `3` times that of
`β^∨`. -/
theorem exists_nat_weylInvariantForm_coroot_lift_eq_mul (hT : IsMaxTorusIdeal k A I)
    (hKred : IsReductive k ((Spec ↧(A ⧸ IK)).asOver (Spec ↧k)))
    (hTK : IsMaxTorusIdeal k (A ⧸ IK) TK) (hle : I ≤ TK.comap (Ideal.Quotient.mk IK))
    (hirr : haveI := finiteType_quotient (k := k) IK; RootsIrreducible TK hKred hTK)
    (β : CharLattice k TK) (hβ : β ∈ rootSet TK hTK.isTorus)
    (cβ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hcβ : CocharFactorsThrough I cβ)
    (γβ : Cocharacter k ((Spec ↧(A ⧸ IK)).asOver (Spec ↧k))) (hγβ : CocharFactorsThrough TK γβ)
    (hγβeq : cocharLatticeOf TK γβ hγβ =
      (rootDatum TK hKred hTK (hasReflections TK hKred hTK)).coroot β)
    (hβlift : ∀ a, cocharAlg k cβ a = cocharAlg k γβ (Ideal.Quotient.mk IK a))
    (hβ0 : weylInvariantForm hT (cocharToRat (cocharLatticeOf I cβ hcβ))
      (cocharToRat (cocharLatticeOf I cβ hcβ)) ≠ 0)
    (hmin : ∀ η ∈ rootSet TK hTK.isTorus,
      ∀ (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)
        (γ : Cocharacter k ((Spec ↧(A ⧸ IK)).asOver (Spec ↧k))) (hγ : CocharFactorsThrough TK γ),
        cocharLatticeOf TK γ hγ = (rootDatum TK hKred hTK (hasReflections TK hKred hTK)).coroot η →
        (∀ a, cocharAlg k c a = cocharAlg k γ (Ideal.Quotient.mk IK a)) →
        weylInvariantForm hT (cocharToRat (cocharLatticeOf I cβ hcβ))
            (cocharToRat (cocharLatticeOf I cβ hcβ)) ≤
          weylInvariantForm hT (cocharToRat (cocharLatticeOf I c hc))
            (cocharToRat (cocharLatticeOf I c hc)))
    (η : CharLattice k TK) (hη : η ∈ rootSet TK hTK.isTorus)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)
    (γ : Cocharacter k ((Spec ↧(A ⧸ IK)).asOver (Spec ↧k))) (hγ : CocharFactorsThrough TK γ)
    (hγeq : cocharLatticeOf TK γ hγ =
      (rootDatum TK hKred hTK (hasReflections TK hKred hTK)).coroot η)
    (hlift : ∀ a, cocharAlg k c a = cocharAlg k γ (Ideal.Quotient.mk IK a)) :
    ∃ m : ℕ, (m = 1 ∨ m = 2 ∨ m = 3) ∧
      weylInvariantForm hT (cocharToRat (cocharLatticeOf I c hc))
          (cocharToRat (cocharLatticeOf I c hc)) =
        m * weylInvariantForm hT (cocharToRat (cocharLatticeOf I cβ hcβ))
          (cocharToRat (cocharLatticeOf I cβ hcβ)) := by
  have := finiteType_quotient (k := k) IK
  have := finite_weylGroup TK hTK.isTorus
  have := moduleFinite_charLattice TK hTK.isTorus
  have := free_charLattice TK hTK.isTorus
  set D := weylRootDatum TK hKred hTK with hD
  set P := reductiveRootDatum TK hKred hTK with hP
  have := finite_rootSet_subtype TK hTK
  have := isReduced_reductiveRootDatum TK hKred hTK
  set Q := subgroupCorootForm IK TK hT hle with hQdef
  let φ : CocharLattice k TK →+ (CharLattice k TK →+ ℚ) :=
    AddMonoidHom.mk' cocharToRat fun a b => by ext; simp
  let ρ : rootSet TK hTK.isTorus → (CharLattice k TK →+ ℚ) →ₗ[ℚ] ℚ := fun i =>
    { toFun := fun v => v i.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hcompat := cocharToRat_cocharLatticeOf_eq_charRestrictRat (k := k) IK TK (I := I) hle
  have hinv : ∀ i j l,
      Q (φ (P.coroot (P.reflectionPerm i j))) (φ (P.coroot (P.reflectionPerm i l))) =
        Q (φ (P.coroot j)) (φ (P.coroot l)) :=
    subgroupCorootForm_reflectionPerm IK TK hT hKred hTK hle
  have hQ : Q.IsSymm := subgroupCorootForm_isSymm IK TK hT hle
  have hρ : ∀ i y, ρ i (φ y) = (P.toLinearMap (P.root i) y : ℚ) := fun _ _ => rfl
  have hirr' : ∀ W : Submodule ℚ (CharLattice k TK →+ ℚ),
      (∀ i, ∀ v ∈ W, v - ρ i v • φ (P.coroot i) ∈ W) → W ≠ ⊥ → W = ⊤ :=
    fun W hW hne => hirr.2 W (fun α hα v hv => hW ⟨α, hα⟩ v hv) hne
  have eβ := hcompat cβ hcβ γβ hγβ hβlift
  rw [hγβeq] at eβ
  have hpos : 0 < Q (φ (P.coroot ⟨β, hβ⟩)) (φ (P.coroot ⟨β, hβ⟩)) := by
    change 0 < weylInvariantForm hT (charRestrictRat IK TK hle (cocharToRat (D.coroot β)))
      (charRestrictRat IK TK hle (cocharToRat (D.coroot β)))
    rw [hD, weylRootDatum, ← eβ]
    rcases eq_or_ne (cocharToRat (cocharLatticeOf I cβ hcβ)) 0 with h0 | h0
    · rw [h0] at hβ0; simp at hβ0
    · exact weylInvariantForm_self_pos hT h0
  have hmin' : ∀ j, Q (φ (P.coroot ⟨β, hβ⟩)) (φ (P.coroot ⟨β, hβ⟩)) ≤
      Q (φ (P.coroot j)) (φ (P.coroot j)) := by
    intro j
    obtain ⟨c, hc, γ, hγ, hγy, hl⟩ :=
      exists_cochar_lift_of_cocharLattice IK TK hTK hle (D.coroot j.1)
    have h := hmin j.1 j.2 c hc γ hγ hγy hl
    rw [eβ, hcompat c hc γ hγ hl, hγy] at h
    exact h
  obtain ⟨m, hm, hmv⟩ := P.exists_nat_form_coroot_eq_mul_of_minimal φ ρ hρ Q hQ hinv hirr'
    ⟨β, hβ⟩ hpos hmin' ⟨η, hη⟩
  refine ⟨m, hm, ?_⟩
  rw [hcompat c hc γ hγ hlift, hγeq, eβ]
  exact hmv

end CorootLength

end GroupScheme
end AlgebraicGeometry
