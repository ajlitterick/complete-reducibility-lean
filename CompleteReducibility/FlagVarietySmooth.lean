import CompleteReducibility.FlagVarietyCharts

/-!
# Smoothness of `(G/P_λ)^J`

Let `G = Spec A` be an affine group scheme of finite type over an algebraically closed field `k`,
let `λ` be a cocharacter of `G` and let `π : G ⟶ G/P_λ` be the quotient by the dynamic parabolic
subgroup scheme `P_λ`. Let `J` be a subgroup of `G(k)` and let `(G/P_λ)^J` be the closed subscheme
of `G/P_λ` of points fixed by `J`.

* `smooth_unipotentFixedScheme_iff`: for `J ≤ L_λ(k)` the scheme `C_{U_λ}(J)` is smooth if and only
  if `dim C_{U_λ}(J) = dim Lie(U_λ)^J`. Both conditions say that `C_{U_λ}(J)` is reduced.
* `IsQuotient.locallyOfFiniteType`, `IsQuotient.locallyOfFiniteType_fixed`: `G/P_λ` and
  `(G/P_λ)^J` are locally of finite type over `k`, as `G/P_λ` is covered by the translates of the
  open cell `U_{-λ}P_λ/P_λ`.
* `IsQuotient.smooth_fixed_iff_of_cell`: let `G` be reductive and let `J` be `G`-completely
  reducible. Then `(G/P_λ)^J` is smooth if and only if `dim C_{U_{-ν}}(J) = dim Lie(U_{-ν})^J` for
  all `g ∈ G(k)` and all cocharacters `ν` with `P_ν = gP_λg⁻¹` and `J ≤ L_ν(k)`. Indeed the schemes
  `C_{U_{-ν}}(J)` are open in `(G/P_λ)^J`, and they cover it.
* `IsQuotient.smooth_unipotentFixed_of_smooth_fixed`: for any `J ≤ L_λ(k)`, if `(G/P_λ)^J` is
  smooth then `dim C_{U_{-λ}}(J) = dim Lie(U_{-λ})^J`.

The results on `G/P_λ` take as a hypothesis that the multiplication `U_{-ν} × P_ν ⟶ G` is an open
immersion for every cocharacter `ν` (the open cell). Here "parabolic subgroup" means a subgroup of
the form `P_λ`, for a cocharacter `λ` of `G`.
-/

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory WithConv
open scoped CategoryTheory.MonObj

universe u

namespace AlgebraicGeometry

namespace GroupScheme

/-- A property of morphisms that is local on the source holds for `f : X ⟶ Y` if it holds on the
members of a jointly surjective family of open immersions into `X`. -/
private lemma of_forall_exists_isOpenImmersion {P : MorphismProperty Scheme.{u}}
    [IsZariskiLocalAtSource P] {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : ∀ x : X, ∃ (W : Scheme.{u}) (i : W ⟶ X), IsOpenImmersion i ∧ x ∈ Set.range i ∧
      P (i ≫ f)) : P f := by
  choose W i hi hx hP using h
  have := hi
  exact IsZariskiLocalAtSource.of_openCover
    (Scheme.Cover.mkOfCovers X W i (fun x => ⟨x, hx x⟩) hi) hP

/-- The composite of morphisms of `S`-schemes, on points. -/
private lemma left_comp_apply {S : Scheme.{u}} {Y Z W : Over S} {f : Y ⟶ Z} {g : Z ⟶ W}
    {h : Y ⟶ W} (hfg : f ≫ g = h) (y : Y.left) : g.left (f.left y) = h.left y := by
  rw [← hfg, Over.comp_left, Scheme.Hom.comp_apply]

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
  {X : Over (Spec ↧k)} {π : (Spec ↧A).asOver (Spec ↧k) ⟶ X}

/-- If `J ≤ L_λ(k)` then `J ≤ L_{-λ}(k)`, as `L_{-λ} = L_λ`. -/
private lemma le_leviSubgroup_neg {J : Subgroup (WithConv (A →ₐ[k] k))}
    (hJ : J ≤ leviSubgroup k k c) : J ≤ leviSubgroup k k c.neg := fun j hj => by
  rw [← killsIdeal_levi_iff, dynamicLeviIdeal_neg, killsIdeal_levi_iff]
  exact hJ hj

/-- **Smoothness of `C_{U_λ}(J)`**: let `k` be algebraically closed and let `J ≤ L_λ(k)`. Then
`C_{U_λ}(J)` is smooth over `k` if and only if `dim C_{U_λ}(J) = dim Lie(U_λ)^J`. -/
theorem smooth_unipotentFixedScheme_iff [IsAlgClosed k] [Algebra.FiniteType k A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    {J : Subgroup (WithConv (A →ₐ[k] k))} (hJ : J ≤ leviSubgroup k k c) :
    Smooth (unipotentFixedScheme c J).carrier.hom ↔
      algDim (A ⧸ (dynamicUnipotentIdeal k A c ⊔ centralizerPtsIdeal J)) =
        Module.finrank k (lieFixed J ⊓ pointDerivationKill (k := k)
          (dynamicUnipotentIdeal k A c) : Submodule k (PointDerivation k A)) := by
  have : Algebra.FiniteType k (A ⧸ (dynamicUnipotentIdeal k A c ⊔ centralizerPtsIdeal J)) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
  exact (isSmooth_spec_iff_isReduced_of_isAlgClosed (k := k)
    (A := A ⧸ (dynamicUnipotentIdeal k A c ⊔ centralizerPtsIdeal J))).trans
    (algDim_cellFixed_eq_iff_isReduced c J hJ).symm

/-- `Spec A` is locally of finite type over `k` if `A` is a finitely generated `k`-algebra. -/
private lemma locallyOfFiniteType_spec (B : Type u) [CommRing B] [Algebra k B]
    [Algebra.FiniteType k B] : LocallyOfFiniteType ((Spec ↧B).asOver (Spec ↧k)).hom := by
  change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k B)))
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact (RingHom.finiteType_algebraMap (A := k) (B := B)).mpr inferInstance

/-- **`G/P_λ` is locally of finite type** over the algebraically closed field `k`, if `G` is of
finite type and `U_{-ν} × P_ν ⟶ G` is an open immersion for all `ν`: the open subschemes
`gU_{-λ}P_λ/P_λ`, for `g ∈ G(k)`, cover `G/P_λ`, and they are isomorphic to `U_{-λ}`. -/
theorem IsQuotient.locallyOfFiniteType [IsAlgClosed k] [Algebra.FiniteType k A]
    (hq : IsQuotient (dynamicParabolicScheme k A c) π)
    (hopen : ∀ ν : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)),
      IsOpenImmersion (((dynamicUnipotentScheme k A ν.neg).incl ⊗ₘ
        (dynamicParabolicScheme k A ν).incl) ≫ μ[(Spec ↧A).asOver (Spec ↧k)]).left) :
    LocallyOfFiniteType X.hom := by
  have hG : LocallyOfFiniteType ((Spec ↧A).asOver (Spec ↧k)).hom := locallyOfFiniteType_spec A
  have key : ∀ g : WithConv (A →ₐ[k] k), ∃ (W : Over (Spec ↧k)) (i : W ⟶ X)
      (e : 𝟙_ (Over (Spec ↧k)) ⟶ W), IsOpenImmersion i.left ∧ LocallyOfFiniteType W.hom ∧
        e ≫ i = ratPt g ≫ π := fun g => by
    have hq' := hq.translate (ratPt g) (dynamicParabolicScheme k A (cocharConj g c))
      (mem_dynamicParabolicScheme_pointsSubgroup_iff_conj rfl)
    have : Algebra.FiniteType k (A ⧸ dynamicUnipotentIdeal k A (cocharConj g c).neg) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
    refine ⟨_, _, η, hq'.isOpenImmersion_comp _ (hopen (cocharConj g c)),
      locallyOfFiniteType_spec (A ⧸ dynamicUnipotentIdeal k A (cocharConj g c).neg), ?_⟩
    rw [← Category.assoc, IsMonHom.one_hom, ← Category.assoc, comp_lift, Category.comp_id,
      ← Category.assoc η, toUnit_unique (η ≫ toUnit _) (𝟙 _), Category.id_comp, ← Category.assoc]
    congr 1
    have h1 : (η : 𝟙_ (Over (Spec ↧k)) ⟶ (Spec ↧A).asOver (Spec ↧k)) =
      (1 : Points ((Spec ↧A).asOver (Spec ↧k)) (𝟙_ (Over (Spec ↧k)))) := (kPoints_one _).symm
    rw [h1]
    exact one_mul (ratPt g : Points ((Spec ↧A).asOver (Spec ↧k)) (𝟙_ (Over (Spec ↧k))))
  choose W i e hi hW he using key
  have htop : π.left ⁻¹ᵁ (⨆ g, (i g).left.opensRange) = ⊤ := by
    refine opens_eq_top_of_forall_kPoints_mem _ fun x => ?_
    obtain ⟨g, rfl⟩ := ratPt_bijective.2 x
    refine TopologicalSpace.Opens.mem_iSup.2 ⟨g, (e g).left (IsLocalRing.closedPoint k), ?_⟩
    exact (left_comp_apply (he g) _).trans (left_comp_apply rfl _).symm
  have := hq.surjective
  have : IsZariskiLocalAtSource @LocallyOfFiniteType.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.FiniteType)
  refine of_forall_exists_isOpenImmersion (P := @LocallyOfFiniteType) X.hom fun x => ?_
  obtain ⟨y, rfl⟩ := π.left.surjective x
  obtain ⟨g, hg⟩ := TopologicalSpace.Opens.mem_iSup.1
    (show y ∈ π.left ⁻¹ᵁ (⨆ g, (i g).left.opensRange) from htop ▸ trivial)
  exact ⟨_, (i g).left, hi g, hg, by rw [Over.w]; exact hW g⟩

/-- **`(G/P_λ)^J` is locally of finite type** over `k`, being closed in `G/P_λ`. -/
theorem IsQuotient.locallyOfFiniteType_fixed [IsAlgClosed k] [Algebra.FiniteType k A]
    (hq : IsQuotient (dynamicParabolicScheme k A c) π)
    (hopen : ∀ ν : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)),
      IsOpenImmersion (((dynamicUnipotentScheme k A ν.neg).incl ⊗ₘ
        (dynamicParabolicScheme k A ν).incl) ≫ μ[(Spec ↧A).asOver (Spec ↧k)]).left)
    (J : Subgroup (WithConv (A →ₐ[k] k))) : LocallyOfFiniteType (hq.fixed J).hom := by
  have := hq.locallyOfFiniteType hopen
  rw [← Over.w (hq.action.fixedByIncl (ratPt '' (J : Set (WithConv (A →ₐ[k] k)))))]
  infer_instance

/-- If `i : Y ⟶ Z` is an open immersion of `S`-schemes and `Z` is smooth, then so is `Y`. -/
private lemma smooth_hom_of_isOpenImmersion {S : Scheme.{u}} {Y Z : Over S} (i : Y ⟶ Z)
    (hi : IsOpenImmersion i.left) (hZ : Smooth Z.hom) : Smooth Y.hom := by
  rw [← Over.w i]
  infer_instance

/-- **Smoothness of `(G/P_λ)^J`**: let `G` be reductive over an algebraically closed field and let
`J ≤ G(k)` be `G`-completely reducible. If `U_{-ν} × P_ν ⟶ G` is an open immersion for all `ν`, then
`(G/P_λ)^J` is smooth if and only if `dim C_{U_{-ν}}(J) = dim Lie(U_{-ν})^J` for all `g ∈ G(k)` and
all cocharacters `ν` with `P_ν = gP_λg⁻¹` and `J ≤ L_ν(k)`. -/
theorem IsQuotient.smooth_fixed_iff_of_cell [IsAlgClosed k] [Algebra.FiniteType k A]
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hq : IsQuotient (dynamicParabolicScheme k A c) π)
    (hopen : ∀ ν : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)),
      IsOpenImmersion (((dynamicUnipotentScheme k A ν.neg).incl ⊗ₘ
        (dynamicParabolicScheme k A ν).incl) ≫ μ[(Spec ↧A).asOver (Spec ↧k)]).left)
    {J : Subgroup (WithConv (A →ₐ[k] k))}
    (hJ : IsGCompletelyReducible k A
      (J.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) :
    Smooth (hq.fixed J).hom ↔
      ∀ (g : WithConv (A →ₐ[k] k)) (ν : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))),
        dynamicParabolicIdeal k A ν = dynamicParabolicIdeal k A (cocharConj g c) →
        J ≤ leviSubgroup k k ν →
        algDim (A ⧸ (dynamicUnipotentIdeal k A ν.neg ⊔ centralizerPtsIdeal J)) =
          Module.finrank k (lieFixed J ⊓ pointDerivationKill (k := k)
            (dynamicUnipotentIdeal k A ν.neg) : Submodule k (PointDerivation k A)) := by
  refine ⟨fun hs g ν hν hJν => ?_, fun h => ?_⟩
  · obtain ⟨i, hi, -⟩ := hq.exists_chart_of_le_leviSubgroup hopen hν hJν
    exact (smooth_unipotentFixedScheme_iff ν.neg (le_leviSubgroup_neg hJν)).1
      (smooth_hom_of_isOpenImmersion i hi hs)
  · have := hq.locallyOfFiniteType_fixed hopen J
    choose g ν i _ hν hJν hi he _ using fun x => hq.exists_chart_of_cell hred hopen hJ x
    have htop : (⨆ x, (i x).left.opensRange) = ⊤ := by
      refine opens_eq_top_of_forall_kPoints_mem _ fun x => ?_
      refine TopologicalSpace.Opens.mem_iSup.2 ⟨x,
        (η : 𝟙_ (Over (Spec ↧k)) ⟶ (unipotentFixedScheme (ν x).neg J).carrier).left
          (IsLocalRing.closedPoint k), ?_⟩
      exact left_comp_apply (he x) _
    have : IsZariskiLocalAtSource @Smooth.{u} :=
      HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
    refine of_forall_exists_isOpenImmersion (P := @Smooth) _ fun y => ?_
    obtain ⟨x, hx⟩ := TopologicalSpace.Opens.mem_iSup.1
      (show y ∈ ⨆ x, (i x).left.opensRange from htop ▸ trivial)
    refine ⟨_, (i x).left, hi x, hx, ?_⟩
    rw [Over.w]
    exact (smooth_unipotentFixedScheme_iff (ν x).neg (le_leviSubgroup_neg (hJν x))).2
      (h (g x) (ν x) (hν x) (hJν x))

/-- Let `J ≤ L_λ(k)` be any subgroup and suppose that `U_{-ν} × P_ν ⟶ G` is an open immersion for
all `ν`. If `(G/P_λ)^J` is smooth, then `dim C_{U_{-λ}}(J) = dim Lie(U_{-λ})^J`, because
`C_{U_{-λ}}(J)` is an open neighbourhood of the base point in `(G/P_λ)^J`. -/
theorem IsQuotient.smooth_unipotentFixed_of_smooth_fixed [IsAlgClosed k] [Algebra.FiniteType k A]
    (hq : IsQuotient (dynamicParabolicScheme k A c) π)
    (hopen : ∀ ν : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)),
      IsOpenImmersion (((dynamicUnipotentScheme k A ν.neg).incl ⊗ₘ
        (dynamicParabolicScheme k A ν).incl) ≫ μ[(Spec ↧A).asOver (Spec ↧k)]).left)
    {J : Subgroup (WithConv (A →ₐ[k] k))} (hJ : J ≤ leviSubgroup k k c)
    (hs : Smooth (hq.fixed J).hom) :
    algDim (A ⧸ (dynamicUnipotentIdeal k A c.neg ⊔ centralizerPtsIdeal J)) =
      Module.finrank k (lieFixed J ⊓ pointDerivationKill (k := k)
        (dynamicUnipotentIdeal k A c.neg) : Submodule k (PointDerivation k A)) := by
  obtain ⟨i, hi, -⟩ := hq.exists_chart_basePoint_of_isOpenImmersion
    (hq.isOpenImmersion_comp _ (hopen c)) hJ
  exact (smooth_unipotentFixedScheme_iff c.neg (le_leviSubgroup_neg hJ)).1
    (smooth_hom_of_isOpenImmersion i hi hs)

end GroupScheme

end AlgebraicGeometry
