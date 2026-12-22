import AlgGroups.Foundations.FixedScheme
import AlgGroups.Structure.GammaPoints
import AlgGroups.Foundations.Quotient
import AlgGroups.Structure.Regular
import AlgGroups.Structure.Transporter.Cell

/-!
# The chart of `(G/P_λ)^J` at the base point

Let `G = Spec A` be an affine group scheme over a field `k`, let `λ` be a cocharacter of `G` and
let `π : G ⟶ G/P_λ` be the quotient by the dynamic parabolic subgroup scheme `P_λ`. For a subgroup
`J` of `G(k)` let `(G/P_λ)^J` be the closed subscheme of `G/P_λ` of points fixed by `J`.

Suppose that `J ≤ L_λ(k)` and that `U_{-λ} ⟶ G/P_λ`, `u ↦ uP_λ`, is an open immersion (the opposite
cell). Then `u ↦ uP_λ` restricts to an open immersion `C_{U_{-λ}}(J) ⟶ (G/P_λ)^J`. Indeed, for a
`T`-point `u` of `U_{-λ}` and `j ∈ J` we have `j • uP_λ = (juj⁻¹)P_λ` as `j ∈ P_λ`, and
`juj⁻¹ ∈ U_{-λ}(T)` as `L_λ = L_{-λ}` normalises `U_{-λ}`. As `U_{-λ} ⟶ G/P_λ` is a monomorphism,
`uP_λ` is fixed by `J` if and only if `u` centralises `J`. So `C_{U_{-λ}}(J)` is the inverse image
of `(G/P_λ)^J` in `U_{-λ}`.

## Main definitions
* `ratPt g`: the rational point `Spec k ⟶ Spec A` given by an algebra homomorphism `g : A → k`.
* `IsQuotient.fixed hq J`: the fixed-point scheme `(G/H)^J`.
* `unipotentFixedScheme c J`: the closed subgroup scheme `C_{U_λ}(J)` of `G`.

## Main results
* `toUnit_comp_ratPt`, `ratPt_mul`, `ratPt_bijective`, `ratPt_mem_iff`: properties of `ratPt`.
* `IsQuotient.exists_comp_fixedByIncl_iff`: the `T`-points of `(G/H)^J`.
* `IsQuotient.exists_comp_fixedByIncl_iff_mem`: for `u ∈ U_{-λ}(T)`, the point `uP_λ` lies in
  `(G/P_λ)^J` if and only if `u ∈ C_{U_{-λ}}(J)(T)`.
* `IsQuotient.exists_chart_basePoint_of_isOpenImmersion`: the chart at the base point.
* `IsQuotient.existsUnique_basePoint`, `IsQuotient.one_comp_chart`: the base point is a `k`-point
  of `(G/P_λ)^J`, and the chart sends the identity to it.
-/

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory WithConv
open scoped CategoryTheory.MonObj

universe u

namespace AlgebraicGeometry

namespace GroupScheme

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

attribute [local instance] gammaAlgebra

/-! ### Rational points of `Spec A` -/

section RatPt

/-- The rational point of `G = Spec A` given by an algebra map `A → k`. -/
noncomputable def ratPt (g : WithConv (A →ₐ[k] k)) : kPoints ((Spec ↧A).asOver (Spec ↧k)) :=
  (baseSpecIsoUnit k).inv ≫ Spec.mapMulEquiv (R := k) (S := A) (T := k) g

/-- `ratPt` is multiplicative. -/
theorem ratPt_mul (g h : WithConv (A →ₐ[k] k)) : ratPt (g * h) = ratPt g * ratPt h := by
  rw [ratPt, map_mul, MonObj.comp_mul]
  rfl

/-- `ratPt` sends the identity to the identity. -/
theorem ratPt_one : ratPt (1 : WithConv (A →ₐ[k] k)) = 1 := by
  rw [ratPt, map_one, MonObj.comp_one]

/-- `ratPt` commutes with inversion. -/
theorem ratPt_inv (g : WithConv (A →ₐ[k] k)) : ratPt g⁻¹ = (ratPt g)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← ratPt_mul, inv_mul_cancel, ratPt_one]

/-- Every rational point of `Spec A` is `ratPt g` for a unique `g : A → k`. -/
theorem ratPt_bijective : Function.Bijective (ratPt (k := k) (A := A)) := by
  refine ⟨fun g h hgh => ?_, fun x => ?_⟩
  · exact (Spec.mapMulEquiv (R := k) (S := A) (T := k)).injective
      ((cancel_epi (baseSpecIsoUnit k).inv).mp hgh)
  · obtain ⟨g, hg⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective
      ((baseSpecIsoUnit k).hom ≫ x)
    exact ⟨g, by rw [ratPt, hg, Iso.inv_hom_id_assoc]⟩

/-- The point `ratPt g`, viewed as a `T`-point of `G = Spec A`, corresponds to the composite of
`g : A → k` with the structure map `k → Γ(T)`. -/
theorem toUnit_comp_ratPt (T : Over (Spec ↧k)) (g : WithConv (A →ₐ[k] k)) :
    toUnit T ≫ ratPt g = pointsEquivGamma T (ptT Γ(T.left, ⊤) g) := by
  have h1 : T.left.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso ↧k).inv ≫ T.hom.appTop) = T.hom := by
    rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv]
    exact Category.comp_id _
  have h2 : CommRingCat.ofHom (ptT Γ(T.left, ⊤) g).ofConv.toRingHom =
      CommRingCat.ofHom g.ofConv.toRingHom ≫ ((Scheme.ΓSpecIso ↧k).inv ≫ T.hom.appTop) := by
    ext a
    exact convPost_ofConv_apply k (Algebra.ofId k Γ(T.left, ⊤)) g a
  have h3 : ClosedSubgroupScheme.affineLeft (toUnit T ≫ ratPt g) =
      T.hom ≫ Spec.map (CommRingCat.ofHom g.ofConv.toRingHom) :=
    congrArg (T.hom ≫ ·) (Category.id_comp (Spec.map (CommRingCat.ofHom g.ofConv.toRingHom)))
  ext1
  refine h3.trans (Eq.trans ?_ (pointsEquivGamma_left T _).symm)
  rw [h2, Spec.map_comp, reassoc_of% h1]

/-- `toUnit_comp_ratPt` for the inverse of `pointsEquivGamma`. -/
theorem pointsEquivGamma_symm_toUnit_comp_ratPt (T : Over (Spec ↧k)) (g : WithConv (A →ₐ[k] k)) :
    (pointsEquivGamma T).symm (toUnit T ≫ ratPt g) = ptT Γ(T.left, ⊤) g := by
  rw [toUnit_comp_ratPt, MulEquiv.symm_apply_apply]

/-- If `g : A → k` kills the Hopf ideal `I`, then `ratPt g`, viewed as a `T`-point, lies in the
closed subgroup scheme `Spec (A / I)`. -/
theorem toUnit_comp_ratPt_mem (I : Ideal A) [I.IsHopfIdeal k] (T : Over (Spec ↧k))
    {g : WithConv (A →ₐ[k] k)} (hg : KillsIdeal k A I g) :
    toUnit T ≫ ratPt g ∈ (ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup T := by
  rw [toUnit_comp_ratPt, pointsEquivGamma_mem_iff]
  intro a ha
  rw [convPost_ofConv_apply, hg a ha, map_zero]

/-- `ratPt g` lies in the closed subgroup scheme `Spec (A / I)` if and only if `g` kills the Hopf
ideal `I`. -/
theorem ratPt_mem_iff (I : Ideal A) [I.IsHopfIdeal k] (g : WithConv (A →ₐ[k] k)) :
    ratPt g ∈ (ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup (𝟙_ (Over (Spec ↧k))) ↔
      KillsIdeal k A I g := by
  have h1 : toUnit (𝟙_ (Over (Spec ↧k))) ≫ ratPt g = ratPt g := by
    rw [toUnit_unique (toUnit (𝟙_ (Over (Spec ↧k)))) (𝟙 _), Category.id_comp]
  refine ⟨fun h a ha => ?_, fun h => h1 ▸ toUnit_comp_ratPt_mem I _ h⟩
  have : Nontrivial Γ((𝟙_ (Over (Spec ↧k))).left, ⊤) :=
    (Scheme.ΓSpecIso ↧k).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  rw [← h1, toUnit_comp_ratPt, pointsEquivGamma_mem_iff] at h
  have h2 := h a ha
  rw [convPost_ofConv_apply] at h2
  exact (map_eq_zero_iff _ (algebraMap k Γ((𝟙_ (Over (Spec ↧k))).left, ⊤)).injective).mp h2

end RatPt

/-! ### The fixed-point scheme `(G/H)^J` -/

section Fixed

/-- The fixed-point scheme `(G/H)^J`, for `J ≤ G(k)`. -/
noncomputable abbrev IsQuotient.fixed {H : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k))}
    {X : Over (Spec ↧k)} {π : (Spec ↧A).asOver (Spec ↧k) ⟶ X} (hq : IsQuotient H π)
    (J : Subgroup (WithConv (A →ₐ[k] k))) : Over (Spec ↧k) :=
  hq.action.fixedBy (ratPt '' (J : Set (WithConv (A →ₐ[k] k))))

/-- **The `T`-points of `(G/H)^J`**: a `T`-point `x` of `G/H` lies in `(G/H)^J` if and only if
`j • x = x` for all `j ∈ J`. -/
theorem IsQuotient.exists_comp_fixedByIncl_iff
    {H : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k))}
    {X : Over (Spec ↧k)} {π : (Spec ↧A).asOver (Spec ↧k) ⟶ X} (hq : IsQuotient H π)
    (J : Subgroup (WithConv (A →ₐ[k] k))) {T : Over (Spec ↧k)} (x : T ⟶ X) :
    (∃ y : T ⟶ hq.fixed J, y ≫ hq.action.fixedByIncl _ = x) ↔
      ∀ j ∈ J, hq.action.smulPoints (toUnit T ≫ ratPt j) x = x := by
  have := hq.isSeparated
  rw [Action.exists_comp_fixedByIncl_iff]
  exact Set.forall_mem_image

/-- The scheme `C_{U_λ}(J)`, as a closed subgroup scheme of `G`. -/
noncomputable abbrev unipotentFixedScheme (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (J : Subgroup (WithConv (A →ₐ[k] k))) :
    ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k)) :=
  ClosedSubgroupScheme.ofHopfIdeal k A (dynamicUnipotentIdeal k A c ⊔ centralizerPtsIdeal J)

/-- `L_{-λ}(T) = L_λ(T)`. -/
private lemma leviSubgroup_neg_eq (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (T : Type u) [CommRing T] [Algebra k T] : leviSubgroup k T c.neg = leviSubgroup k T c := by
  ext g
  rw [← killsIdeal_levi_iff, ← killsIdeal_levi_iff, dynamicLeviIdeal_neg]

/-- `L_λ(k) ≤ P_λ(k)`, in terms of ideals. -/
private lemma killsIdeal_parabolic_of_mem_leviSubgroup
    {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} {g : WithConv (A →ₐ[k] k)}
    (hg : g ∈ leviSubgroup k k c) : KillsIdeal k A (dynamicParabolicIdeal k A c) g := by
  rw [killsIdeal_parabolic_iff, mem_parSubgroup_iff]
  exact fun a n hn => (mem_leviSubgroup_iff k k c g).1 hg a n hn.ne

/-- `L_λ(k)` normalises `U_{-λ}(T)`, in terms of ideals. -/
private lemma killsIdeal_unipotent_neg_conj
    {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} {T : Type u} [CommRing T] [Algebra k T]
    {j : WithConv (A →ₐ[k] k)} (hj : j ∈ leviSubgroup k k c) {x : WithConv (A →ₐ[k] T)}
    (hx : KillsIdeal k A (dynamicUnipotentIdeal k A c.neg) x) :
    KillsIdeal k A (dynamicUnipotentIdeal k A c.neg) (ptT T j * x * (ptT T j)⁻¹) := by
  rw [killsIdeal_unipotent_iff] at hx ⊢
  refine conj_mem_uniSubgroup_of_mem_leviSubgroup ?_ hx
  rw [leviSubgroup_neg_eq]
  exact ptT_mem_leviSubgroup T hj

variable {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
  {X : Over (Spec ↧k)} {π : (Spec ↧A).asOver (Spec ↧k) ⟶ X}

/-- Let `J ≤ L_λ(k)` and suppose that `U_{-λ} ⟶ G/P_λ` is an open immersion. For `u ∈ U_{-λ}(T)`,
the point `uP_λ` lies in `(G/P_λ)^J` if and only if `u ∈ C_{U_{-λ}}(J)(T)`. -/
theorem IsQuotient.exists_comp_fixedByIncl_iff_mem
    (hq : IsQuotient (dynamicParabolicScheme k A c) π)
    (hcell : IsOpenImmersion ((dynamicUnipotentScheme k A c.neg).incl ≫ π).left)
    {J : Subgroup (WithConv (A →ₐ[k] k))} (hJ : J ≤ leviSubgroup k k c) {T : Over (Spec ↧k)}
    {u : Points ((Spec ↧A).asOver (Spec ↧k)) T}
    (hu : u ∈ (dynamicUnipotentScheme k A c.neg).pointsSubgroup T) :
    (∃ y : T ⟶ hq.fixed J, y ≫ hq.action.fixedByIncl _ = u ≫ π) ↔
      u ∈ (unipotentFixedScheme c.neg J).pointsSubgroup T := by
  have hmono : Mono ((dynamicUnipotentScheme k A c.neg).incl ≫ π) := by
    have : Mono ((dynamicUnipotentScheme k A c.neg).incl ≫ π).left := inferInstance
    exact Over.mono_of_mono_left _
  have hinj : ∀ v ∈ (dynamicUnipotentScheme k A c.neg).pointsSubgroup T,
      v ≫ π = u ≫ π ↔ v = u := by
    rintro v ⟨v', rfl⟩
    obtain ⟨u', rfl⟩ := hu
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    change (v' ≫ (dynamicUnipotentScheme k A c.neg).incl) ≫ π =
      (u' ≫ (dynamicUnipotentScheme k A c.neg).incl) ≫ π at h
    rw [Category.assoc, Category.assoc, cancel_mono] at h
    rw [h]
  rw [hq.exists_comp_fixedByIncl_iff]
  obtain ⟨x, rfl⟩ := (pointsEquivGamma (k := k) (A := A) T).surjective u
  rw [pointsEquivGamma_mem_iff] at hu
  rw [pointsEquivGamma_mem_iff, killsIdeal_sup_iff, killsIdeal_centralizerPtsIdeal_iff,
    and_iff_right hu]
  refine forall₂_congr fun j hj => ?_
  have hP := inv_mem (toUnit_comp_ratPt_mem (dynamicParabolicIdeal k A c) T
    (killsIdeal_parabolic_of_mem_leviSubgroup (hJ hj)))
  have hmem : pointsEquivGamma T (ptT Γ(T.left, ⊤) j * x * (ptT Γ(T.left, ⊤) j)⁻¹) ∈
      (dynamicUnipotentScheme k A c.neg).pointsSubgroup T := by
    rw [pointsEquivGamma_mem_iff]
    exact killsIdeal_unipotent_neg_conj (hJ hj) hu
  have hconj : (toUnit T ≫ ratPt j) * pointsEquivGamma T x * (toUnit T ≫ ratPt j)⁻¹ =
      pointsEquivGamma T (ptT Γ(T.left, ⊤) j * x * (ptT Γ(T.left, ⊤) j)⁻¹) := by
    rw [toUnit_comp_ratPt, map_mul, map_mul, map_inv]
  have hsmul : hq.action.smulPoints (toUnit T ≫ ratPt j) (pointsEquivGamma T x ≫ π) =
      pointsEquivGamma T (ptT Γ(T.left, ⊤) j * x * (ptT Γ(T.left, ⊤) j)⁻¹) ≫ π := by
    rw [hq.smulPoints_comp, ← hconj]
    exact (hq.mul_comp _ _ hP).symm
  rw [hsmul]
  exact (hinj _ hmem).trans (pointsEquivGamma T).injective.eq_iff

/-- **Chart at the base point**: let `J ≤ L_λ(k)` and suppose that `U_{-λ} ⟶ G/P_λ` is an open
immersion. Then `u ↦ uP_λ` is an open immersion `C_{U_{-λ}}(J) ⟶ (G/P_λ)^J`. -/
theorem IsQuotient.exists_chart_basePoint_of_isOpenImmersion
    (hq : IsQuotient (dynamicParabolicScheme k A c) π)
    (hcell : IsOpenImmersion ((dynamicUnipotentScheme k A c.neg).incl ≫ π).left)
    {J : Subgroup (WithConv (A →ₐ[k] k))} (hJ : J ≤ leviSubgroup k k c) :
    ∃ i : (unipotentFixedScheme c.neg J).carrier ⟶ hq.fixed J, IsOpenImmersion i.left ∧
      i ≫ hq.action.fixedByIncl _ = (unipotentFixedScheme c.neg J).incl ≫ π := by
  obtain ⟨j, hj⟩ : unipotentFixedScheme c.neg J ≤ dynamicUnipotentScheme k A c.neg :=
    (ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff _ _).2 le_sup_left
  obtain ⟨i, hi⟩ := (hq.exists_comp_fixedByIncl_iff_mem hcell hJ ⟨j, hj⟩).2
    ⟨𝟙 _, Category.id_comp (unipotentFixedScheme c.neg J).incl⟩
  refine ⟨i, ?_, hi⟩
  have hmono : Mono (unipotentFixedScheme c.neg J).incl := by
    have : Mono (unipotentFixedScheme c.neg J).incl.left := inferInstance
    exact Over.mono_of_mono_left _
  have hmonoU : Mono (dynamicUnipotentScheme k A c.neg).incl := by
    have : Mono (dynamicUnipotentScheme k A c.neg).incl.left := inferInstance
    exact Over.mono_of_mono_left _
  have hex : ∀ s : PullbackCone (hq.action.fixedByIncl (ratPt '' (J : Set (WithConv (A →ₐ[k] k)))))
      ((dynamicUnipotentScheme k A c.neg).incl ≫ π),
      ∃ l : s.pt ⟶ (unipotentFixedScheme c.neg J).carrier,
        l ≫ (unipotentFixedScheme c.neg J).incl =
          s.snd ≫ (dynamicUnipotentScheme k A c.neg).incl := fun s =>
    (hq.exists_comp_fixedByIncl_iff_mem hcell hJ ⟨s.snd, rfl⟩).1
      ⟨s.fst, s.condition.trans (Category.assoc _ _ _).symm⟩
  have hpb : IsPullback i j (hq.action.fixedByIncl _)
      ((dynamicUnipotentScheme k A c.neg).incl ≫ π) := by
    refine ⟨⟨by rw [hi, reassoc_of% hj]⟩,
      ⟨PullbackCone.IsLimit.mk _ (fun s => (hex s).choose) (fun s => ?_) (fun s => ?_)
        fun s m _ h2 => ?_⟩⟩
    · rw [← cancel_mono (hq.action.fixedByIncl _), Category.assoc, hi,
        reassoc_of% (hex s).choose_spec, s.condition]
    · rw [← cancel_mono (dynamicUnipotentScheme k A c.neg).incl, Category.assoc, hj,
        (hex s).choose_spec]
    · rw [← cancel_mono (unipotentFixedScheme c.neg J).incl, (hex s).choose_spec, ← h2,
        Category.assoc, hj]
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (hpb.map (Over.forget (Spec ↧k))).flip hcell

/-- For `J ≤ L_λ(k)`, the base point `P_λ` of `G/P_λ` is a `k`-point of `(G/P_λ)^J`. -/
theorem IsQuotient.existsUnique_basePoint (hq : IsQuotient (dynamicParabolicScheme k A c) π)
    {J : Subgroup (WithConv (A →ₐ[k] k))} (hJ : J ≤ leviSubgroup k k c) :
    ∃! x : 𝟙_ (Over (Spec ↧k)) ⟶ hq.fixed J, x ≫ hq.action.fixedByIncl _ = η ≫ π := by
  obtain ⟨x, hx⟩ := (hq.exists_comp_fixedByIncl_iff J (η ≫ π)).2 fun j hj => by
    have h1 := (hq.smulPoints_basePoint_iff _).2 (toUnit_comp_ratPt_mem
      (dynamicParabolicIdeal k A c) (𝟙_ (Over (Spec ↧k)))
      (killsIdeal_parabolic_of_mem_leviSubgroup (hJ hj)))
    rw [toUnit_unique (toUnit (𝟙_ (Over (Spec ↧k)))) (𝟙 _), Category.id_comp] at h1 ⊢
    rwa [Category.id_comp] at h1
  exact ⟨x, hx, fun y hy => by rw [← cancel_mono (hq.action.fixedByIncl _), hx, hy]⟩

/-- **The chart sends the identity to the base point**: if `i : C_{U_{-λ}}(J) ⟶ (G/P_λ)^J` is given
by `u ↦ uP_λ`, then `i(1)` is the `k`-point `x` of `(G/P_λ)^J` lying over the base point `P_λ`. -/
theorem IsQuotient.one_comp_chart (hq : IsQuotient (dynamicParabolicScheme k A c) π)
    {J : Subgroup (WithConv (A →ₐ[k] k))}
    {i : (unipotentFixedScheme c.neg J).carrier ⟶ hq.fixed J}
    (hi : i ≫ hq.action.fixedByIncl _ = (unipotentFixedScheme c.neg J).incl ≫ π)
    {x : 𝟙_ (Over (Spec ↧k)) ⟶ hq.fixed J} (hx : x ≫ hq.action.fixedByIncl _ = η ≫ π) :
    η ≫ i = x := by
  rw [← cancel_mono (hq.action.fixedByIncl _), hx, Category.assoc, hi, ← Category.assoc,
    IsMonHom.one_hom]

end Fixed

end GroupScheme

end AlgebraicGeometry
