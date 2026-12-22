import AlgGroups.Structure.GammaPoints
import AlgGroups.Foundations.Quotient
import AlgGroups.Foundations.QuotientAtlas
import AlgGroups.Structure.Dynamic.OpenCell

/-!
# Existence of `G/P_λ` as a scheme

Let `G = Spec A` be a reduced algebraic group over an algebraically closed field `k` (`A` a
finitely generated Hopf domain) and let `λ` be a cocharacter of `G`. We construct the quotient
`π : G ⟶ G/P_λ` by the dynamic parabolic subgroup scheme `P_λ`; "parabolic subgroup" always means a
subgroup `P_λ`.

By `isOpenImmersion_cellTranslate` and `exists_mem_range_cellTranslate`, the translates
`g U_{-λ} P_λ` with `g ∈ G(k)` form an open cover of `G`, and each is isomorphic to
`U_{-λ} × P_λ`. The quotient of such a piece by `P_λ` is `U_{-λ}`, by the first projection, with
section `u ↦ (u, 1)`. These data form a `QuotientAtlas`:
* if `g u x = g' u' x'` then `g u = g' u' (x' x⁻¹)`, so `g u` lies in the piece of `g'` with the
  same coordinate `u'`;
* if `g u = g' u' y` then `g u x = g' u' (y x)`, so `g u x` lies in the piece of `g'`.

So the copies of `U_{-λ}` glue to a `k`-scheme `X` and the projections glue to `π : G ⟶ X`. The
projections are base changes of `P_λ ⟶ Spec k`, so `π` is flat and locally of finite presentation.
The fibres of `π` on `T`-points are the cosets of `P_λ(T)`: this is clear on each piece, and both
conditions are Zariski-local on `T`.

## Main results
* `exists_isQuotient_dynamicParabolicScheme`: the quotient `G/P_λ` exists as a scheme.
* `IsQuotient.isOpenImmersion_cell`: the opposite cell `U_{-λ} ⟶ G/P_λ`, `u ↦ uP_λ`, is an open
  immersion.
-/

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory WithConv
open scoped CategoryTheory.MonObj

universe u

namespace AlgebraicGeometry

namespace GroupScheme

section Exists

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

/-- **The opposite cell** `U_{-λ} ⟶ G/P_λ`, `u ↦ uP_λ`, is an open immersion. -/
theorem IsQuotient.isOpenImmersion_cell [IsAlgClosed k] [Algebra.FiniteType k A] [_root_.IsReduced A]
    {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
    {X : Over (Spec ↧k)} {π : (Spec ↧A).asOver (Spec ↧k) ⟶ X}
    (hq : IsQuotient (dynamicParabolicScheme k A c) π) :
    IsOpenImmersion ((dynamicUnipotentScheme k A c.neg).incl ≫ π).left :=
  hq.isOpenImmersion_comp _ (isOpenImmersion_cellMul c)

variable (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))

/-! ### The pieces `g U_{-λ} P_λ` on points -/

/-- `U_{-λ}` as a scheme over `k`. -/
private noncomputable abbrev cellU : Over (Spec ↧k) := (dynamicUnipotentScheme k A c.neg).carrier

/-- `P_λ` as a scheme over `k`. -/
private noncomputable abbrev cellP : Over (Spec ↧k) := (dynamicParabolicScheme k A c).carrier

/-- The section `u ↦ (u, 1)`. -/
private noncomputable def cellSec : cellU c ⟶ cellU c ⊗ cellP c :=
  lift (𝟙 _) (1 : Points (cellP c) (cellU c))

private lemma comp_cellSec {T : Over (Spec ↧k)} (u : T ⟶ cellU c) :
    u ≫ cellSec c = lift u (1 : Points (cellP c) T) := by
  rw [cellSec, comp_lift, Category.comp_id, MonObj.comp_one]

/-- `g u (x y) = (g u x) y`. -/
private lemma lift_mul_cellTranslate (g : kPoints ((Spec ↧A).asOver (Spec ↧k)))
    {T : Over (Spec ↧k)} (u : T ⟶ cellU c) (x y : Points (cellP c) T) :
    lift u (x * y) ≫ cellTranslate c g =
      (lift u x ≫ cellTranslate c g : Points ((Spec ↧A).asOver (Spec ↧k)) T) *
        (dynamicParabolicScheme k A c).pointsHom T y := by
  rw [lift_cellTranslate, lift_cellTranslate,
    mul_assoc _ _ ((dynamicParabolicScheme k A c).pointsHom T y)]
  congr 1
  exact map_mul ((dynamicParabolicScheme k A c).pointsHom T) x y

private lemma eq_lift {T : Over (Spec ↧k)} (a : T ⟶ cellU c ⊗ cellP c) :
    a = lift (a ≫ fst _ _) (a ≫ snd _ _) := by
  rw [← comp_lift, lift_fst_snd, Category.comp_id]

private lemma sat_over (g g' : kPoints ((Spec ↧A).asOver (Spec ↧k))) {T : Over (Spec ↧k)}
    (a b : T ⟶ cellU c ⊗ cellP c) (h : a ≫ cellTranslate c g = b ≫ cellTranslate c g') :
    ∃ b' : T ⟶ cellU c ⊗ cellP c,
      b' ≫ cellTranslate c g' = a ≫ fst _ _ ≫ cellSec c ≫ cellTranslate c g ∧
        b' ≫ fst _ _ = b ≫ fst _ _ := by
  let x : Points (cellP c) T := a ≫ snd _ _
  let y : Points (cellP c) T := b ≫ snd _ _
  refine ⟨lift (b ≫ fst _ _) (y * x⁻¹), ?_, lift_fst _ _⟩
  have h1 : a ≫ fst _ _ ≫ cellSec c = lift (a ≫ fst _ _) (x * x⁻¹) := by
    rw [mul_inv_cancel, ← comp_cellSec, Category.assoc]
  rw [reassoc_of% h1, lift_mul_cellTranslate, lift_mul_cellTranslate, ← eq_lift, ← eq_lift, h]

private lemma sat_over' (g g' : kPoints ((Spec ↧A).asOver (Spec ↧k))) {T : Over (Spec ↧k)}
    (a b' : T ⟶ cellU c ⊗ cellP c)
    (h : b' ≫ cellTranslate c g' = a ≫ fst _ _ ≫ cellSec c ≫ cellTranslate c g) :
    ∃ b : T ⟶ cellU c ⊗ cellP c, b ≫ cellTranslate c g' = a ≫ cellTranslate c g := by
  let x : Points (cellP c) T := a ≫ snd _ _
  let y : Points (cellP c) T := b' ≫ snd _ _
  refine ⟨lift (b' ≫ fst _ _) (y * x), ?_⟩
  have h1 : a ≫ fst _ _ ≫ cellSec c = lift (a ≫ fst _ _) (1 : Points (cellP c) T) := by
    rw [← comp_cellSec, Category.assoc]
  rw [reassoc_of% h1] at h
  rw [lift_mul_cellTranslate, ← eq_lift, h, ← lift_mul_cellTranslate, one_mul, ← eq_lift]

/-! ### Properties of the slices -/

private lemma flat_cellP_hom : Flat (cellP c).hom := by
  change Flat (Spec.map (CommRingCat.ofHom (algebraMap k (A ⧸ dynamicParabolicIdeal k A c))))
  rw [HasRingHomProperty.Spec_iff (P := @Flat)]
  exact RingHom.flat_algebraMap_iff.mpr inferInstance

private lemma lfp_cellP_hom [Algebra.FiniteType k A] : LocallyOfFinitePresentation (cellP c).hom := by
  change LocallyOfFinitePresentation
    (Spec.map (CommRingCat.ofHom (algebraMap k (A ⧸ dynamicParabolicIdeal k A c))))
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)]
  have : Algebra.FiniteType k (A ⧸ dynamicParabolicIdeal k A c) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  exact RingHom.FinitePresentation.of_finiteType.mp (RingHom.finiteType_algebraMap.mpr this)

private lemma flat_fst : Flat (fst (cellU c) (cellP c)).left := by
  have := flat_cellP_hom c
  exact inferInstanceAs (Flat (pullback.fst (cellU c).hom (cellP c).hom))

private lemma lfp_fst [Algebra.FiniteType k A] :
    LocallyOfFinitePresentation (fst (cellU c) (cellP c)).left := by
  have := lfp_cellP_hom c
  exact inferInstanceAs
    (LocallyOfFinitePresentation (pullback.fst (cellU c).hom (cellP c).hom))

/-! ### The atlas -/

/-- If `a : T ⟶ Y` and `b : T ⟶ Y'` have the same composite to `Z` along `k`-morphisms `Y ⟶ Z` and
`Y' ⟶ Z`, then `a` and `b` induce the same structure of a `k`-scheme on `T`. -/
private lemma comp_hom_eq {Y Y' Z : Over (Spec ↧k)} (f : Y ⟶ Z) (f' : Y' ⟶ Z) {T : Scheme.{u}}
    {a : T ⟶ Y.left} {b : T ⟶ Y'.left} (h : b ≫ f'.left = a ≫ f.left) :
    b ≫ Y'.hom = a ≫ Y.hom := by
  rw [← Over.w f, ← Over.w f', reassoc_of% h]

variable [IsAlgClosed k] [Algebra.FiniteType k A] [_root_.IsReduced A]

/-- The atlas of `G/P_λ`: the pieces `g U_{-λ} P_λ` for `g ∈ G(k)`. -/
private noncomputable def flagAtlas : QuotientAtlas ((Spec ↧A).asOver (Spec ↧k)).left where
  «ι» := kPoints ((Spec ↧A).asOver (Spec ↧k))
  W _ := (cellU c ⊗ cellP c).left
  j g := (cellTranslate c g).left
  open_j g := isOpenImmersion_cellTranslate c g
  covers x := by
    obtain ⟨g, hg⟩ := exists_mem_range_cellTranslate c x
    exact ⟨_, hg⟩
  U _ := (cellU c).left
  p _ := (fst (cellU c) (cellP c)).left
  s _ := (cellSec c).left
  s_p _ := by
    rw [← Over.comp_left, cellSec, lift_fst, Over.id_left]
  sat g g' T a b h := by
    let a' : Over.mk (a ≫ (cellU c ⊗ cellP c).hom) ⟶ cellU c ⊗ cellP c := Over.homMk a rfl
    let b' : Over.mk (a ≫ (cellU c ⊗ cellP c).hom) ⟶ cellU c ⊗ cellP c :=
      Over.homMk b (comp_hom_eq (cellTranslate c g) (cellTranslate c g') h.symm)
    obtain ⟨d, h1, h2⟩ := sat_over c g g' a' b' (Over.OverMorphism.ext h)
    exact ⟨d.left, congrArg CommaMorphism.left h1, congrArg CommaMorphism.left h2⟩
  sat' g g' T a b h := by
    let a' : Over.mk (a ≫ (cellU c ⊗ cellP c).hom) ⟶ cellU c ⊗ cellP c := Over.homMk a rfl
    let b' : Over.mk (a ≫ (cellU c ⊗ cellP c).hom) ⟶ cellU c ⊗ cellP c :=
      Over.homMk b ((comp_hom_eq (fst _ _ ≫ cellSec c ≫ cellTranslate c g)
        (cellTranslate c g') h))
    obtain ⟨d, h1⟩ := sat_over' c g g' a' b' (Over.OverMorphism.ext h)
    exact ⟨d.left, congrArg CommaMorphism.left h1⟩

private lemma flagAtlas_base (g : (flagAtlas c).ι) :
    (flagAtlas c).p g ≫ (cellU c).hom =
      (flagAtlas c).j g ≫ ((Spec ↧A).asOver (Spec ↧k)).hom :=
  (Over.w (fst (cellU c) (cellP c))).trans (Over.w (cellTranslate c g)).symm

/-- `G/P_λ` as a scheme over `k`. -/
private noncomputable def flagX : Over (Spec ↧k) :=
  Over.mk ((flagAtlas c).descOfBase ((Spec ↧A).asOver (Spec ↧k)).hom
    (fun _ => (cellU c).hom) (flagAtlas_base c))

/-- The quotient map `G ⟶ G/P_λ`. -/
private noncomputable def flagπ : (Spec ↧A).asOver (Spec ↧k) ⟶ flagX c :=
  Over.homMk (flagAtlas c).π ((flagAtlas c).π_descOfBase ((Spec ↧A).asOver (Spec ↧k)).hom
    (fun _ => (cellU c).hom) (flagAtlas_base c))

/-! ### The fibres -/

/-- `(g u x) P_λ` depends only on `g` and `u`. -/
private lemma cellTranslate_flagπ (g : kPoints ((Spec ↧A).asOver (Spec ↧k)))
    {T : Over (Spec ↧k)} (a b : T ⟶ cellU c ⊗ cellP c) (h : a ≫ fst _ _ = b ≫ fst _ _) :
    a ≫ cellTranslate c g ≫ flagπ c = b ≫ cellTranslate c g ≫ flagπ c := by
  apply Over.OverMorphism.ext
  obtain ⟨i, h1⟩ : ∃ i : (cellU c).left ⟶ (flagAtlas c).X,
      (cellTranslate c g).left ≫ (flagAtlas c).π = (fst (cellU c) (cellP c)).left ≫ i :=
    ⟨_, (flagAtlas c).j_π g⟩
  have h2 : a.left ≫ (fst (cellU c) (cellP c)).left = b.left ≫ (fst (cellU c) (cellP c)).left :=
    congrArg CommaMorphism.left h
  change a.left ≫ (cellTranslate c g).left ≫ (flagAtlas c).π =
    b.left ≫ (cellTranslate c g).left ≫ (flagAtlas c).π
  rw [h1, reassoc_of% h2]

/-- The fibres of `π` on points of the pieces. -/
private lemma comp_flagπ_iff (g g' : kPoints ((Spec ↧A).asOver (Spec ↧k)))
    {T : Over (Spec ↧k)} (a b : T ⟶ cellU c ⊗ cellP c)
    {x y : Points ((Spec ↧A).asOver (Spec ↧k)) T}
    (hx : a ≫ cellTranslate c g = x) (hy : b ≫ cellTranslate c g' = y) :
    x ≫ flagπ c = y ≫ flagπ c ↔ x⁻¹ * y ∈ (dynamicParabolicScheme k A c).pointsSubgroup T := by
  constructor
  · intro h
    have h1 : ∀ g, (cellTranslate c g).left ≫ (flagAtlas c).π =
      (fst (cellU c) (cellP c)).left ≫ (flagAtlas c).inc g := fun g => (flagAtlas c).j_π g
    have h2 : a.left ≫ (cellTranslate c g).left ≫ (flagAtlas c).π =
        b.left ≫ (cellTranslate c g').left ≫ (flagAtlas c).π := by
      rw [← hx, ← hy, Category.assoc, Category.assoc] at h
      exact congrArg CommaMorphism.left h
    rw [h1, h1] at h2
    obtain ⟨d, h3, h4⟩ := (flagAtlas c).inc_eq' g g' a.left b.left h2
    let d' : T ⟶ cellU c ⊗ cellP c := Over.homMk d
      ((comp_hom_eq (cellTranslate c g) (cellTranslate c g') h3).trans (Over.w a))
    have h5 : d' ≫ cellTranslate c g' = x := (Over.OverMorphism.ext h3).trans hx
    have h6 : d' ≫ fst _ _ = b ≫ fst _ _ := Over.OverMorphism.ext h4
    let p : Points (cellP c) T := d' ≫ snd _ _
    let q : Points (cellP c) T := b ≫ snd _ _
    refine ⟨p⁻¹ * q, ?_⟩
    rw [eq_inv_mul_iff_mul_eq, ← h5, ← hy, eq_lift c d', ← lift_mul_cellTranslate,
      mul_inv_cancel_left, h6, ← eq_lift]
  · rintro ⟨p, hp⟩
    let q : Points (cellP c) T := a ≫ snd _ _
    have h1 : lift (a ≫ fst _ _) (q * p) ≫ cellTranslate c g = y := by
      rw [lift_mul_cellTranslate, ← eq_lift, hx, hp, mul_inv_cancel_left]
    rw [← h1, ← hx, Category.assoc, Category.assoc]
    exact cellTranslate_flagπ c g _ _ (lift_fst _ _).symm

/-- Every `T`-point of `G` lies, locally on `T`, in one of the pieces. -/
private lemma exists_cover {T : Over (Spec ↧k)}
    (x y : Points ((Spec ↧A).asOver (Spec ↧k)) T) :
    ∃ 𝒰 : T.left.OpenCover.{u}, ∀ i, ∃ (g g' : kPoints ((Spec ↧A).asOver (Spec ↧k)))
      (a b : Over.mk (𝒰.f i ≫ T.hom) ⟶ cellU c ⊗ cellP c),
        a ≫ cellTranslate c g = (Over.homMk (𝒰.f i) rfl : Over.mk (𝒰.f i ≫ T.hom) ⟶ T) ≫ x ∧
        b ≫ cellTranslate c g' = (Over.homMk (𝒰.f i) rfl : Over.mk (𝒰.f i ≫ T.hom) ⟶ T) ≫ y := by
  have hopen : ∀ g : kPoints ((Spec ↧A).asOver (Spec ↧k)),
      IsOpenImmersion (cellTranslate c g).left := isOpenImmersion_cellTranslate c
  have hcov : ∀ z : ((Spec ↧A).asOver (Spec ↧k)).left,
      ∃ g : kPoints ((Spec ↧A).asOver (Spec ↧k)), z ∈ Set.range (cellTranslate c g).left :=
    fun z => (exists_mem_range_cellTranslate c z).imp' _ fun _ h => h
  choose r hr using fun t => hcov (x.left t)
  choose s hs using fun t => hcov (y.left t)
  let O : T.left → T.left.Opens := fun t =>
    x.left ⁻¹ᵁ (cellTranslate c (r t)).left.opensRange ⊓
      y.left ⁻¹ᵁ (cellTranslate c (s t)).left.opensRange
  have key : ∀ (z : Points ((Spec ↧A).asOver (Spec ↧k)) T)
      (g : kPoints ((Spec ↧A).asOver (Spec ↧k))) (V : T.left.Opens)
      (_ : V ≤ z.left ⁻¹ᵁ (cellTranslate c g).left.opensRange),
      ∃ a : Over.mk (V.ι ≫ T.hom) ⟶ cellU c ⊗ cellP c,
        a ≫ cellTranslate c g = (Over.homMk V.ι rfl : Over.mk (V.ι ≫ T.hom) ⟶ T) ≫ z := by
    intro z g V hV
    have hr : Set.range (V.ι ≫ z.left) ⊆ Set.range (cellTranslate c g).left := by
      rintro _ ⟨v, rfl⟩
      exact hV v.2
    have hl := IsOpenImmersion.lift_fac (cellTranslate c g).left (V.ι ≫ z.left) hr
    refine ⟨Over.homMk (IsOpenImmersion.lift (cellTranslate c g).left (V.ι ≫ z.left) hr) ?_,
      Over.OverMorphism.ext hl⟩
    rw [← Over.w (cellTranslate c g), reassoc_of% hl, Over.w z]
    rfl
  refine ⟨Scheme.Cover.mkOfCovers T.left (fun t => (O t).toScheme) (fun t => (O t).ι)
    (fun t => ⟨t, ⟨t, hr t, hs t⟩, rfl⟩) (fun t => inferInstance), fun t => ?_⟩
  obtain ⟨a, ha⟩ := key x (r t) (O t) inf_le_left
  obtain ⟨b, hb⟩ := key y (s t) (O t) inf_le_right
  exact ⟨r t, s t, a, b, ha, hb⟩

/-- **`G/P_λ` exists as a scheme**: for a reduced algebraic group `G = Spec A` over an
algebraically closed field `k` and a cocharacter `λ` of `G`, there is a `k`-scheme `X` and a
quotient map `π : G ⟶ X` by `P_λ`. -/
theorem exists_isQuotient_dynamicParabolicScheme :
    ∃ (X : Over (Spec ↧k)) (π : (Spec ↧A).asOver (Spec ↧k) ⟶ X),
      IsQuotient (dynamicParabolicScheme k A c) π := by
  refine ⟨flagX c, flagπ c, (flagAtlas c).flat_π fun _ => flat_fst c, (flagAtlas c).surjective_π,
    (flagAtlas c).locallyOfFinitePresentation_π fun _ => lfp_fst c, fun {T} x y => ?_⟩
  obtain ⟨𝒰, h𝒰⟩ := exists_cover c x y
  have hloc : ∀ i, (Over.homMk (𝒰.f i) rfl : Over.mk (𝒰.f i ≫ T.hom) ⟶ T) ≫ x ≫ flagπ c =
      (Over.homMk (𝒰.f i) rfl : Over.mk (𝒰.f i ≫ T.hom) ⟶ T) ≫ y ≫ flagπ c ↔
      (Over.homMk (𝒰.f i) rfl : Over.mk (𝒰.f i ≫ T.hom) ⟶ T) ≫ (x⁻¹ * y) ∈
        (dynamicParabolicScheme k A c).pointsSubgroup (Over.mk (𝒰.f i ≫ T.hom)) := by
    intro i
    obtain ⟨g, g', a, b, ha, hb⟩ := h𝒰 i
    rw [← Category.assoc, ← Category.assoc, comp_flagπ_iff c g g' a b ha hb, MonObj.comp_mul,
      GrpObj.comp_inv]
  constructor
  · intro h
    exact mem_pointsSubgroup_ofHopfIdeal_of_cover _ _ 𝒰 fun i => (hloc i).1 (by rw [h])
  · rintro ⟨p, hp⟩
    apply Over.OverMorphism.ext
    refine 𝒰.hom_ext _ _ fun i => ?_
    refine congrArg CommaMorphism.left ((hloc i).2 ⟨Over.homMk (𝒰.f i) rfl ≫ p, ?_⟩)
    rw [← hp]
    exact Category.assoc _ p (dynamicParabolicScheme k A c).incl

end Exists

end GroupScheme

end AlgebraicGeometry
