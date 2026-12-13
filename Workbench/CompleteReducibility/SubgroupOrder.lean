/-
Copyright (c) 2026 Alastair Litterick, Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Workbench.CompleteReducibility.Subgroup
import Workbench.CompleteReducibility.LieAlgebra

/-!
# The containment order on closed subgroup schemes

For closed subgroup schemes `H H'` of a group scheme `G` over `S`, we write `H ≤ H'` when the
closed immersion `H.incl` factors through `H'.incl`, i.e. `H` is contained in `H'` as a closed
subscheme.  This is a preorder, not a partial order: `H ≤ H' ≤ H` says only that `H` and `H'`
are isomorphic over `G`, not that they are equal.

## Main results
* `ClosedSubgroupScheme.instPreorder`: the preorder, with `le_def`.
* `ClosedSubgroupScheme.factor`: the (unique) factorising morphism `H.carrier ⟶ H'.carrier`;
  it is a closed immersion (`isClosedImmersion_factor`) and a homomorphism of group schemes
  (`isMonHom_factor`).
* `ClosedSubgroupScheme.pointsSubgroup_mono`: `H ≤ H'` implies `H(T) ≤ H'(T)` for every `T`.
* `ClosedSubgroupScheme.le_top_group`: every closed subgroup scheme is contained in `top G`.
* `ClosedSubgroupScheme.sectionsPullback`, `sectionsHom`: the pullback of global functions along a
  morphism to an affine scheme, and along `H.incl`.
* `ClosedSubgroupScheme.le_ofHopfIdeal_iff`: for `H` a closed subgroup scheme of an affine group
  scheme `Spec A`, `H ≤ ofHopfIdeal R A J` if and only if every `a ∈ J`, regarded as a global
  function on `H.carrier.left`, is zero.
* `ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff`: `ofHopfIdeal I ≤ ofHopfIdeal J ↔ J ≤ I`.
* `ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff`: a rational point of
  `Spec A` lies in `ofHopfIdeal I` if and only if the corresponding algebra homomorphism
  `A → R` kills `I`.
* `ClosedSubgroupScheme.le_ofHopfIdeal_iff_pointsSubgroup_le`: over an algebraically closed field
  `k`, for `H` reduced and locally of finite type, containment in `ofHopfIdeal k A J` is detected
  on `k`-points.
* `ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff_pointsSubgroup_le`: the same for two
  quotients `ofHopfIdeal I`, `ofHopfIdeal J`, where only `Spec (A / I)` needs to be reduced and
  locally of finite type; `pointsSubgroup_ofHopfIdeal_le_iff` gives the ideal-theoretic form.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry

namespace GroupScheme

namespace ClosedSubgroupScheme

section Order

variable {S : Scheme.{u}} {G : Over S} [GrpObj G]

/-- `H ≤ H'` means that `H.incl` factors through `H'.incl`: `H` is contained in `H'` as a closed
subscheme of `G`. -/
instance : LE (ClosedSubgroupScheme G) where
  le H H' := ∃ f : H.carrier ⟶ H'.carrier, f ≫ H'.incl = H.incl

lemma le_def {H H' : ClosedSubgroupScheme G} :
    H ≤ H' ↔ ∃ f : H.carrier ⟶ H'.carrier, f ≫ H'.incl = H.incl :=
  Iff.rfl

/-- Containment of closed subgroup schemes is a preorder.  It is not antisymmetric: `H ≤ H' ≤ H`
only says that `H` and `H'` are isomorphic over `G`. -/
instance instPreorder : Preorder (ClosedSubgroupScheme G) where
  le_refl H := ⟨𝟙 H.carrier, Category.id_comp _⟩
  le_trans H H' H'' h h' := by
    obtain ⟨f, hf⟩ := h
    obtain ⟨g, hg⟩ := h'
    exact ⟨f ≫ g, by rw [Category.assoc, hg, hf]⟩

/-- A closed subgroup scheme's inclusion is a monomorphism in `Over S`. -/
instance mono_incl (H : ClosedSubgroupScheme G) : Mono H.incl :=
  have : Mono H.incl.left := inferInstance
  Over.mono_of_mono_left _

/-- The factorisation `H.carrier ⟶ H'.carrier` of `H.incl` through `H'.incl`, given `H ≤ H'`. -/
noncomputable def factor {H H' : ClosedSubgroupScheme G} (h : H ≤ H') :
    H.carrier ⟶ H'.carrier :=
  Classical.choose h

@[reassoc (attr := simp)]
lemma factor_comp_incl {H H' : ClosedSubgroupScheme G} (h : H ≤ H') :
    factor h ≫ H'.incl = H.incl :=
  Classical.choose_spec h

/-- The factorisation of `H.incl` through `H'.incl` is unique. -/
lemma factor_unique {H H' : ClosedSubgroupScheme G} {f₁ f₂ : H.carrier ⟶ H'.carrier}
    (h₁ : f₁ ≫ H'.incl = H.incl) (h₂ : f₂ ≫ H'.incl = H.incl) : f₁ = f₂ :=
  (cancel_mono H'.incl).mp (h₁.trans h₂.symm)

/-- Any factorisation of `H.incl` through `H'.incl` is the canonical one `factor h`. -/
lemma eq_factor {H H' : ClosedSubgroupScheme G} (h : H ≤ H') {f : H.carrier ⟶ H'.carrier}
    (hf : f ≫ H'.incl = H.incl) : f = factor h :=
  factor_unique hf (factor_comp_incl h)

/-- The factorisation `H.carrier ⟶ H'.carrier` is a closed immersion. -/
instance isClosedImmersion_factor {H H' : ClosedSubgroupScheme G} (h : H ≤ H') :
    IsClosedImmersion (factor h).left := by
  have hc : IsClosedImmersion ((factor h).left ≫ H'.incl.left) := by
    rw [← Over.comp_left, factor_comp_incl]
    exact H.isClosedImmersion
  exact IsClosedImmersion.of_comp_isClosedImmersion _ H'.incl.left

/-- The factorisation `H.carrier ⟶ H'.carrier` is a homomorphism of group schemes. -/
instance isMonHom_factor {H H' : ClosedSubgroupScheme G} (h : H ≤ H') :
    IsMonHom (factor h) where
  one_hom := by
    rw [← cancel_mono H'.incl, Category.assoc, factor_comp_incl, IsMonHom.one_hom H.incl,
      IsMonHom.one_hom H'.incl]
  mul_hom := by
    rw [← cancel_mono H'.incl, Category.assoc, Category.assoc, factor_comp_incl,
      IsMonHom.mul_hom H.incl, IsMonHom.mul_hom H'.incl,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc, factor_comp_incl]

/-- Containment of closed subgroup schemes gives containment of the groups of `T`-points. -/
lemma pointsSubgroup_mono {H H' : ClosedSubgroupScheme G} (h : H ≤ H') (T : Over S) :
    H.pointsSubgroup T ≤ H'.pointsSubgroup T := by
  rintro g ⟨x, rfl⟩
  refine ⟨x ≫ factor h, ?_⟩
  change (x ≫ factor h) ≫ H'.incl = x ≫ H.incl
  rw [Category.assoc, factor_comp_incl]

/-- Every closed subgroup scheme of `G` is contained in `G` itself. -/
lemma le_top_group (H : ClosedSubgroupScheme G) : H ≤ top G :=
  ⟨H.incl, Category.comp_id _⟩

end Order

section Sections

/-- Pullback of global functions: for `u : X ⟶ Spec A`, the ring homomorphism
`A ⟶ Γ(X, ⊤)` sending `a` to the function `u^* a` on `X`. -/
noncomputable def sectionsPullback {X : Scheme.{u}} {A : CommRingCat.{u}} (u : X ⟶ Spec A) :
    A ⟶ Γ(X, ⊤) :=
  (Scheme.ΓSpecIso A).inv ≫ u.appTop

lemma sectionsPullback_comp_map {X : Scheme.{u}} {A B : CommRingCat.{u}} (u : X ⟶ Spec B)
    (φ : A ⟶ B) : sectionsPullback (u ≫ Spec.map φ) = φ ≫ sectionsPullback u := by
  simp [sectionsPullback]

/-- A morphism `g : X ⟶ Spec A` factors through the closed subscheme `Spec (A / J)` if and only
if every `a ∈ J` pulls back to the zero function on `X`. -/
lemma exists_factor_iff_sectionsPullback {X : Scheme.{u}} {A : CommRingCat.{u}} (J : Ideal A)
    (g : X ⟶ Spec A) :
    (∃ f : X ⟶ Spec (CommRingCat.of (A ⧸ J)),
        f ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) = g) ↔
      ∀ a ∈ J, sectionsPullback g a = 0 := by
  constructor
  · rintro ⟨f, rfl⟩ a ha
    rw [sectionsPullback_comp_map]
    change sectionsPullback f (Ideal.Quotient.mk J a) = 0
    rw [(Ideal.Quotient.eq_zero_iff_mem (I := J)).mpr ha, map_zero]
  · intro h
    let χ' : CommRingCat.of (A ⧸ J) ⟶ Γ(X, ⊤) :=
      CommRingCat.ofHom (Ideal.Quotient.lift J (sectionsPullback g).hom h)
    refine ⟨X.toSpecΓ ≫ Spec.map χ', ?_⟩
    have hχ : CommRingCat.ofHom (Ideal.Quotient.mk J) ≫ χ' = sectionsPullback g := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro a
      exact Ideal.Quotient.lift_mk J (sectionsPullback g).hom h (a := a)
    rw [Category.assoc, ← Spec.map_comp, hχ]
    have := Scheme.toSpecΓ_naturality g
    calc X.toSpecΓ ≫ Spec.map (sectionsPullback g)
        = (X.toSpecΓ ≫ Spec.map g.appTop) ≫ Spec.map (Scheme.ΓSpecIso A).inv := by
          rw [Category.assoc, ← Spec.map_comp]; rfl
      _ = g := by
          rw [← this, Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

end Sections

section Affine

variable {R A : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A]

/-- The underlying morphism of schemes `T.left ⟶ Spec A` of a morphism `T ⟶ Spec A` in
`Over (Spec R)`, with the target displayed as `Spec A` rather than `(Spec A).asOver.left`. -/
noncomputable def affineLeft {T : Over (Spec ↧R)} (g : T ⟶ (Spec ↧A).asOver (Spec ↧R)) :
    T.left ⟶ Spec ↧A :=
  g.left

/-- For a closed subgroup scheme `H` of the affine group scheme `Spec A`, the ring homomorphism
`A → Γ(H, ⊤)` giving the pullback of functions along `H.incl`. -/
noncomputable def sectionsHom (H : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧R))) :
    ↧A ⟶ Γ(H.carrier.left, ⊤) :=
  sectionsPullback (affineLeft H.incl)

/-- A morphism `g : T ⟶ Spec A` in `Over (Spec R)` factors through `Spec (A / J)` over `Spec R`
if and only if its underlying morphism of schemes factors through `Spec (A / J)`. -/
lemma exists_factor_over_iff (J : Ideal A) [J.IsHopfIdeal R] (T : Over (Spec ↧R))
    (g : T ⟶ (Spec ↧A).asOver (Spec ↧R)) :
    (∃ h : T ⟶ (ofHopfIdeal R A J).carrier, h ≫ (ofHopfIdeal R A J).incl = g) ↔
      ∃ f : T.left ⟶ Spec (CommRingCat.of (A ⧸ J)),
        f ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) = affineLeft g := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f.left, congrArg CommaMorphism.left hf⟩
  · rintro ⟨f, hf⟩
    have hw : f ≫ Spec.map (CommRingCat.ofHom (algebraMap R (A ⧸ J))) = T.hom := by
      have h1 : affineLeft g ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) = T.hom :=
        Over.w g
      calc f ≫ Spec.map (CommRingCat.ofHom (algebraMap R (A ⧸ J)))
          = (f ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) ≫
              Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
            rw [Category.assoc, ← Spec.map_comp]; rfl
        _ = T.hom := by rw [hf]; exact h1
    refine ⟨Over.homMk f hw, ?_⟩
    ext1
    exact hf

/-- A closed subgroup scheme `H` of the affine group scheme `Spec A` is contained in the closed
subgroup scheme `Spec (A / J)` if and only if every `a ∈ J` pulls back to the zero global function
on `H.carrier.left`. -/
lemma le_ofHopfIdeal_iff (H : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧R)))
    (J : Ideal A) [J.IsHopfIdeal R] :
    H ≤ ofHopfIdeal R A J ↔ ∀ a ∈ J, sectionsHom H a = 0 :=
  (exists_factor_over_iff J H.carrier H.incl).trans
    (exists_factor_iff_sectionsPullback (A := ↧A) J (affineLeft H.incl))

lemma sectionsPullback_map {A B : CommRingCat.{u}} (φ : A ⟶ B) :
    sectionsPullback (Spec.map φ) = φ ≫ (Scheme.ΓSpecIso B).inv := by
  simp [sectionsPullback]

/-- The function `φ a` on `Spec B` is zero if and only if `φ a = 0` in `B`. -/
lemma sectionsPullback_map_eq_zero_iff {A B : CommRingCat.{u}} (φ : A ⟶ B) (a : A) :
    sectionsPullback (Spec.map φ) a = 0 ↔ φ a = 0 := by
  rw [sectionsPullback_map, CommRingCat.comp_apply]
  exact map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso B).inv).1

lemma affineLeft_incl_ofHopfIdeal (I : Ideal A) [I.IsHopfIdeal R] :
    affineLeft (ofHopfIdeal R A I).incl =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) :=
  rfl

/-- For Hopf ideals `I` and `J` of `A`, `Spec (A / I) ≤ Spec (A / J)` as closed subgroup schemes of
`Spec A` if and only if `J ≤ I`. -/
theorem ofHopfIdeal_le_ofHopfIdeal_iff (I J : Ideal A) [I.IsHopfIdeal R] [J.IsHopfIdeal R] :
    ofHopfIdeal R A I ≤ ofHopfIdeal R A J ↔ J ≤ I := by
  rw [le_ofHopfIdeal_iff]
  refine forall₂_congr fun a _ => ?_
  rw [sectionsHom, affineLeft_incl_ofHopfIdeal]
  exact (sectionsPullback_map_eq_zero_iff (CommRingCat.ofHom (Ideal.Quotient.mk I)) a).trans
    (Ideal.Quotient.eq_zero_iff_mem (I := I))

/-- A `T`-point `g` of `Spec A` lies in `Spec (A / J)(T)` if and only if every `a ∈ J` pulls back
to the zero function along `g`. -/
lemma mem_ofHopfIdeal_pointsSubgroup_iff (J : Ideal A) [J.IsHopfIdeal R] (T : Over (Spec ↧R))
    (g : Points ((Spec ↧A).asOver (Spec ↧R)) T) :
    g ∈ (ofHopfIdeal R A J).pointsSubgroup T ↔
      ∀ a ∈ J, sectionsPullback (affineLeft g) a = 0 :=
  (exists_factor_over_iff J T g).trans
    (exists_factor_iff_sectionsPullback (A := ↧A) J (affineLeft g))

/-- A rational point `g` of `Spec A` over `Spec R` lies in the closed subgroup scheme
`Spec (A / I)` if and only if the corresponding ring homomorphism `A → R` kills `I`. -/
lemma mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff (I : Ideal A) [I.IsHopfIdeal R]
    (g : Points ((Spec ↧A).asOver (Spec ↧R)) (baseSpec R)) :
    g ∈ (ofHopfIdeal R A I).pointsSubgroup (baseSpec R) ↔
      ∀ a ∈ I, (Spec.preimage (affineLeft g)).hom a = 0 := by
  rw [mem_ofHopfIdeal_pointsSubgroup_iff]
  refine forall₂_congr fun a _ => ?_
  have h := sectionsPullback_map_eq_zero_iff (Spec.preimage (affineLeft g)) a
  have e : Spec.map (Spec.preimage (affineLeft g)) = affineLeft g := Spec.map_preimage _
  rw [e] at h
  exact h

end Affine

section RationalPoints

/-- Let `X` be a reduced scheme, locally of finite type over an algebraically closed field `k`
via `s`, and `u : X ⟶ Spec A` a morphism over `Spec k`.  If `a ∈ A` has value zero at every
`k`-point of `X`, then the global function `u^* a` on `X` is zero. -/
lemma sectionsPullback_eq_zero_of_forall_points {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} [IsReduced X] (s : X ⟶ Spec ↧k) [LocallyOfFiniteType s]
    {A : Type u} [CommRing A] [Algebra k A] (u : X ⟶ Spec ↧A)
    (hu : u ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) = s) (a : A)
    (h : ∀ p : Spec ↧k ⟶ X, p ≫ s = 𝟙 _ → (Spec.preimage (p ≫ u)).hom a = 0) :
    sectionsPullback (A := ↧A) u a = 0 := by
  let α : CommRingCat.of (Polynomial k) ⟶ ↧A :=
    CommRingCat.ofHom (Polynomial.aeval a : Polynomial k →ₐ[k] A).toRingHom
  let β : CommRingCat.of (Polynomial k) ⟶ ↧k :=
    CommRingCat.ofHom (Polynomial.aeval (0 : k) : Polynomial k →ₐ[k] k).toRingHom
  let i : Spec (CommRingCat.of (Polynomial k)) ⟶ Spec ↧k :=
    Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))
  have hα : CommRingCat.ofHom (algebraMap k (Polynomial k)) ≫ α =
      CommRingCat.ofHom (algebraMap k A) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    exact (Polynomial.aeval a : Polynomial k →ₐ[k] A).commutes c
  have hβ : CommRingCat.ofHom (algebraMap k (Polynomial k)) ≫ β = 𝟙 _ := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    exact (Polynomial.aeval (0 : k) : Polynomial k →ₐ[k] k).commutes c
  have hf : (u ≫ Spec.map α) ≫ i = s := by
    rw [Category.assoc, ← Spec.map_comp, hα, hu]
  have hg : (s ≫ Spec.map β) ≫ i = s := by
    rw [Category.assoc, ← Spec.map_comp, hβ, Spec.map_id, Category.comp_id]
  have hfg : u ≫ Spec.map α = s ≫ Spec.map β := by
    have : LocallyOfFiniteType i := by
      rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
      exact (RingHom.finiteType_algebraMap (A := k) (B := Polynomial k)).mpr inferInstance
    have : IsSeparated i := inferInstance
    have : LocallyOfFiniteType ((u ≫ Spec.map α) ≫ i) := by rw [hf]; infer_instance
    refine ext_of_apply_eq i Set.univ isClosed_univ.isLocallyClosed dense_univ ?_ (hf.trans hg.symm)
    intro x _ hx
    let p : Spec ↧k ⟶ X := pointOfClosedPoint s x hx
    have hps : p ≫ s = 𝟙 _ := pointOfClosedPoint_comp s x hx
    let pt : Spec ↧k := IsLocalRing.closedPoint k
    have hpx : p pt = x := pointOfClosedPoint_apply s x hx _
    set ψ : ↧A ⟶ ↧k := Spec.preimage (p ≫ u) with hψdef
    have hψ : Spec.map ψ = p ≫ u := Spec.map_preimage _
    have hψk : CommRingCat.ofHom (algebraMap k A) ≫ ψ = 𝟙 _ := by
      apply Spec.map_injective
      rw [Spec.map_comp, hψ, Category.assoc, hu, hps, Spec.map_id]
    have hαψ : α ≫ ψ = β := by
      apply CommRingCat.hom_ext
      apply Polynomial.ringHom_ext
      · intro c
        change ψ.hom (Polynomial.aeval a (Polynomial.C c)) =
          Polynomial.aeval (0 : k) (Polynomial.C c)
        rw [Polynomial.aeval_C, Polynomial.aeval_C]
        exact congrArg (fun φ => φ.hom c) hψk
      · simp only [CommRingCat.hom_comp, RingHom.comp_apply]
        change ψ.hom (Polynomial.aeval a Polynomial.X) = Polynomial.aeval (0 : k) Polynomial.X
        rw [Polynomial.aeval_X, Polynomial.aeval_X]
        exact h p hps
    have hpf : p ≫ (u ≫ Spec.map α) = p ≫ (s ≫ Spec.map β) := by
      rw [← Category.assoc, ← Category.assoc, hps, Category.id_comp, ← hψ, ← Spec.map_comp, hαψ]
    have : (p ≫ (u ≫ Spec.map α)) pt = (p ≫ (s ≫ Spec.map β)) pt := by rw [hpf]
    simp only [Scheme.Hom.comp_apply, hpx] at this ⊢
    exact this
  have h2 := congrArg (fun q => sectionsPullback q) hfg
  simp only [sectionsPullback_comp_map] at h2
  have h3 := congrArg (fun φ => φ.hom (Polynomial.X : Polynomial k)) h2
  change (sectionsPullback u).hom (Polynomial.aeval a Polynomial.X) =
    (sectionsPullback s).hom (Polynomial.aeval (0 : k) Polynomial.X) at h3
  rw [Polynomial.aeval_X, Polynomial.aeval_X, map_zero] at h3
  exact h3

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

/-- **Rational points detect containment.**  Let `k` be an algebraically closed field, `A` a
commutative Hopf algebra over `k`, `J` a Hopf ideal of `A`, and `H` a closed subgroup scheme of
`Spec A` whose underlying scheme is reduced and locally of finite type over `k`.  Then `H` is
contained in `Spec (A / J)` if and only if every `k`-point of `H` lies in `Spec (A / J)`. -/
theorem le_ofHopfIdeal_iff_pointsSubgroup_le [IsAlgClosed k]
    (H : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k)))
    [IsReduced H.carrier.left] [LocallyOfFiniteType H.carrier.hom]
    (J : Ideal A) [J.IsHopfIdeal k] :
    H ≤ ofHopfIdeal k A J ↔
      H.pointsSubgroup (baseSpec k) ≤ (ofHopfIdeal k A J).pointsSubgroup (baseSpec k) := by
  refine ⟨fun h => pointsSubgroup_mono h _, fun h => ?_⟩
  rw [le_ofHopfIdeal_iff]
  intro a ha
  refine sectionsPullback_eq_zero_of_forall_points (A := A) H.carrier.hom (affineLeft H.incl)
    (Over.w H.incl) a ?_
  intro p hp
  have hq : p ≫ H.carrier.hom = (baseSpec k).hom := by
    rw [hp]
    exact (Spec.map_id _).symm
  let q : baseSpec k ⟶ H.carrier := Over.homMk p hq
  have hmem : q ≫ H.incl ∈ H.pointsSubgroup (baseSpec k) := ⟨q, rfl⟩
  have := (mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff J (q ≫ H.incl)).mp (h hmem) a ha
  exact this

/-- If `A` is a finitely generated `k`-algebra, so is every quotient `A / I`, hence
`Spec (A / I) ⟶ Spec k` is locally of finite type. -/
instance locallyOfFiniteType_ofHopfIdeal_carrier_hom [Algebra.FiniteType k A] (I : Ideal A)
    [I.IsHopfIdeal k] : LocallyOfFiniteType (ofHopfIdeal k A I).carrier.hom := by
  change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k (A ⧸ I))))
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact (RingHom.finiteType_algebraMap (A := k) (B := A ⧸ I)).mpr inferInstance

/-- **Mutual containment of quotient subgroup schemes is detected on rational points.**  Let `k`
be an algebraically closed field, `A` a commutative Hopf algebra over `k`, and `I`, `J` Hopf
ideals of `A`, such that `Spec (A / I)` is reduced and locally of finite type over `k` (the latter
is automatic when `A` is finitely generated).  Then `Spec (A / I) ≤ Spec (A / J)` if and only if
`Spec (A / I)(k) ≤ Spec (A / J)(k)` inside `(Spec A)(k)`.  No hypothesis on `J` is needed. -/
theorem ofHopfIdeal_le_ofHopfIdeal_iff_pointsSubgroup_le [IsAlgClosed k] (I J : Ideal A)
    [I.IsHopfIdeal k] [J.IsHopfIdeal k] [IsReduced (ofHopfIdeal k A I).carrier.left]
    [LocallyOfFiniteType (ofHopfIdeal k A I).carrier.hom] :
    ofHopfIdeal k A I ≤ ofHopfIdeal k A J ↔
      (ofHopfIdeal k A I).pointsSubgroup (baseSpec k) ≤
        (ofHopfIdeal k A J).pointsSubgroup (baseSpec k) :=
  le_ofHopfIdeal_iff_pointsSubgroup_le _ J

/-- Under the hypotheses of `ofHopfIdeal_le_ofHopfIdeal_iff_pointsSubgroup_le`, the inclusion of
groups of `k`-points `Spec (A / I)(k) ≤ Spec (A / J)(k)` is equivalent to `J ≤ I`. -/
theorem pointsSubgroup_ofHopfIdeal_le_iff [IsAlgClosed k] (I J : Ideal A)
    [I.IsHopfIdeal k] [J.IsHopfIdeal k] [IsReduced (ofHopfIdeal k A I).carrier.left]
    [LocallyOfFiniteType (ofHopfIdeal k A I).carrier.hom] :
    (ofHopfIdeal k A I).pointsSubgroup (baseSpec k) ≤
        (ofHopfIdeal k A J).pointsSubgroup (baseSpec k) ↔ J ≤ I :=
  (ofHopfIdeal_le_ofHopfIdeal_iff_pointsSubgroup_le I J).symm.trans
    (ofHopfIdeal_le_ofHopfIdeal_iff I J)

end RationalPoints

end ClosedSubgroupScheme

end GroupScheme

end AlgebraicGeometry
