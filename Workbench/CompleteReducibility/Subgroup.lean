/-
Copyright (c) 2026 Alastair Litterick, Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Workbench.CompleteReducibility.BaseChange
import Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits
import Mathlib.RingTheory.HopfAlgebra.Quotient

/-!
# Closed subgroup schemes, kernels, intersections, and centralisers

This file develops the theory of closed subgroup schemes of a group scheme `G` over an arbitrary
base scheme `S`, including:
* `ClosedSubgroupScheme G`: closed subgroup schemes and their functor of points,
* `ClosedSubgroupScheme.ofHopfIdeal`: affine closed subgroup schemes from Hopf ideals `A ⧸ I`,
* `ClosedSubgroupScheme.ker`: the kernel of a group scheme homomorphism (with universal property
  on `T`-points),
* `ClosedSubgroupScheme.inter`: scheme-theoretic intersection of closed subgroup schemes,
* `ClosedSubgroupScheme.centralizerPt` and `ClosedSubgroupScheme.centralizerTuple`: scheme-theoretic
  centralisers of rational points and finite tuples of rational points,
* `ClosedSubgroupScheme.IsNormal`: normal closed subgroup schemes, stability under base change,
  and normality of kernels.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GrpObj
open scoped CategoryTheory.MonObj

namespace AlgebraicGeometry

namespace GroupScheme

universe u

section ClosedSubgroup

variable {S : Scheme.{u}}

/-- A closed subgroup scheme of a group scheme `G` over `S` consists of a group scheme `carrier`
over `S` together with a group scheme homomorphism `incl : carrier ⟶ G` whose underlying morphism
of schemes is a closed immersion. -/
structure ClosedSubgroupScheme (G : Over S) [GrpObj G] where
  carrier : Over S
  [grp : GrpObj carrier]
  incl : carrier ⟶ G
  [isMonHom : IsMonHom incl]
  [isClosedImmersion : IsClosedImmersion incl.left]

attribute [instance] ClosedSubgroupScheme.grp ClosedSubgroupScheme.isMonHom
  ClosedSubgroupScheme.isClosedImmersion

namespace ClosedSubgroupScheme

variable {G : Over S} [GrpObj G]

/-- The induced group homomorphism on `T`-points `H(T) →* G(T)`. -/
noncomputable def pointsHom (H : ClosedSubgroupScheme G) (T : Over S) :
    Points H.carrier T →* Points G T :=
  homPoints H.incl T

/-- Since `H.incl` is a closed immersion (hence a monomorphism), `H(T) →* G(T)` is injective. -/
lemma pointsHom_injective (H : ClosedSubgroupScheme G) (T : Over S) :
    Function.Injective (H.pointsHom T) := by
  intro x y h
  ext1
  have : Mono H.incl.left := inferInstance
  exact (cancel_mono H.incl.left).mp (congrArg CommaMorphism.left h)

/-- The image of `H(T)` inside `G(T)` as a `Subgroup (Points G T)`. -/
noncomputable def pointsSubgroup (H : ClosedSubgroupScheme G) (T : Over S) :
    Subgroup (Points G T) :=
  (H.pointsHom T).range

lemma mem_pointsSubgroup_iff (H : ClosedSubgroupScheme G) (T : Over S) (g : Points G T) :
    g ∈ H.pointsSubgroup T ↔ ∃ h : Points H.carrier T, h ≫ H.incl = g :=
  Iff.rfl

/-- Base change of a closed subgroup scheme `H ≤ G` along any morphism `f : S' ⟶ S`. -/
noncomputable def baseChange {S' : Scheme.{u}} (f : S' ⟶ S) (H : ClosedSubgroupScheme G) :
    ClosedSubgroupScheme (GroupScheme.baseChange f G) where
  carrier := GroupScheme.baseChange f H.carrier
  incl := GroupScheme.baseChangeHom f H.incl

/-- Normality of a closed subgroup scheme `H ≤ G`: for every `S`-scheme `T`, the subgroup
`H(T) ≤ G(T)` is normal. -/
class IsNormal (H : ClosedSubgroupScheme G) : Prop where
  normal_points : ∀ T : Over S, (H.pointsSubgroup T).Normal

attribute [instance] IsNormal.normal_points

/-- Normality of a closed subgroup scheme is preserved under arbitrary base change. -/
instance isNormal_baseChange {S' : Scheme.{u}} (f : S' ⟶ S) (H : ClosedSubgroupScheme G)
    [H.IsNormal] : (H.baseChange f).IsNormal where
  normal_points T := by
    constructor
    rintro _ ⟨h, rfl⟩ g
    have hnorm : (H.pointsSubgroup ((Over.map f).obj T)).Normal := inferInstance
    have hmem : (baseChangePointsEquiv f G T g) *
        (baseChangePointsEquiv f G T (h ≫ (H.baseChange f).incl)) *
        (baseChangePointsEquiv f G T g)⁻¹ ∈ H.pointsSubgroup ((Over.map f).obj T) := by
      apply hnorm.conj_mem
      refine ⟨baseChangePointsEquiv f H.carrier T h, ?_⟩
      ext1
      dsimp only [baseChange, GroupScheme.baseChange] at h
      change (h.left ≫ pullback.fst H.carrier.hom f) ≫ H.incl.left =
        (h.left ≫ (baseChangeHom f H.incl).left) ≫ pullback.fst G.hom f
      simp only [baseChangeHom, Over.pullback, Over.homMk_left, Category.assoc, pullback.lift_fst]
    obtain ⟨k, hk⟩ := hmem
    refine ⟨(baseChangePointsEquiv f H.carrier T).symm k, ?_⟩
    apply (baseChangePointsEquiv f G T).injective
    rw [map_mul, map_mul, map_inv]
    have hcomp : baseChangePointsEquiv f G T
        ((baseChangePointsEquiv f H.carrier T).symm k ≫ (H.baseChange f).incl) = k ≫ H.incl := by
      ext1
      simp [baseChangePointsEquiv, baseChangeFst, baseChange, baseChangeHom, Over.pullback]
    exact hcomp.trans hk

end ClosedSubgroupScheme

end ClosedSubgroup

section AffineSubgroup

variable (R A : Type u) [CommRing R] [CommRing A] [HopfAlgebra R A]

/-- Every Hopf ideal `I` of a commutative `R`-Hopf algebra `A` defines a closed subgroup scheme
`Spec (A ⧸ I) ⟶ Spec A` over `Spec R`. -/
noncomputable def ClosedSubgroupScheme.ofHopfIdeal (I : Ideal A) [I.IsHopfIdeal R] :
    ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧R)) where
  carrier := (Spec ↧(A ⧸ I)).asOver (Spec ↧R)
  incl := (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mkₐ R I).toRingHom)).asOver (Spec ↧R)
  isMonHom := by
    let φ : CommHopfAlgCat.of R A ⟶ CommHopfAlgCat.of R (A ⧸ I) :=
      CommHopfAlgCat.ofHom (Bialgebra.Quotient.mkBialgHom I)
    have hhom : ((Grp.forget (Over (Spec ↧R))).map ((hopfSpec ↧R).map φ.op)) =
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mkₐ R I).toRingHom)).asOver (Spec ↧R) := by
      ext1; rfl
    rw [← hhom]
    exact (((hopfSpec ↧R).map φ.op).hom).isMonHom_hom
  isClosedImmersion :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

end AffineSubgroup

section LimitsAndKernels

variable {S : Scheme.{u}}

/-- The kernel of a homomorphism of group schemes `φ : G ⟶ G'` over `S`, constructed as the
pullback of `η[G'] : 𝟙_ (Over S) ⟶ G'` along `φ` in `Grp (Over S)`. -/
noncomputable def ClosedSubgroupScheme.ker {G G' : Over S} [GrpObj G] [GrpObj G']
    (φ : G ⟶ G') [IsMonHom φ] [IsClosedImmersion η[G'].left] :
    ClosedSubgroupScheme G :=
  let f₁ : Grp.mk G ⟶ Grp.mk G' := Grp.homMk φ
  let f₂ : Grp.mk (𝟙_ (Over S)) ⟶ Grp.mk G' := Grp.homMk η[G']
  let P : Grp (Over S) := Limits.pullback f₁ f₂
  let ιP : P.X ⟶ G := (Limits.pullback.fst f₁ f₂).hom.hom
  let hpb : IsPullback ιP.left (Limits.pullback.snd f₁ f₂).hom.hom.left φ.left η[G'].left :=
    (IsPullback.of_hasPullback f₁ f₂).map (Grp.forget (Over S) ⋙ Over.forget S)
  { carrier := P.X
    grp := P.grp
    incl := ιP
    isMonHom := inferInstance
    isClosedImmersion := MorphismProperty.of_isPullback hpb.flip ‹IsClosedImmersion η[G'].left› }

/-- Universal property of the kernel on `T`-points: `g ∈ (ker φ)(T)` if and only if `φ_T(g) = 1`. -/
lemma ClosedSubgroupScheme.mem_ker_pointsSubgroup_iff {G G' : Over S} [GrpObj G] [GrpObj G']
    (φ : G ⟶ G') [IsMonHom φ] [IsClosedImmersion η[G'].left]
    (T : Over S) (g : Points G T) :
    g ∈ (ClosedSubgroupScheme.ker φ).pointsSubgroup T ↔ homPoints φ T g = 1 := by
  let f₁ : Grp.mk G ⟶ Grp.mk G' := Grp.homMk φ
  let f₂ : Grp.mk (𝟙_ (Over S)) ⟶ Grp.mk G' := Grp.homMk η[G']
  have hpb : IsPullback (Limits.pullback.fst f₁ f₂).hom.hom
      (Limits.pullback.snd f₁ f₂).hom.hom φ η[G'] :=
    (IsPullback.of_hasPullback f₁ f₂).map (Grp.forget (Over S))
  constructor
  · rintro ⟨h, rfl⟩
    dsimp only [ClosedSubgroupScheme.ker] at h
    change (h ≫ (Limits.pullback.fst f₁ f₂).hom.hom) ≫ φ = 1
    rw [Category.assoc, hpb.w, ← Category.assoc]
    have ht : h ≫ (Limits.pullback.snd f₁ f₂).hom.hom = toUnit T := toUnit_unique _ _
    rw [ht]
    rfl
  · intro hg
    have hg' : g ≫ φ = toUnit T ≫ η[G'] := hg
    refine ⟨hpb.lift g (toUnit T) hg', ?_⟩
    exact hpb.lift_fst g (toUnit T) hg'

/-- The kernel of any group scheme homomorphism is a normal closed subgroup scheme. -/
instance ClosedSubgroupScheme.isNormal_ker {G G' : Over S} [GrpObj G] [GrpObj G']
    (φ : G ⟶ G') [IsMonHom φ] [IsClosedImmersion η[G'].left] :
    (ClosedSubgroupScheme.ker φ).IsNormal where
  normal_points T := by
    constructor
    intro g hg x
    rw [mem_ker_pointsSubgroup_iff] at hg ⊢
    simp [map_mul, map_inv, hg]

/-- Scheme-theoretic intersection `H₁ ∩ H₂` of two closed subgroup schemes of `G`. -/
noncomputable def ClosedSubgroupScheme.inter {G : Over S} [GrpObj G]
    (H₁ H₂ : ClosedSubgroupScheme G) : ClosedSubgroupScheme G :=
  let f₁ : Grp.mk H₁.carrier ⟶ Grp.mk G := Grp.homMk H₁.incl
  let f₂ : Grp.mk H₂.carrier ⟶ Grp.mk G := Grp.homMk H₂.incl
  let P : Grp (Over S) := Limits.pullback f₁ f₂
  let p₁ : P.X ⟶ H₁.carrier := (Limits.pullback.fst f₁ f₂).hom.hom
  let hpb : IsPullback p₁.left (Limits.pullback.snd f₁ f₂).hom.hom.left
      H₁.incl.left H₂.incl.left :=
    (IsPullback.of_hasPullback f₁ f₂).map (Grp.forget (Over S) ⋙ Over.forget S)
  have : IsClosedImmersion p₁.left :=
    MorphismProperty.of_isPullback hpb.flip H₂.isClosedImmersion
  have : IsMonHom p₁ := inferInstance
  { carrier := P.X
    grp := P.grp
    incl := p₁ ≫ H₁.incl
    isMonHom := inferInstance
    isClosedImmersion := by
      rw [Over.comp_left]
      infer_instance }

/-- On `T`-points, the scheme-theoretic intersection is the intersection of subgroups
`(H₁ ∩ H₂)(T) = H₁(T) ⊓ H₂(T)`. -/
lemma ClosedSubgroupScheme.inter_pointsSubgroup {G : Over S} [GrpObj G]
    (H₁ H₂ : ClosedSubgroupScheme G) (T : Over S) :
    (H₁.inter H₂).pointsSubgroup T = H₁.pointsSubgroup T ⊓ H₂.pointsSubgroup T := by
  let f₁ : Grp.mk H₁.carrier ⟶ Grp.mk G := Grp.homMk H₁.incl
  let f₂ : Grp.mk H₂.carrier ⟶ Grp.mk G := Grp.homMk H₂.incl
  have hpb : IsPullback (Limits.pullback.fst f₁ f₂).hom.hom (Limits.pullback.snd f₁ f₂).hom.hom
      H₁.incl H₂.incl :=
    (IsPullback.of_hasPullback f₁ f₂).map (Grp.forget (Over S))
  ext g
  constructor
  · rintro ⟨h, rfl⟩
    dsimp only [ClosedSubgroupScheme.inter] at h
    refine ⟨⟨h ≫ (Limits.pullback.fst f₁ f₂).hom.hom, ?_⟩,
      ⟨h ≫ (Limits.pullback.snd f₁ f₂).hom.hom, ?_⟩⟩
    · change (h ≫ (Limits.pullback.fst f₁ f₂).hom.hom) ≫ H₁.incl =
        h ≫ (Limits.pullback.fst f₁ f₂).hom.hom ≫ H₁.incl
      rw [Category.assoc]
    · change (h ≫ (Limits.pullback.snd f₁ f₂).hom.hom) ≫ H₂.incl =
        h ≫ (Limits.pullback.fst f₁ f₂).hom.hom ≫ H₁.incl
      rw [Category.assoc, ← hpb.w]
  · rintro ⟨⟨h₁, rfl⟩, ⟨h₂, hh₂⟩⟩
    have hh₂' : h₁ ≫ H₁.incl = h₂ ≫ H₂.incl := hh₂.symm
    refine ⟨hpb.lift h₁ h₂ hh₂', ?_⟩
    change hpb.lift h₁ h₂ hh₂' ≫ (Limits.pullback.fst f₁ f₂).hom.hom ≫ H₁.incl = h₁ ≫ H₁.incl
    rw [← Category.assoc, hpb.lift_fst]

/-- The intersection of two normal closed subgroup schemes is normal. -/
instance ClosedSubgroupScheme.isNormal_inter {G : Over S} [GrpObj G]
    (H₁ H₂ : ClosedSubgroupScheme G) [H₁.IsNormal] [H₂.IsNormal] :
    (H₁.inter H₂).IsNormal where
  normal_points T := by
    rw [inter_pointsSubgroup]
    infer_instance

/-- The whole group scheme `G` as a closed subgroup scheme of itself. -/
noncomputable def ClosedSubgroupScheme.top (G : Over S) [GrpObj G] : ClosedSubgroupScheme G where
  carrier := G
  incl := 𝟙 G

@[simp]
lemma ClosedSubgroupScheme.top_pointsSubgroup (G : Over S) [GrpObj G] (T : Over S) :
    (ClosedSubgroupScheme.top G).pointsSubgroup T = ⊤ := by
  ext g
  exact ⟨fun _ => trivial, fun _ => ⟨g, Category.comp_id g⟩⟩

end LimitsAndKernels

section Centralizers

variable {S : Scheme.{u}}

/-- Conjugation by a rational point `x : kPoints G` as a morphism `G ⟶ G`: `g ↦ x * g * x⁻¹`. -/
noncomputable def conjBy {G : Over S} [GrpObj G] (x : kPoints G) : G ⟶ G :=
  lift (toUnit G ≫ x) (𝟙 G) ≫ GrpObj.conj G

@[reassoc (attr := simp)]
lemma comp_conjBy {T G : Over S} [GrpObj G] (x : kPoints G) (g : Points G T) :
    g ≫ conjBy x = (toUnit T ≫ x) * g * (toUnit T ≫ x)⁻¹ := by
  dsimp [conjBy]
  rw [← Category.assoc, comp_lift, Category.comp_id, ← Category.assoc,
    toUnit_unique (g ≫ toUnit G) (toUnit T), GrpObj.lift_conj_eq_mul_mul_inv]

/-- Conjugation by a rational point `x : kPoints G` is a group scheme endomorphism. -/
instance isMonHom_conjBy {G : Over S} [GrpObj G] (x : kPoints G) : IsMonHom (conjBy x) where
  one_hom := by
    have h : η[G] ≫ conjBy x = (toUnit (𝟙_ (Over S)) ≫ x) * η[G] * (toUnit (𝟙_ (Over S)) ≫ x)⁻¹ :=
      comp_conjBy x η[G]
    rw [h]
    change (toUnit _ ≫ x) * 1 * (toUnit _ ≫ x)⁻¹ = 1
    simp
  mul_hom := by
    have h1 : μ[G] ≫ conjBy x =
        (toUnit (G ⊗ G) ≫ x) * μ[G] * (toUnit (G ⊗ G) ≫ x)⁻¹ :=
      comp_conjBy x μ[G]
    rw [h1]
    have h2 : (conjBy x ⊗ₘ conjBy x) ≫ μ[G] =
        (fst G G ≫ conjBy x) * (snd G G ≫ conjBy x) := by
      change (conjBy x ⊗ₘ conjBy x) ≫ μ[G] = lift (fst G G ≫ conjBy x) (snd G G ≫ conjBy x) ≫ μ[G]
      congr 1
    rw [h2, comp_conjBy, comp_conjBy]
    have hμ : μ[G] = fst G G * snd G G := by
      change μ[G] = lift (fst G G) (snd G G) ≫ μ[G]
      rw [lift_fst_snd, Category.id_comp]
    rw [hμ]
    group

/-- Helper: the equalizer of two morphisms `f g : X ⟶ Y` in `Over S` is a closed immersion when
`Y` is separated over `S`. -/
lemma isClosedImmersion_equalizer_ι_over {X Y : Over S} (f g : X ⟶ Y) [IsSeparated Y.hom] :
    IsClosedImmersion (Limits.equalizer.ι f g).left := by
  have hw : (Limits.equalizer.ι f g).left ≫ (lift f g).left =
      ((Limits.equalizer.ι f g).left ≫ f.left) ≫ pullback.diagonal Y.hom := by
    ext
    · simp
    · have hcond := congrArg CommaMorphism.left (Limits.equalizer.condition f g)
      simpa using hcond.symm
  have hpb : IsPullback (Limits.equalizer.ι f g).left ((Limits.equalizer.ι f g).left ≫ f.left)
      (lift f g).left (pullback.diagonal Y.hom) := by
    refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s => by
        let T : Over S := Over.mk (s.fst ≫ X.hom)
        let s' : T ⟶ X := Over.homMk s.fst rfl
        have hfg : s' ≫ f = s' ≫ g := by
          ext1
          have h1 := congrArg (· ≫ pullback.fst Y.hom Y.hom) s.condition
          have h2 := congrArg (· ≫ pullback.snd Y.hom Y.hom) s.condition
          simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id,
            Over.lift_left, pullback.lift_fst, pullback.lift_snd] at h1 h2
          exact h1.trans h2.symm
        exact (Limits.equalizer.lift s' hfg).left)
      (fun s => by
        let T : Over S := Over.mk (s.fst ≫ X.hom)
        let s' : T ⟶ X := Over.homMk s.fst rfl
        have hfg : s' ≫ f = s' ≫ g := by
          ext1
          have h1 := congrArg (· ≫ pullback.fst Y.hom Y.hom) s.condition
          have h2 := congrArg (· ≫ pullback.snd Y.hom Y.hom) s.condition
          simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id,
            Over.lift_left, pullback.lift_fst, pullback.lift_snd] at h1 h2
          exact h1.trans h2.symm
        exact congrArg CommaMorphism.left (Limits.equalizer.lift_ι s' hfg))
      (fun s => by
        let T : Over S := Over.mk (s.fst ≫ X.hom)
        let s' : T ⟶ X := Over.homMk s.fst rfl
        have hfg : s' ≫ f = s' ≫ g := by
          ext1
          have h1 := congrArg (· ≫ pullback.fst Y.hom Y.hom) s.condition
          have h2 := congrArg (· ≫ pullback.snd Y.hom Y.hom) s.condition
          simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id,
            Over.lift_left, pullback.lift_fst, pullback.lift_snd] at h1 h2
          exact h1.trans h2.symm
        have h1 := congrArg (· ≫ pullback.fst Y.hom Y.hom) s.condition
        simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id, Over.lift_left,
          pullback.lift_fst] at h1
        have h2 := congrArg CommaMorphism.left (Limits.equalizer.lift_ι s' hfg)
        rw [← Category.assoc]
        exact (congrArg (· ≫ f.left) h2).trans h1)
      (fun s m hm₁ _ => by
        have hmono : Mono (Limits.equalizer.ι f g).left :=
          (Over.forget S).map_mono (Limits.equalizer.ι f g)
        rw [← cancel_mono (Limits.equalizer.ι f g).left, hm₁]
        let T : Over S := Over.mk (s.fst ≫ X.hom)
        let s' : T ⟶ X := Over.homMk s.fst rfl
        have hfg : s' ≫ f = s' ≫ g := by
          ext1
          have h1 := congrArg (· ≫ pullback.fst Y.hom Y.hom) s.condition
          have h2 := congrArg (· ≫ pullback.snd Y.hom Y.hom) s.condition
          simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id,
            Over.lift_left, pullback.lift_fst, pullback.lift_snd] at h1 h2
          exact h1.trans h2.symm
        exact (congrArg CommaMorphism.left (Limits.equalizer.lift_ι s' hfg)).symm)⟩⟩
  exact MorphismProperty.of_isPullback hpb.flip (IsSeparated.isClosedImmersion_diagonal (f := Y.hom))

/-- The scheme-theoretic centraliser `C_G(x)` of a rational point `x : kPoints G` in a separated
group scheme `G` over `S`, constructed as the equalizer of `conjBy x` and `𝟙 G` in `Grp (Over S)`. -/
noncomputable def ClosedSubgroupScheme.centralizerPt {G : Over S} [GrpObj G] [IsSeparated G.hom]
    (x : kPoints G) : ClosedSubgroupScheme G :=
  let f₁ : Grp.mk G ⟶ Grp.mk G := Grp.homMk (conjBy x)
  let f₂ : Grp.mk G ⟶ Grp.mk G := Grp.homMk (𝟙 G)
  let E : Grp (Over S) := Limits.equalizer f₁ f₂
  let ιE : E.X ⟶ G := (Limits.equalizer.ι f₁ f₂).hom.hom
  let iso : E.X ≅ Limits.equalizer (conjBy x) (𝟙 G) :=
    Limits.PreservesEqualizer.iso (Grp.forget (Over S)) f₁ f₂
  have hι : ιE = iso.hom ≫ Limits.equalizer.ι (conjBy x) (𝟙 G) := by
    rw [Limits.PreservesEqualizer.iso_hom]
    exact (Limits.equalizerComparison_comp_π f₁ f₂ (Grp.forget (Over S))).symm
  { carrier := E.X
    grp := E.grp
    incl := ιE
    isMonHom := inferInstance
    isClosedImmersion := by
      rw [hι, Over.comp_left]
      have : IsClosedImmersion (Limits.equalizer.ι (conjBy x) (𝟙 G)).left :=
        isClosedImmersion_equalizer_ι_over (conjBy x) (𝟙 G)
      have : IsIso iso.hom.left := (Over.forget S).map_isIso iso.hom
      infer_instance }

/-- Functor-of-points characterization of `C_G(x)`: a `T`-point `g ∈ G(T)` lies in `C_G(x)(T)`
if and only if `g` commutes with `x` (pulled back to `T`). -/
lemma ClosedSubgroupScheme.mem_centralizerPt_pointsSubgroup_iff {G : Over S} [GrpObj G]
    [IsSeparated G.hom] (x : kPoints G) (T : Over S) (g : Points G T) :
    g ∈ (ClosedSubgroupScheme.centralizerPt x).pointsSubgroup T ↔
      (toUnit T ≫ x) * g = g * (toUnit T ≫ x) := by
  let f₁ : Grp.mk G ⟶ Grp.mk G := Grp.homMk (conjBy x)
  let f₂ : Grp.mk G ⟶ Grp.mk G := Grp.homMk (𝟙 G)
  let iso : (ClosedSubgroupScheme.centralizerPt x).carrier ≅ Limits.equalizer (conjBy x) (𝟙 G) :=
    Limits.PreservesEqualizer.iso (Grp.forget (Over S)) f₁ f₂
  have hι : (ClosedSubgroupScheme.centralizerPt x).incl =
      iso.hom ≫ Limits.equalizer.ι (conjBy x) (𝟙 G) := by
    rw [Limits.PreservesEqualizer.iso_hom]
    exact (Limits.equalizerComparison_comp_π f₁ f₂ (Grp.forget (Over S))).symm
  constructor
  · rintro ⟨h, rfl⟩
    have hcond : h ≫ (ClosedSubgroupScheme.centralizerPt x).incl ≫ conjBy x =
        h ≫ (ClosedSubgroupScheme.centralizerPt x).incl ≫ 𝟙 G := by
      rw [hι, Category.assoc, Category.assoc, Limits.equalizer.condition]
    change (h ≫ (ClosedSubgroupScheme.centralizerPt x).incl) ≫ conjBy x =
      (h ≫ (ClosedSubgroupScheme.centralizerPt x).incl) ≫ 𝟙 G at hcond
    rw [comp_conjBy, Category.comp_id] at hcond
    exact eq_mul_of_mul_inv_eq hcond
  · intro hcomm
    have hcond : g ≫ conjBy x = g ≫ 𝟙 G := by
      rw [comp_conjBy, Category.comp_id, hcomm, mul_inv_cancel_right]
    refine ⟨Limits.equalizer.lift g hcond ≫ iso.inv, ?_⟩
    change (Limits.equalizer.lift g hcond ≫ iso.inv) ≫ (ClosedSubgroupScheme.centralizerPt x).incl = g
    rw [hι, Category.assoc, Iso.inv_hom_id_assoc, Limits.equalizer.lift_ι]

/-- The scheme-theoretic centraliser `C_G(x₁, ..., x_n)` of a finite tuple of rational points
`xs : Fin n → kPoints G` in a separated group scheme `G` over `S`. -/
noncomputable def ClosedSubgroupScheme.centralizerTuple {G : Over S} [GrpObj G] [IsSeparated G.hom] :
    ∀ {n : ℕ}, (Fin n → kPoints G) → ClosedSubgroupScheme G
  | 0, _ => ClosedSubgroupScheme.top G
  | _ + 1, xs =>
    (ClosedSubgroupScheme.centralizerPt (xs 0)).inter
      (ClosedSubgroupScheme.centralizerTuple (fun i => xs i.succ))

/-- Functor-of-points characterization of `C_G(x₁, ..., x_n)`: a `T`-point `g ∈ G(T)` lies in
`C_G(x₁, ..., x_n)(T)` if and only if `g` commutes with every `x_i`. -/
lemma ClosedSubgroupScheme.mem_centralizerTuple_pointsSubgroup_iff {G : Over S} [GrpObj G]
    [IsSeparated G.hom] :
    ∀ {n : ℕ} (xs : Fin n → kPoints G) (T : Over S) (g : Points G T),
      g ∈ (ClosedSubgroupScheme.centralizerTuple xs).pointsSubgroup T ↔
        ∀ i : Fin n, (toUnit T ≫ xs i) * g = g * (toUnit T ≫ xs i)
  | 0, _, T, g => by
    simp [centralizerTuple]
  | n + 1, xs, T, g => by
    simp only [centralizerTuple, inter_pointsSubgroup, Subgroup.mem_inf,
      mem_centralizerPt_pointsSubgroup_iff,
      mem_centralizerTuple_pointsSubgroup_iff, Fin.forall_fin_succ]

end Centralizers

end GroupScheme

end AlgebraicGeometry
