/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Group.Smooth
import Mathlib.AlgebraicGeometry.Group.Abelian

/-!
# Algebraic groups and group schemes: foundational API

This file establishes the foundational definitions and results for algebraic groups and group
schemes following Mathlib's conventions (`Over S` with `GrpObj`).

## Notation
* `Spec[k] A`: the affine scheme `Spec A` over `Spec k`, i.e. `(Spec ↧A).asOver (Spec ↧k)`.

## Main definitions
* `AlgebraicGeometry.IsAlgebraicGroup`: a group scheme over a field `K` that is locally of finite
  type and quasi-compact.
* `AlgebraicGeometry.IsLinearAlgebraicGroup`: a group scheme over a base scheme `S` whose total
  space is affine and whose structure map is locally of finite type (i.e. `IsAffine G.left` and
  `LocallyOfFiniteType G.hom`). Over a field this is the usual notion (affine of finite type);
  over a general base it does not assert that `G.hom` is an affine morphism, nor smoothness.
* `AlgebraicGeometry.GroupScheme.Points`: the group `G(T) = (T ⟶ G)` of `T`-points of a group
  scheme `G` over `S`.
* `AlgebraicGeometry.GroupScheme.kPoints`: the group `G(S) = (𝟙_ (Over S) ⟶ G)` of `S`-rational
  points of `G`.
* `AlgebraicGeometry.GroupScheme.closedPointsGroup`: for a locally-of-finite-type group scheme
  over an algebraically closed field `K`, the induced group structure on `closedPoints G.left`.
* `AlgebraicGeometry.GroupScheme.kPointsMulEquivClosedPoints`: the canonical group isomorphism
  between `K`-points and closed points over an algebraically closed field `K`.

## Main results
* `AlgebraicGeometry.isPullback_diagonal_div`: for any group scheme `G` over `S`, the diagonal
  `Δ : G ⟶ G ×[S] G` is the pullback of the identity section `η : S ⟶ G` along the division
  morphism `(x, y) ↦ x * y⁻¹`.
* `AlgebraicGeometry.isSeparated_of_isClosedImmersion_one`: if the identity section `η[G]` is a
  closed immersion, then `G` is separated over `S`.
* `AlgebraicGeometry.isSeparated_of_grpObj`: every group scheme over a field `K` is separated.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GrpObj
open scoped CategoryTheory.MonObj

namespace AlgebraicGeometry

universe u

set_option quotPrecheck false in
/-- `Spec[k] A` is `Spec A` as a scheme over `Spec k`. -/
scoped notation:max "Spec[" k "] " A:max => (Spec ↧A).asOver (Spec ↧k)

section GeneralBase

variable {S : Scheme.{u}}

/-- A linear algebraic group scheme over a base scheme `S`: a group scheme `G` over `S` whose total
space `G.left` is affine and whose structure morphism is locally of finite type. (No smoothness or
reducedness is assumed.) -/
class IsLinearAlgebraicGroup (G : Over S) [GrpObj G] : Prop where
  isAffine : IsAffine G.left := by infer_instance
  locallyOfFiniteType : LocallyOfFiniteType G.hom := by infer_instance

attribute [instance] IsLinearAlgebraicGroup.isAffine IsLinearAlgebraicGroup.locallyOfFiniteType

/-- An algebraic group over a field `K` is a group scheme over `Spec K` that is of finite type
(i.e. locally of finite type and quasi-compact). -/
class IsAlgebraicGroup {K : Type u} [Field K] (G : Over (Spec (.of K))) [GrpObj G] : Prop where
  locallyOfFiniteType : LocallyOfFiniteType G.hom := by infer_instance
  quasiCompact : QuasiCompact G.hom := by infer_instance

attribute [instance] IsAlgebraicGroup.locallyOfFiniteType IsAlgebraicGroup.quasiCompact

instance {K : Type u} [Field K] (G : Over (Spec (.of K))) [GrpObj G] [IsLinearAlgebraicGroup G] :
    IsAlgebraicGroup G where
  locallyOfFiniteType := inferInstance
  quasiCompact := inferInstance

namespace GroupScheme

/-- The division morphism `(x, y) ↦ x * y⁻¹` of a group scheme `G` over `S`. -/
noncomputable def div (G : Over S) [GrpObj G] : G ⊗ G ⟶ G :=
  fst G G / snd G G

@[reassoc (attr := simp)]
lemma lift_div {T G : Over S} [GrpObj G] (f₁ f₂ : T ⟶ G) :
    lift f₁ f₂ ≫ div G = f₁ / f₂ := by
  simp [div, GrpObj.comp_div]

/-- The group of `T`-points of a group scheme `G` over `S`. -/
abbrev Points (G : Over S) (T : Over S) : Type u := T ⟶ G

/-- The group of `S`-rational points of a group scheme `G` over `S`. -/
abbrev kPoints (G : Over S) : Type u := 𝟙_ (Over S) ⟶ G

/-- Pullback of points along a morphism `f : T' ⟶ T` of `S`-schemes is a group homomorphism
`G(T) →* G(T')`. -/
noncomputable def mapPoints (G : Over S) [GrpObj G] {T T' : Over S} (f : T' ⟶ T) :
    Points G T →* Points G T' where
  toFun g := f ≫ g
  map_one' := by simp
  map_mul' g₁ g₂ := by simp [comp_mul]

@[simp]
lemma mapPoints_apply (G : Over S) [GrpObj G] {T T' : Over S} (f : T' ⟶ T) (g : Points G T) :
    mapPoints G f g = f ≫ g := rfl

/-- A homomorphism of group schemes `φ : G ⟶ H` induces a group homomorphism on `T`-points
`G(T) →* H(T)`. -/
noncomputable def homPoints {G H : Over S} [GrpObj G] [GrpObj H] (φ : G ⟶ H) [IsMonHom φ]
    (T : Over S) : Points G T →* Points H T where
  toFun g := g ≫ φ
  map_one' := by simp
  map_mul' g₁ g₂ := by simp [mul_comp]

@[simp]
lemma homPoints_apply {G H : Over S} [GrpObj G] [GrpObj H] (φ : G ⟶ H) [IsMonHom φ]
    (T : Over S) (g : Points G T) : homPoints φ T g = g ≫ φ := rfl

/-- An isomorphism of group schemes induces a group isomorphism on `T`-points. -/
noncomputable def isoPoints {G H : Over S} [GrpObj G] [GrpObj H] (e : G ≅ H) [IsMonHom e.hom]
    (T : Over S) : Points G T ≃* Points H T where
  toFun g := g ≫ e.hom
  invFun h := h ≫ e.inv
  left_inv g := by simp
  right_inv h := by simp
  map_mul' g₁ g₂ := by simp [mul_comp]

/-- For an affine group scheme `Spec A` over `Spec R` with `[HopfAlgebra R A]`, the `T`-points
(for an `R`-algebra `T`) are canonically isomorphic as a group to `WithConv (A →ₐ[R] T)`. -/
noncomputable def affinePointsEquiv {R A T : Type u} [CommRing R] [CommRing A] [CommRing T]
    [HopfAlgebra R A] [Algebra R T] :
    WithConv (A →ₐ[R] T) ≃*
      Points (Spec[R] A) (Spec[R] T) :=
  Spec.mapMulEquiv

/-- The `S`-rational points of a group scheme `G` over `S` form a group with identity `η[G]`. -/
lemma kPoints_one (G : Over S) [GrpObj G] : (1 : kPoints G) = η[G] := by
  change toUnit (𝟙_ (Over S)) ≫ η[G] = η[G]
  have : toUnit (𝟙_ (Over S)) = 𝟙 _ := toUnit_unique _ _
  rw [this, Category.id_comp]

end GroupScheme

section Separated

/-- For any group scheme `G` over `S`, the diagonal `Δ : G ⟶ G ×[S] G` is the pullback of the
identity section `η : S ⟶ G` along the division morphism `(x, y) ↦ x * y⁻¹`. -/
lemma isPullback_diagonal_div (G : Over S) [GrpObj G] :
    IsPullback (pullback.diagonal G.hom) G.hom (GroupScheme.div G).left η[G].left where
  w := by
    have h1 : lift (𝟙 G) (𝟙 G) ≫ GroupScheme.div G = toUnit G ≫ η[G] := by
      simp [GroupScheme.lift_div, Hom.one_def]
    have h2 := congrArg CommaMorphism.left h1
    have hdiag : (lift (𝟙 G) (𝟙 G)).left = pullback.diagonal G.hom := by
      ext <;> simp
    simpa only [Over.comp_left, hdiag, Over.toUnit_left] using h2
  isLimit' := ⟨PullbackCone.IsLimit.mk _
    (fun s => s.fst ≫ pullback.fst G.hom G.hom)
    (fun s => by
      have hs : s.fst ≫ (G ⊗ G).hom = s.snd := by
        have := congrArg (· ≫ G.hom) s.condition
        simpa only [Category.assoc, Over.w, Over.tensorUnit_hom, Category.comp_id] using this
      let T : Over S := Over.mk s.snd
      let p : T ⟶ G ⊗ G := Over.homMk s.fst hs
      have hp : p ≫ GroupScheme.div G = toUnit T ≫ η[G] := by
        ext1
        simpa [T, p, Over.toUnit_left] using s.condition
      let p₁ : T ⟶ G := p ≫ fst G G
      let p₂ : T ⟶ G := p ≫ snd G G
      have hp_eq : lift p₁ p₂ = p := by
        ext1
        · simp [p₁]
        · simp [p₂]
      have hdiv : p₁ / p₂ = 1 := by
        rw [← GroupScheme.lift_div, hp_eq, hp]
        rfl
      have h12 : p₁ = p₂ := div_eq_one.mp hdiv
      have h12' : s.fst ≫ pullback.fst G.hom G.hom = s.fst ≫ pullback.snd G.hom G.hom :=
        congrArg CommaMorphism.left h12
      ext
      · simp
      · simpa using h12')
    (fun s => by
      have hs : s.fst ≫ (G ⊗ G).hom = s.snd := by
        have := congrArg (· ≫ G.hom) s.condition
        simpa only [Category.assoc, Over.w, Over.tensorUnit_hom, Category.comp_id] using this
      calc s.fst ≫ pullback.fst G.hom G.hom ≫ G.hom
          = s.fst ≫ (G ⊗ G).hom := rfl
        _ = s.snd := hs)
    (fun s m hm₁ _ => by
      have := congrArg (· ≫ pullback.fst G.hom G.hom) hm₁
      simpa using this)⟩

/-- If the identity section `η[G]` of a group scheme `G` over `S` is a closed immersion, then `G`
is separated over `S`. -/
lemma isSeparated_of_isClosedImmersion_one (G : Over S) [GrpObj G]
    [IsClosedImmersion η[G].left] : IsSeparated G.hom := by
  refine ⟨?_⟩
  exact MorphismProperty.of_isPullback (isPullback_diagonal_div G).flip
    ‹IsClosedImmersion η[G].left›

/-- Every group scheme over a field `K` is separated. -/
instance isSeparated_of_grpObj {K : Type u} [Field K] (G : Over (Spec (.of K))) [GrpObj G] :
    IsSeparated G.hom :=
  isSeparated_of_isClosedImmersion_one G

end Separated

end GeneralBase

section Field

variable {K : Type u} [Field K]

/-- Every geometrically reduced group scheme locally of finite type over a field is smooth. -/
lemma isSmooth_of_grpObj (G : Over (Spec (.of K))) [GrpObj G] [LocallyOfFiniteType G.hom]
    [GeometricallyReduced G.hom] : Smooth G.hom := by
  let _ : GrpObj (Over.mk G.hom) := GrpObj.ofIso (Over.isoMk (Iso.refl G.left))
  exact smooth_of_grpObj G.hom

/-- Over an algebraically closed field `K`, a locally-of-finite-type group scheme `G` has a
canonical equivalence between its `K`-points `𝟙_ (Over (Spec K)) ⟶ G` and its closed points. -/
noncomputable def GroupScheme.kPointsEquivClosedPoints [IsAlgClosed K]
    (G : Over (Spec (.of K))) [LocallyOfFiniteType G.hom] :
    kPoints G ≃ closedPoints G.left :=
  { toFun := fun p => pointEquivClosedPoint G.hom ⟨p.left, by simp⟩
    invFun := fun x => Over.homMk ((pointEquivClosedPoint G.hom).symm x).val
      (by simpa using ((pointEquivClosedPoint G.hom).symm x).property)
    left_inv := fun p => by
      ext1
      exact congrArg Subtype.val ((pointEquivClosedPoint G.hom).left_inv ⟨p.left, by simp⟩)
    right_inv := fun x => by
      exact (pointEquivClosedPoint G.hom).right_inv x }

/-- Over an algebraically closed field `K`, the closed points of a locally-of-finite-type group
scheme carry a canonical group structure transported from `K`-points. -/
@[instance_reducible]
noncomputable def GroupScheme.closedPointsGroup [IsAlgClosed K]
    (G : Over (Spec (.of K))) [GrpObj G] [LocallyOfFiniteType G.hom] :
    Group (closedPoints G.left) :=
  (kPointsEquivClosedPoints G).symm.group

/-- The canonical group isomorphism between `K`-points and closed points of a locally-of-finite-type
group scheme over an algebraically closed field `K`. -/
noncomputable def GroupScheme.kPointsMulEquivClosedPoints [IsAlgClosed K]
    (G : Over (Spec (.of K))) [GrpObj G] [LocallyOfFiniteType G.hom] :
    letI := closedPointsGroup G
    kPoints G ≃* closedPoints G.left :=
  letI := closedPointsGroup G
  { toEquiv := kPointsEquivClosedPoints G
    map_mul' := fun x y => by
      change (kPointsEquivClosedPoints G) (x * y) =
        (kPointsEquivClosedPoints G)
          ((kPointsEquivClosedPoints G).symm ((kPointsEquivClosedPoints G) x) *
            (kPointsEquivClosedPoints G).symm ((kPointsEquivClosedPoints G) y))
      simp }

/-- A homomorphism of locally-of-finite-type group schemes over an algebraically closed field `K`
induces a group homomorphism on closed points. -/
noncomputable def GroupScheme.closedPointsHom [IsAlgClosed K]
    {G H : Over (Spec (.of K))} [GrpObj G] [GrpObj H]
    [LocallyOfFiniteType G.hom] [LocallyOfFiniteType H.hom]
    (φ : G ⟶ H) [IsMonHom φ] :
    letI := closedPointsGroup G
    letI := closedPointsGroup H
    closedPoints G.left →* closedPoints H.left :=
  letI := closedPointsGroup G
  letI := closedPointsGroup H
  ((kPointsMulEquivClosedPoints H).toMonoidHom.comp (homPoints φ (𝟙_ _))).comp
    (kPointsMulEquivClosedPoints G).symm.toMonoidHom

@[simp]
lemma GroupScheme.closedPointsHom_apply_val [IsAlgClosed K]
    {G H : Over (Spec (.of K))} [GrpObj G] [GrpObj H]
    [LocallyOfFiniteType G.hom] [LocallyOfFiniteType H.hom]
    (φ : G ⟶ H) [IsMonHom φ] (x : closedPoints G.left) :
    (closedPointsHom φ x).val = φ.left x.val := by
  let pt : Spec ↧K := IsLocalRing.closedPoint K
  change (((pointEquivClosedPoint G.hom).symm x).val ≫ φ.left) pt = φ.left x.val
  have hx : ((pointEquivClosedPoint G.hom).symm x).val pt = x.val :=
    congrArg Subtype.val ((pointEquivClosedPoint G.hom).right_inv x)
  rw [Scheme.Hom.comp_apply, hx]

/-- Over an algebraically closed field `K`, two morphisms of group schemes `G ⟶ H` (with `G`
reduced and locally of finite type, and `H` locally of finite type) are equal if they agree on all
`K`-points. -/
lemma GroupScheme.ext_of_kPoints [IsAlgClosed K]
    {G H : Over (Spec (.of K))} [GrpObj G] [GrpObj H]
    [IsReduced G.left] [LocallyOfFiniteType G.hom] [LocallyOfFiniteType H.hom]
    {φ ψ : G ⟶ H} (h : ∀ p : kPoints G, p ≫ φ = p ≫ ψ) : φ = ψ := by
  ext1
  have hLFT : LocallyOfFiniteType (φ.left ≫ H.hom) := by
    rw [Over.w]; infer_instance
  refine ext_of_apply_eq H.hom Set.univ isClosed_univ.isLocallyClosed dense_univ ?_ (by simp)
  intro x _ hx
  let p : kPoints G := (kPointsEquivClosedPoints G).symm ⟨x, hx⟩
  let pt : Spec ↧K := IsLocalRing.closedPoint K
  have hpx : (p.left : Spec ↧K ⟶ G.left) pt = x :=
    congrArg Subtype.val ((pointEquivClosedPoint G.hom).right_inv ⟨x, hx⟩)
  have hp : ((p.left : Spec ↧K ⟶ G.left) ≫ φ.left) pt =
      ((p.left : Spec ↧K ⟶ G.left) ≫ ψ.left) pt :=
    congrArg (fun q : kPoints H => (q.left : Spec ↧K ⟶ H.left) pt) (h p)
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hpx] at hp
  exact hp

end Field

end AlgebraicGeometry
