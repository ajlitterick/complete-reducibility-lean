/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Foundations.SubgroupOrder
import AlgGroups.Structure.Dynamic.DynamicScheme

/-!
# Points of an affine group scheme with values in an arbitrary scheme

Let `G = Spec A` be an affine group scheme over a field `k` and let `T` be any `k`-scheme, not
necessarily affine. By the adjunction between `Γ` and `Spec`, every `k`-morphism `T ⟶ G` factors
uniquely through the canonical morphism `T ⟶ Spec Γ(T)`, so `G(T) = G(Γ(T))` is the group of
`k`-algebra homomorphisms `A → Γ(T)` under convolution. If `I` is a Hopf ideal of `A`, the
`T`-points of the closed subgroup scheme `Spec (A / I)` are the homomorphisms that kill `I`.
Since `Γ` is a sheaf, membership in `Spec (A / I)` is therefore Zariski-local on `T`.

## Main definitions
* `gammaAlgebra`: the `k`-algebra structure on `Γ(T)` (a local instance, not a global one).
* `gammaMap`: the `k`-algebra homomorphism `Γ(T) → Γ(T')` induced by `f : T' ⟶ T`.
* `pointsEquivGamma`: the group isomorphism `G(Γ(T)) ≃* G(T)`.

## Main results
* `comp_pointsEquivGamma`, `pointsEquivGamma_symm_comp`: naturality of `pointsEquivGamma` in `T`.
* `pointsEquivGamma_mem_iff`: `T`-points of the closed subgroup scheme defined by a Hopf ideal.
* `mem_pointsSubgroup_ofHopfIdeal_of_cover`: membership is Zariski-local on `T`.
-/

open CategoryTheory Limits AlgebraicGeometry WithConv
open scoped CategoryTheory.MonObj

universe u

namespace AlgebraicGeometry

namespace GroupScheme

section Gamma

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

/-- The `k`-algebra `Γ(T)` of a `k`-scheme `T`. -/
@[reducible] noncomputable def gammaAlgebra (T : Over (Spec ↧k)) : Algebra k Γ(T.left, ⊤) :=
  ((Scheme.ΓSpecIso ↧k).inv ≫ T.hom.appTop).hom.toAlgebra

attribute [local instance] gammaAlgebra

/-- The `k`-algebra homomorphism `Γ(T) → Γ(T')` induced by a morphism `f : T' ⟶ T` of
`k`-schemes. -/
noncomputable def gammaMap {T T' : Over (Spec ↧k)} (f : T' ⟶ T) :
    Γ(T.left, ⊤) →ₐ[k] Γ(T'.left, ⊤) where
  toRingHom := f.left.appTop.hom
  commutes' r := by
    have h : ((Scheme.ΓSpecIso ↧k).inv ≫ T.hom.appTop) ≫ f.left.appTop =
        (Scheme.ΓSpecIso ↧k).inv ≫ T'.hom.appTop := by
      rw [Category.assoc, ← Scheme.Hom.comp_appTop, Over.w f]
    exact congr($h r)

@[simp]
lemma gammaMap_apply {T T' : Over (Spec ↧k)} (f : T' ⟶ T) (s : Γ(T.left, ⊤)) :
    gammaMap f s = f.left.appTop s := rfl

/-- The canonical morphism `T ⟶ Spec Γ(T)` over `k`. -/
private noncomputable def toSpecGamma (T : Over (Spec ↧k)) :
    T ⟶ (Spec ↧Γ(T.left, ⊤)).asOver (Spec ↧k) :=
  Over.homMk T.left.toSpecΓ (by
    change T.left.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso ↧k).inv ≫ T.hom.appTop) = T.hom
    rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv]
    exact Category.comp_id _)

/-- The morphism `T ⟶ Spec A` attached to `φ : A → Γ(T)` pulls functions back along `φ`. -/
private lemma inv_comp_appTop (X : Scheme.{u}) {B : CommRingCat.{u}} (φ : B ⟶ Γ(X, ⊤)) :
    (Scheme.ΓSpecIso B).inv ≫ (X.toSpecΓ ≫ Spec.map φ).appTop = φ := by
  rw [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, ← Category.assoc,
    ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private lemma toSpecΓ_comp_map (X : Scheme.{u}) {B : CommRingCat.{u}} (f : X ⟶ Spec B) :
    X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso B).inv ≫ f.appTop) = f := by
  rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
    Category.comp_id]

/-- The homomorphism `G(Γ(T)) →* G(T)` given by composition with `T ⟶ Spec Γ(T)`. -/
private noncomputable def gammaHom (T : Over (Spec ↧k)) :
    WithConv (A →ₐ[k] Γ(T.left, ⊤)) →* Points (Spec[k] A) T :=
  (mapPoints (Spec[k] A) (toSpecGamma T)).comp
    (affinePointsEquiv (R := k) (A := A) (T := Γ(T.left, ⊤))).toMonoidHom

private lemma gammaHom_left (T : Over (Spec ↧k)) (g : WithConv (A →ₐ[k] Γ(T.left, ⊤))) :
    ClosedSubgroupScheme.affineLeft (gammaHom T g) =
      T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom g.ofConv.toRingHom) := rfl

private lemma gammaHom_bijective (T : Over (Spec ↧k)) :
    Function.Bijective (gammaHom (k := k) (A := A) T) := by
  refine ⟨fun g h hgh => ?_, fun f => ?_⟩
  · have h1 := congrArg ClosedSubgroupScheme.affineLeft hgh
    rw [gammaHom_left, gammaHom_left] at h1
    have h2 := inv_comp_appTop T.left (CommRingCat.ofHom g.ofConv.toRingHom)
    rw [h1, inv_comp_appTop] at h2
    apply WithConv.ofConv_injective
    ext a
    exact congr($h2.symm a)
  · let f' : T.left ⟶ Spec ↧A := ClosedSubgroupScheme.affineLeft f
    let φ : ↧A ⟶ Γ(T.left, ⊤) := (Scheme.ΓSpecIso ↧A).inv ≫ f'.appTop
    have hφ : T.left.toSpecΓ ≫ Spec.map φ = f' := toSpecΓ_comp_map T.left f'
    have hk : CommRingCat.ofHom (algebraMap k A) ≫ φ =
        (Scheme.ΓSpecIso ↧k).inv ≫ T.hom.appTop := by
      have hw : f' ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) = T.hom := Over.w f
      rw [← inv_comp_appTop T.left (CommRingCat.ofHom (algebraMap k A) ≫ φ), Spec.map_comp,
        ← Category.assoc, hφ, hw]
    refine ⟨toConv { φ.hom with commutes' := fun r => congr($hk r) }, ?_⟩
    ext1
    exact hφ

/-- `G(T) = G(Γ(T))` for `G = Spec A` affine and any `k`-scheme `T`: the homomorphism
`g : A → Γ(T)` corresponds to the composite `T ⟶ Spec Γ(T) ⟶ Spec A`. -/
noncomputable def pointsEquivGamma (T : Over (Spec ↧k)) :
    WithConv (A →ₐ[k] Γ(T.left, ⊤)) ≃* Points (Spec[k] A) T :=
  MulEquiv.ofBijective (gammaHom T) (gammaHom_bijective T)

/-- The morphism of schemes underlying `pointsEquivGamma T g`. -/
lemma pointsEquivGamma_left (T : Over (Spec ↧k)) (g : WithConv (A →ₐ[k] Γ(T.left, ⊤))) :
    ClosedSubgroupScheme.affineLeft (pointsEquivGamma T g) =
      T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom g.ofConv.toRingHom) := rfl

/-- The homomorphism `A → Γ(T)` attached to `g : T ⟶ Spec A` is the pullback of functions
along `g`. -/
lemma pointsEquivGamma_symm_apply (T : Over (Spec ↧k))
    (g : Points (Spec[k] A) T) (a : A) :
    ((pointsEquivGamma T).symm g).ofConv a =
      ClosedSubgroupScheme.sectionsPullback (ClosedSubgroupScheme.affineLeft g) a := by
  obtain ⟨x, rfl⟩ := (pointsEquivGamma (k := k) (A := A) T).surjective g
  rw [MulEquiv.symm_apply_apply]
  exact congr($(inv_comp_appTop T.left (CommRingCat.ofHom x.ofConv.toRingHom)) a).symm

/-- **Naturality in `T`**: precomposition of a `T`-point with `f : T' ⟶ T` corresponds to
composition with `Γ(T) → Γ(T')`. -/
theorem comp_pointsEquivGamma {T T' : Over (Spec ↧k)} (f : T' ⟶ T)
    (g : WithConv (A →ₐ[k] Γ(T.left, ⊤))) :
    f ≫ pointsEquivGamma T g = pointsEquivGamma T' (toConv ((gammaMap f).comp g.ofConv)) := by
  ext1
  change f.left ≫ T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom g.ofConv.toRingHom) =
    T'.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom g.ofConv.toRingHom ≫ f.left.appTop)
  rw [Spec.map_comp, Scheme.toSpecΓ_naturality_assoc]

/-- **Naturality in `T`**, for the inverse of `pointsEquivGamma`. -/
theorem pointsEquivGamma_symm_comp {T T' : Over (Spec ↧k)} (f : T' ⟶ T)
    (g : Points (Spec[k] A) T) :
    (pointsEquivGamma T').symm (f ≫ g) =
      toConv ((gammaMap f).comp ((pointsEquivGamma T).symm g).ofConv) := by
  rw [MulEquiv.symm_apply_eq, ← comp_pointsEquivGamma, MulEquiv.apply_symm_apply]

/-- A homomorphism `g : A → Γ(T)` defines a `T`-point of the closed subgroup scheme
`Spec (A / I)` if and only if it kills the Hopf ideal `I`. -/
theorem pointsEquivGamma_mem_iff (I : Ideal A) [I.IsHopfIdeal k] (T : Over (Spec ↧k))
    (g : WithConv (A →ₐ[k] Γ(T.left, ⊤))) :
    pointsEquivGamma T g ∈ (ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup T ↔
      KillsIdeal k A I g := by
  rw [ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_iff]
  refine forall₂_congr fun a _ => ?_
  have h := pointsEquivGamma_symm_apply T (pointsEquivGamma T g) a
  rw [MulEquiv.symm_apply_apply] at h
  rw [← h]

/-- Membership in a closed subgroup scheme is Zariski-local on `T`. -/
theorem mem_pointsSubgroup_ofHopfIdeal_of_cover (I : Ideal A) [I.IsHopfIdeal k]
    {T : Over (Spec ↧k)} (g : Points (Spec[k] A) T) (𝒰 : T.left.OpenCover)
    (h : ∀ i, (Over.homMk (𝒰.f i) rfl : Over.mk (𝒰.f i ≫ T.hom) ⟶ T) ≫ g ∈
      (ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup (Over.mk (𝒰.f i ≫ T.hom))) :
    g ∈ (ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup T := by
  obtain ⟨x, rfl⟩ := (pointsEquivGamma (k := k) (A := A) T).surjective g
  rw [pointsEquivGamma_mem_iff]
  intro a ha
  refine Scheme.zero_of_zero_cover _ 𝒰 fun i => ?_
  have hi := h i
  rw [comp_pointsEquivGamma, pointsEquivGamma_mem_iff] at hi
  exact hi a ha

end Gamma

end GroupScheme

end AlgebraicGeometry
