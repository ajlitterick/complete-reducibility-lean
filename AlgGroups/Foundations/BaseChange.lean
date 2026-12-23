/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Foundations.Basic
import Mathlib.AlgebraicGeometry.Geometrically.Connected

/-!
# Base change of algebraic groups and group schemes

This file develops base change of group schemes along morphisms of base schemes, with the
standard instances for field extensions, affine base change, and the fibres of a group scheme over a
local ring or domain:
* Field extensions `K ↪ L` (in particular `K ↪ AlgebraicClosure K`),
* Affine base change `Spec A ↦ Spec (S ⊗[R] A)` as a group scheme isomorphism,
* Generic and special fibres of a group scheme over `Spec 𝒪`, and the corresponding maps on
  rational points. (These are only definitions: no statement about transfer of properties between
  characteristics is proved here.)

## Main definitions
* `AlgebraicGeometry.GroupScheme.baseChange`: base change `(Over.pullback f).obj G` of a group
  scheme `G` along `f : S' ⟶ S`.
* `AlgebraicGeometry.GroupScheme.baseChangeHom`: base change of a group scheme homomorphism.
* `AlgebraicGeometry.GroupScheme.baseChangePointsEquiv`: the functor-of-points adjunction
  `Points (baseChange f G) T ≃* Points G ((Over.map f).obj T)`.
* `AlgebraicGeometry.GroupScheme.pullbackKPoints`: the canonical group homomorphism
  `kPoints G →* kPoints (baseChange f G)`.
* `AlgebraicGeometry.GroupScheme.affineBaseChangeIso`: the canonical group scheme isomorphism
  between the pullback of `Spec A` along `Spec S ⟶ Spec R` and `Spec (S ⊗[R] A)`.
* `AlgebraicGeometry.GroupScheme.extendScalars`: base change of a group scheme from a ring/field
  `R` to an `R`-algebra `S`.
* `AlgebraicGeometry.GroupScheme.geom`: base change of a group scheme over `K` to
  `AlgebraicClosure K`.

## Main results
* `AlgebraicGeometry.GroupScheme.pullbackKPoints_injective_of_epi`: if `f : S' ⟶ S` is an
  epimorphism (e.g. a field extension `Spec L ⟶ Spec K`), then `G(S) →* G_{S'}(S')` is injective.
* Instances recording that `LocallyOfFiniteType`, `Smooth`, `GeometricallyReduced`,
  `GeometricallyConnected`, `GeometricallyIrreducible`, `GeometricallyIntegral`, `IsSeparated`
  (of the structure map), `IsClosedImmersion` (of a morphism) and, over an affine base, `IsAffine`
  of the total space, are preserved by base change. These are one-line consequences of Mathlib's
  stability results for these morphism properties.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GrpObj
open scoped CategoryTheory.MonObj TensorProduct

namespace AlgebraicGeometry

namespace GroupScheme

universe u

section GeneralBaseChange

variable {S S' S'' : Scheme.{u}}

/-- Base change of a scheme (and in particular a group scheme) `G` over `S` along `f : S' ⟶ S`. -/
noncomputable abbrev baseChange (f : S' ⟶ S) (G : Over S) : Over S' :=
  (Over.pullback f).obj G

/-- Base change of a morphism of `S`-schemes along `f : S' ⟶ S`. -/
noncomputable abbrev baseChangeHom (f : S' ⟶ S) {G H : Over S} (φ : G ⟶ H) :
    baseChange f G ⟶ baseChange f H :=
  (Over.pullback f).map φ

/-- Base change of a group scheme carries a canonical `GrpObj` structure. -/
noncomputable instance instGrpObjBaseChange (f : S' ⟶ S) (G : Over S) [GrpObj G] :
    GrpObj (baseChange f G) :=
  Functor.grpObjObj

/-- Base change of a commutative group scheme is commutative. -/
instance instIsCommMonObjBaseChange (f : S' ⟶ S) (G : Over S) [GrpObj G] [IsCommMonObj G] :
    IsCommMonObj (baseChange f G) :=
  inferInstance

/-- Base change of a group scheme homomorphism is a group scheme homomorphism. -/
instance instIsMonHomBaseChangeHom (f : S' ⟶ S) {G H : Over S} [GrpObj G] [GrpObj H]
    (φ : G ⟶ H) [IsMonHom φ] : IsMonHom (baseChangeHom f φ) :=
  inferInstance

/-- Base change preserves `LocallyOfFiniteType`. -/
instance instLocallyOfFiniteTypeBaseChange (f : S' ⟶ S) (G : Over S) [LocallyOfFiniteType G.hom] :
    LocallyOfFiniteType (baseChange f G).hom := by
  dsimp [baseChange]; infer_instance

/-- Base change preserves `IsSeparated`. -/
instance instIsSeparatedBaseChange (f : S' ⟶ S) (G : Over S) [IsSeparated G.hom] :
    IsSeparated (baseChange f G).hom := by
  dsimp [baseChange]; infer_instance

/-- Base change preserves `Smooth`. -/
instance instSmoothBaseChange (f : S' ⟶ S) (G : Over S) [Smooth G.hom] :
    Smooth (baseChange f G).hom := by
  dsimp [baseChange]; infer_instance

/-- Base change preserves `GeometricallyReduced`. -/
instance instGeometricallyReducedBaseChange (f : S' ⟶ S) (G : Over S) [GeometricallyReduced G.hom] :
    GeometricallyReduced (baseChange f G).hom := by
  dsimp [baseChange]; infer_instance

/-- Base change preserves `GeometricallyConnected`. -/
instance instGeometricallyConnectedBaseChange (f : S' ⟶ S) (G : Over S)
    [GeometricallyConnected G.hom] :
    GeometricallyConnected (baseChange f G).hom := by
  dsimp [baseChange]; infer_instance

/-- Base change preserves `GeometricallyIrreducible`. -/
instance instGeometricallyIrreducibleBaseChange (f : S' ⟶ S) (G : Over S)
    [GeometricallyIrreducible G.hom] :
    GeometricallyIrreducible (baseChange f G).hom := by
  dsimp [baseChange]; infer_instance

/-- Base change preserves `GeometricallyIntegral`. -/
instance instGeometricallyIntegralBaseChange (f : S' ⟶ S) (G : Over S)
    [GeometricallyIntegral G.hom] :
    GeometricallyIntegral (baseChange f G).hom := by
  dsimp [baseChange]; infer_instance

/-- Base change of an affine morphism along an affine base preserves affineness of the total
space. -/
instance instIsAffineBaseChange (f : S' ⟶ S) (G : Over S) [IsAffine S'] [IsAffineHom G.hom] :
    IsAffine (baseChange f G).left := by
  have : IsAffineHom (baseChange f G).hom := by dsimp [baseChange]; infer_instance
  exact isAffine_of_isAffineHom (baseChange f G).hom

/-- Base change preserves closed immersions. -/
instance instIsClosedImmersionBaseChangeHom (f : S' ⟶ S) {G H : Over S} (φ : G ⟶ H)
    [IsClosedImmersion φ.left] : IsClosedImmersion (baseChangeHom f φ).left := by
  have h1 : IsPullback (baseChangeHom f φ).left (pullback.fst G.hom f)
      (pullback.fst H.hom f) φ.left := by
    refine IsPullback.of_right (h₁₂ := pullback.snd H.hom f) (h₂₂ := H.hom) (v₁₃ := f)
      ?_ (by simp [baseChangeHom, Over.pullback]) (IsPullback.of_hasPullback H.hom f).flip
    have heq : (baseChangeHom f φ).left ≫ pullback.snd H.hom f = pullback.snd G.hom f := by
      simp [baseChangeHom, Over.pullback]
    rw [heq, Over.w]
    exact (IsPullback.of_hasPullback G.hom f).flip
  exact MorphismProperty.of_isPullback h1.flip ‹IsClosedImmersion φ.left›

/-- The canonical projection `baseChange f G ⟶ G` (forgetting to `Over S` via `Over.map f`). -/
noncomputable def baseChangeFst (f : S' ⟶ S) (G : Over S) :
    (Over.map f).obj (baseChange f G) ⟶ G :=
  Over.homMk (pullback.fst G.hom f) (by simp [baseChange, pullback.condition])

/-- The functor-of-points adjunction for base change: for any `S'`-scheme `T`, the `T`-points of
`G_{S'}` are canonically isomorphic as a group to the `T`-points of `G` (viewing `T` over `S`
via `f`). -/
noncomputable def baseChangePointsEquiv (f : S' ⟶ S) (G : Over S) [GrpObj G] (T : Over S') :
    Points (baseChange f G) T ≃* Points G ((Over.map f).obj T) where
  toFun p := (Over.map f).map p ≫ baseChangeFst f G
  invFun q := Over.homMk (pullback.lift q.left T.hom (by simp)) (by simp [baseChange])
  left_inv p := by
    ext1
    dsimp [baseChangeFst]
    ext
    · exact pullback.lift_fst _ _ _
    · exact (pullback.lift_snd _ _ _).trans (by simpa [baseChange] using p.w.symm)
  right_inv q := by
    ext1
    simp [baseChangeFst]
  map_mul' p₁ p₂ := by
    ext1
    dsimp [baseChangeFst]
    have hp12 : p₁.left ≫ pullback.snd G.hom f = p₂.left ≫ pullback.snd G.hom f :=
      p₁.w.trans p₂.w.symm
    have hmul : (p₁ * p₂).left =
        pullback.lift p₁.left p₂.left hp12 ≫ (μ[baseChange f G]).left := rfl
    have hpb : (μ[baseChange f G]).left ≫ pullback.fst G.hom f =
        pullback.map (pullback.snd G.hom f) (pullback.snd G.hom f) G.hom G.hom
          (pullback.fst G.hom f) (pullback.fst G.hom f) f
          pullback.condition.symm pullback.condition.symm ≫ (μ[G]).left := by
      have h1 : μ[baseChange f G] =
          Functor.LaxMonoidal.μ (Over.pullback f) G G ≫ (Over.pullback f).map μ[G] := rfl
      rw [h1, Over.comp_left, Category.assoc]
      have hfst : ((Over.pullback f).map μ[G]).left ≫ pullback.fst G.hom f =
          pullback.fst (G ⊗ G).hom f ≫ (μ[G]).left := by
        simp [Over.pullback]
      rw [hfst, ← Category.assoc]
      congr 1
      ext
      · have hμfst : (Functor.LaxMonoidal.μ (Over.pullback f) G G ≫
            (Over.pullback f).map (fst G G)).left =
            (fst (baseChange f G) (baseChange f G)).left :=
          congrArg CommaMorphism.left (Functor.Monoidal.μ_fst (Over.pullback f) G G)
        calc (Functor.LaxMonoidal.μ (Over.pullback f) G G).left ≫
              pullback.fst (G ⊗ G).hom f ≫ pullback.fst G.hom G.hom
            = (Functor.LaxMonoidal.μ (Over.pullback f) G G ≫
                (Over.pullback f).map (fst G G)).left ≫ pullback.fst G.hom f := by
              simp [Over.pullback]
          _ = (fst (baseChange f G) (baseChange f G)).left ≫ pullback.fst G.hom f := by rw [hμfst]
          _ = pullback.fst (pullback.snd G.hom f) (pullback.snd G.hom f) ≫ pullback.fst G.hom f := rfl
          _ = _ := by simp
      · have hμsnd : (Functor.LaxMonoidal.μ (Over.pullback f) G G ≫
            (Over.pullback f).map (snd G G)).left =
            (snd (baseChange f G) (baseChange f G)).left :=
          congrArg CommaMorphism.left (Functor.Monoidal.μ_snd (Over.pullback f) G G)
        calc (Functor.LaxMonoidal.μ (Over.pullback f) G G).left ≫
              pullback.fst (G ⊗ G).hom f ≫ pullback.snd G.hom G.hom
            = (Functor.LaxMonoidal.μ (Over.pullback f) G G ≫
                (Over.pullback f).map (snd G G)).left ≫ pullback.fst G.hom f := by
              simp [Over.pullback]
          _ = (snd (baseChange f G) (baseChange f G)).left ≫ pullback.fst G.hom f := by rw [hμsnd]
          _ = pullback.snd (pullback.snd G.hom f) (pullback.snd G.hom f) ≫ pullback.fst G.hom f := rfl
          _ = _ := by simp
    rw [hmul, Category.assoc]
    have hq12 : (p₁.left ≫ pullback.fst G.hom f) ≫ G.hom =
        (p₂.left ≫ pullback.fst G.hom f) ≫ G.hom := by
      rw [Category.assoc, pullback.condition, ← Category.assoc, hp12, Category.assoc,
        ← pullback.condition, ← Category.assoc]
    change pullback.lift p₁.left p₂.left hp12 ≫ (μ[baseChange f G]).left ≫ pullback.fst G.hom f =
      pullback.lift (p₁.left ≫ pullback.fst G.hom f) (p₂.left ≫ pullback.fst G.hom f) hq12 ≫
        (μ[G]).left
    rw [hpb, ← Category.assoc]
    congr 1
    ext <;> simp

/-- Base change of `S`-rational points along `f : S' ⟶ S` induces a canonical group homomorphism
`G(S) →* G_{S'}(S')`. -/
noncomputable def pullbackKPoints (f : S' ⟶ S) (G : Over S) [GrpObj G] :
    kPoints G →* kPoints (baseChange f G) :=
  (baseChangePointsEquiv f G (𝟙_ (Over S'))).symm.toMonoidHom.comp
    (mapPoints G (Over.homMk f (by simp)))

@[simp]
lemma pullbackKPoints_fst (f : S' ⟶ S) (G : Over S) [GrpObj G] (g : kPoints G) :
    (pullbackKPoints f G g).left ≫ pullback.fst G.hom f = f ≫ g.left := by
  simp [pullbackKPoints, baseChangePointsEquiv, mapPoints]

/-- If `f : S' ⟶ S` is an epimorphism of schemes (for example, `Spec L ⟶ Spec K` for a field
extension `K ↪ L`), then the base-change map on rational points `G(S) →* G_{S'}(S')` is
injective. -/
lemma pullbackKPoints_injective_of_epi (f : S' ⟶ S) [Epi f] (G : Over S) [GrpObj G] :
    Function.Injective (pullbackKPoints f G) := by
  intro g₁ g₂ h
  ext1
  rw [← cancel_epi f]
  have h1 := pullbackKPoints_fst f G g₁
  have h2 := pullbackKPoints_fst f G g₂
  rw [h] at h1
  exact h1.symm.trans h2

end GeneralBaseChange

section AffineBaseChange

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

/-- Base change of a group scheme from `Spec R` to `Spec S` along `algebraMap R S`. -/
noncomputable abbrev extendScalars (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (G : Over (Spec ↧R)) : Over (Spec ↧S) :=
  baseChange (Spec.map (CommRingCat.ofHom (algebraMap R S))) G

/-- Base change of a group scheme over a field `K` to its algebraic closure `AlgebraicClosure K`. -/
noncomputable abbrev geom (K : Type u) [Field K] (G : Over (Spec ↧K)) :
    Over (Spec ↧(AlgebraicClosure K)) :=
  extendScalars K (AlgebraicClosure K) G

/-- For a field extension `K ↪ L`, `Spec L ⟶ Spec K` is an epimorphism of schemes. -/
instance epi_specMap_field {K L : Type u} [Field K] [Field L] [Algebra K L] :
    Epi (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
  Flat.epi_of_flat_of_surjective _

/-- For a field extension `K ↪ L`, the canonical group homomorphism `G(K) →* G_L(L)` is
injective. -/
lemma extendScalarsPoints_injective {K L : Type u} [Field K] [Field L] [Algebra K L]
    (G : Over (Spec ↧K)) [GrpObj G] :
    Function.Injective (pullbackKPoints (Spec.map (CommRingCat.ofHom (algebraMap K L))) G) :=
  pullbackKPoints_injective_of_epi _ G

/-- For an affine group scheme `Spec A` over `Spec R` (with `[HopfAlgebra R A]`), its base change
to `Spec S` is canonically isomorphic as a group scheme over `Spec S` to `Spec (S ⊗[R] A)`. -/
noncomputable def affineBaseChangeIso (R S A : Type u) [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [HopfAlgebra R A] :
    extendScalars R S (Spec[R] A) ≅
      Spec[S] (S ⊗[R] A) :=
  Over.isoMk (pullbackSymmetry _ _ ≪≫ pullbackSpecIso' R S A)
    (by
      have h : ((pullbackSymmetry (Spec ↧A ↘ Spec ↧R) (Spec ↧S ↘ Spec ↧R) ≪≫
          pullbackSpecIso' R S A).hom).IsOver (Spec ↧S) := inferInstance
      exact h.comp_over)

set_option backward.isDefEq.respectTransparency false in
/-- The affine base change isomorphism `affineBaseChangeIso` is a homomorphism of group schemes. -/
instance instIsMonHomAffineBaseChangeIso (R S A : Type u) [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [HopfAlgebra R A] :
    IsMonHom (affineBaseChangeIso R S A).hom :=
  inferInstanceAs <| IsMonHom <|
    (pullbackSymmetry .. ≪≫ pullbackSpecIso' R S A).hom.asOver (Spec ↧S)

/-- Base change of an affine group scheme over `Spec R` to `Spec S` satisfies
`WithConv (S ⊗[R] A →ₐ[S] T) ≃* WithConv (A →ₐ[R] T)` on functor of points for any `S`-algebra
`T`. -/
noncomputable def affineBaseChangePointsEquiv (R S A T : Type u)
    [CommRing R] [CommRing S] [CommRing A] [CommRing T]
    [Algebra R S] [HopfAlgebra R A] [Algebra R T] [Algebra S T] [IsScalarTower R S T] :
    WithConv (S ⊗[R] A →ₐ[S] T) ≃* WithConv (A →ₐ[R] T) where
  toFun f := WithConv.toConv (f.ofConv.restrictScalars R |>.comp Algebra.TensorProduct.includeRight)
  invFun g := WithConv.toConv (Algebra.TensorProduct.lift (Algebra.ofId S T) g.ofConv
    (fun _ _ => Commute.all _ _))
  left_inv f := by
    apply WithConv.ofConv_injective
    apply Algebra.TensorProduct.ext'
    intro s a
    simp only [Algebra.TensorProduct.lift_tmul, AlgHom.coe_comp, AlgHom.coe_restrictScalars',
      Function.comp_apply, Algebra.TensorProduct.includeRight_apply, Algebra.ofId_apply]
    rw [← Algebra.smul_def, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, _root_.mul_one]
  right_inv g := by
    apply WithConv.ofConv_injective
    ext a
    simp
  map_mul' f₁ f₂ := by
    apply WithConv.ofConv_injective
    ext a
    simp only [WithConv.ofConv_toConv, AlgHom.coe_comp, AlgHom.coe_restrictScalars',
      Function.comp_apply, Algebra.TensorProduct.includeRight_apply, AlgHom.convMul_def]
    have hcomul : Bialgebra.comulAlgHom S (S ⊗[R] A) (1 ⊗ₜ[R] a) =
        Algebra.TensorProduct.mapRingHom (algebraMap R S)
          (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := A)).toRingHom
          (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := A)).toRingHom
          (by ext r; simp [← IsScalarTower.algebraMap_apply])
          (by ext r; simp [← IsScalarTower.algebraMap_apply])
          (Bialgebra.comulAlgHom R A a) := by
      have := RingHom.congr_fun (Bialgebra.comul_includeRight (R := R) (A := S) (B := A)) a
      simpa using this
    rw [hcomul]
    induction Bialgebra.comulAlgHom R A a using TensorProduct.inductionOn with
    | tmul x y => simp
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, map_add, hx, hy]

end AffineBaseChange

section CharacteristicTransfer

/-- Base change of a group scheme over `Spec ℤ` to any commutative ring `R` (e.g. a field of
characteristic `0` or characteristic `p`), along the unique ring map `ℤ → R`. -/
noncomputable abbrev baseChangeFromInt (R : Type u) [CommRing R]
    (G : Over (Spec ↧(ULift.{u} ℤ))) : Over (Spec ↧R) :=
  letI : Algebra (ULift.{u} ℤ) R := (Int.castRingHom R |>.comp
    (ULift.ringEquiv (R := ℤ)).toRingHom).toAlgebra
  extendScalars (ULift.{u} ℤ) R G

/-- Generic fibre of a group scheme `G` over `Spec 𝒪` (for an integral domain `𝒪`): its base change to
`FractionRing 𝒪`. -/
noncomputable abbrev genericFiber (𝒪 : Type u) [CommRing 𝒪] [IsDomain 𝒪]
    (G : Over (Spec ↧𝒪)) : Over (Spec ↧(FractionRing 𝒪)) :=
  extendScalars 𝒪 (FractionRing 𝒪) G

/-- Special fibre of a group scheme `G` over `Spec 𝒪` (for a local ring `𝒪`): its base change to the
residue field `IsLocalRing.ResidueField 𝒪`. -/
noncomputable abbrev specialFiber (𝒪 : Type u) [CommRing 𝒪] [IsLocalRing 𝒪]
    (G : Over (Spec ↧𝒪)) : Over (Spec ↧(IsLocalRing.ResidueField 𝒪)) :=
  extendScalars 𝒪 (IsLocalRing.ResidueField 𝒪) G

/-- The base-change (reduction) map on rational points from a local ring `𝒪` to its residue field:
`G(𝒪) →* G_k(k)`. -/
noncomputable def specialFiberPoints (𝒪 : Type u) [CommRing 𝒪] [IsLocalRing 𝒪]
    (G : Over (Spec ↧𝒪)) [GrpObj G] :
    kPoints G →* kPoints (specialFiber 𝒪 G) :=
  pullbackKPoints (Spec.map (CommRingCat.ofHom (algebraMap 𝒪 (IsLocalRing.ResidueField 𝒪)))) G

/-- The base-change map on rational points `G(𝒪) →* G_K(K)` for an integral domain `𝒪` with fraction
field `K = FractionRing 𝒪`. (Injectivity is not proved here.) -/
noncomputable def genericFiberPoints (𝒪 : Type u) [CommRing 𝒪] [IsDomain 𝒪]
    (G : Over (Spec ↧𝒪)) [GrpObj G] :
    kPoints G →* kPoints (genericFiber 𝒪 G) :=
  pullbackKPoints (Spec.map (CommRingCat.ofHom (algebraMap 𝒪 (FractionRing 𝒪)))) G

end CharacteristicTransfer

end GroupScheme

end AlgebraicGeometry
