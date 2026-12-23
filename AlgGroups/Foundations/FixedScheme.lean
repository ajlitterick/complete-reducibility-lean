/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Foundations.Action

/-!
# The fixed-point scheme of a set of rational points

Let a group scheme `G` over `S` act on an `S`-scheme `X`, and let `J` be a set of `S`-points of
`G`. The subscheme `X^J` of `X` is defined by the sum of the ideal sheaves of the fixed-point
subschemes `X^g`, `g ∈ J`, that is, it is the scheme-theoretic intersection of the `X^g`.
It is a closed subscheme of `X`, and when `X` is separated over `S` it represents the functor
`T ↦ {x ∈ X(T) | g • x = x for all g ∈ J}`.

We also record that an action is determined by its action on `T`-points.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace AlgebraicGeometry

namespace GroupScheme

universe u

variable {S : Scheme.{u}} {G X : Over S} [GrpObj G]

/-- Two actions of `G` on `X` which agree on `T`-points for every `T` are equal. -/
theorem Action.ext_smulPoints {α β : Action G X}
    (h : ∀ (T : Over S) (g : Points G T) (x : T ⟶ X), α.smulPoints g x = β.smulPoints g x) :
    α = β := by
  have hact : α.act = β.act := by
    have := h (G ⊗ X) (fst G X) (snd G X)
    simpa [Action.smulPoints] using this
  cases α
  cases β
  subst hact
  rfl

/-- `X^J` for a set `J` of rational points of `G`: the intersection of the `X^g`, `g ∈ J`. -/
noncomputable def Action.fixedBy (α : Action G X) (J : Set (kPoints G)) : Over S :=
  Over.mk ((⨆ g : J, (α.fixedPointsIncl g.1).left.ker).subschemeι ≫ X.hom)

/-- The inclusion `X^J ⟶ X`. -/
noncomputable def Action.fixedByIncl (α : Action G X) (J : Set (kPoints G)) : α.fixedBy J ⟶ X :=
  Over.homMk (⨆ g : J, (α.fixedPointsIncl g.1).left.ker).subschemeι rfl

/-- The inclusion `X^J ⟶ X` is a closed immersion. -/
instance (α : Action G X) (J : Set (kPoints G)) : IsClosedImmersion (α.fixedByIncl J).left :=
  inferInstanceAs (IsClosedImmersion (Scheme.IdealSheafData.subschemeι _))

/-- The inclusion `X^J ⟶ X` is a monomorphism of `S`-schemes. -/
instance (α : Action G X) (J : Set (kPoints G)) : Mono (α.fixedByIncl J) :=
  Over.mono_of_mono_left _

/-- A `T`-point of `X` factors through `X^g` if and only if it is fixed by `g`. -/
private lemma exists_comp_fixedPointsIncl_iff (α : Action G X) (g : kPoints G) {T : Over S}
    (x : T ⟶ X) :
    (∃ y : T ⟶ α.fixedPoints g, y ≫ α.fixedPointsIncl g = x) ↔
      α.smulPoints (toUnit T ≫ g) x = x := by
  have hx : x ≫ (lift (toUnit X ≫ g) (𝟙 X) ≫ α.act) = α.smulPoints (toUnit T ≫ g) x := by
    rw [Action.smulPoints, ← Category.assoc, comp_lift, ← Category.assoc, comp_toUnit,
      Category.comp_id]
  rw [← hx]
  unfold Action.fixedPoints Action.fixedPointsIncl
  constructor
  · rintro ⟨y, rfl⟩
    rw [Category.assoc, equalizer.condition, Category.comp_id]
  · intro h
    have h' : x ≫ (lift (toUnit X ≫ g) (𝟙 X) ≫ α.act) = x ≫ 𝟙 X := by
      rw [h, Category.comp_id]
    exact ⟨equalizer.lift x h', equalizer.lift_ι x h'⟩

/-- **`X^J` represents `T ↦ X(T)^J`**: a `T`-point of `X` factors through `X^J` if and only if it
is fixed by every `g ∈ J`. -/
theorem Action.exists_comp_fixedByIncl_iff (α : Action G X) [IsSeparated X.hom]
    (J : Set (kPoints G)) {T : Over S} (x : T ⟶ X) :
    (∃ y : T ⟶ α.fixedBy J, y ≫ α.fixedByIncl J = x) ↔
      ∀ g ∈ J, α.smulPoints (toUnit T ≫ g) x = x := by
  constructor
  · rintro ⟨y, rfl⟩ g hg
    rw [← exists_comp_fixedPointsIncl_iff]
    have hle : (α.fixedPointsIncl g).left.ker ≤ (α.fixedByIncl J).left.ker := by
      change _ ≤ (Scheme.IdealSheafData.subschemeι _).ker
      rw [Scheme.IdealSheafData.ker_subschemeι]
      exact le_iSup (fun g : J => (α.fixedPointsIncl g.1).left.ker) ⟨g, hg⟩
    let z := IsClosedImmersion.lift (α.fixedPointsIncl g).left (α.fixedByIncl J).left hle
    have hz : z ≫ (α.fixedPointsIncl g).left = (α.fixedByIncl J).left :=
      IsClosedImmersion.lift_fac _ _ _
    let z' : α.fixedBy J ⟶ α.fixedPoints g :=
      Over.homMk z (by
        rw [← Over.w (α.fixedPointsIncl g), ← Over.w (α.fixedByIncl J)]
        exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ X.hom) hz))
    have hz' : z' ≫ α.fixedPointsIncl g = α.fixedByIncl J := Over.OverMorphism.ext hz
    exact ⟨y ≫ z', by rw [Category.assoc, hz']⟩
  · intro h
    have hle : (⨆ g : J, (α.fixedPointsIncl g.1).left.ker) ≤ x.left.ker := by
      refine iSup_le fun g => ?_
      obtain ⟨y, hy⟩ := (exists_comp_fixedPointsIncl_iff α g.1 x).2 (h g.1 g.2)
      rw [← hy]
      exact Scheme.Hom.le_ker_comp y.left (α.fixedPointsIncl g.1).left
    have hle' : (Scheme.IdealSheafData.subschemeι
        (⨆ g : J, (α.fixedPointsIncl g.1).left.ker)).ker ≤ x.left.ker := by
      rwa [Scheme.IdealSheafData.ker_subschemeι]
    let z := IsClosedImmersion.lift _ x.left hle'
    have hz : z ≫ (α.fixedByIncl J).left = x.left := IsClosedImmersion.lift_fac _ _ _
    let z' : T ⟶ α.fixedBy J :=
      Over.homMk z ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ X.hom) hz).trans (Over.w x)))
    exact ⟨z', Over.OverMorphism.ext hz⟩

end GroupScheme

end AlgebraicGeometry
