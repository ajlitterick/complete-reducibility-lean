/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Foundations.Subgroup

/-!
# Algebraic group actions, stabilisers, simultaneous conjugation, and representation schemes

This file formalises actions of group schemes `G` on `S`-schemes `X` over an arbitrary base
scheme `S`, including:
* `GroupScheme.Action G X`: categorical action of a group scheme `G` on `X`, inducing a
  `MulAction (Points G T) (T ⟶ X)` on `T`-points for every `T : Over S`,
* Restriction of actions along group scheme homomorphisms and base change of actions,
* Left translation, conjugation `Action.conj G`, and simultaneous conjugation `Action.conjPow G n`
  on `G^n`,
* Orbit morphisms `Action.orbitMap`, stabiliser closed subgroup schemes `Action.stabiliser`, and
  fixed-point closed subschemes `Action.fixedPoints`,
* Representation schemes `repScheme` (constructed as iterated pullbacks of equalisers inside `G^n`,
  one per relator; for a separated `G` these are closed subschemes of `G^n`) and the special case
  `triangleRepScheme G a b c` for the relators of a triangle group. Only the construction and the
  closed-immersion statement are given: no functor-of-points description of `Hom(Γ, G)` is proved.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GrpObj
open scoped CategoryTheory.MonObj

namespace AlgebraicGeometry

namespace GroupScheme

universe u

variable {S : Scheme.{u}}

/-- An algebraic action of a group scheme `G` over `S` on an `S`-scheme `X`. -/
structure Action (G : Over S) [GrpObj G] (X : Over S) where
  act : G ⊗ X ⟶ X
  one_act : lift (toUnit X ≫ η[G]) (𝟙 X) ≫ act = 𝟙 X
  mul_act : (μ[G] ⊗ₘ 𝟙 X) ≫ act = (α_ G G X).hom ≫ (𝟙 G ⊗ₘ act) ≫ act

namespace Action

variable {G H : Over S} [GrpObj G] [GrpObj H] {X Y : Over S}

/-- Pointwise action on `T`-points: `g • x := lift g x ≫ act`. -/
noncomputable def smulPoints (α : Action G X) {T : Over S} (g : Points G T) (x : T ⟶ X) :
    T ⟶ X :=
  lift g x ≫ α.act

@[simp]
lemma smulPoints_one (α : Action G X) {T : Over S} (x : T ⟶ X) :
    α.smulPoints 1 x = x := by
  dsimp [smulPoints]
  have h1 : lift (1 : Points G T) x = x ≫ lift (toUnit X ≫ η[G]) (𝟙 X) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.assoc, lift_fst, ← Category.assoc,
        toUnit_unique (x ≫ toUnit X) (toUnit T)]
      rfl
    · simp
  rw [h1, Category.assoc, α.one_act, Category.comp_id]

lemma smulPoints_mul (α : Action G X) {T : Over S} (g₁ g₂ : Points G T) (x : T ⟶ X) :
    α.smulPoints (g₁ * g₂) x = α.smulPoints g₁ (α.smulPoints g₂ x) := by
  dsimp [smulPoints]
  have hL : lift (g₁ * g₂) x = lift (lift g₁ g₂) x ≫ (μ[G] ⊗ₘ 𝟙 X) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [Hom.mul_def]
    · simp
  have hR : lift g₁ (lift g₂ x ≫ α.act) =
      lift (lift g₁ g₂) x ≫ (α_ G G X).hom ≫ (𝟙 G ⊗ₘ α.act) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp
  rw [hL, Category.assoc, α.mul_act, hR, Category.assoc, Category.assoc]

/-- For every `S`-scheme `T`, an algebraic action `α : Action G X` induces a `MulAction` of `G(T)`
on `X(T)`. -/
@[instance_reducible]
noncomputable def mulAction (α : Action G X) (T : Over S) : MulAction (Points G T) (T ⟶ X) where
  smul := α.smulPoints
  one_smul := α.smulPoints_one
  mul_smul := α.smulPoints_mul

/-- Functoriality of the action on `T`-points along `f : T' ⟶ T`. -/
lemma comp_smulPoints (α : Action G X) {T T' : Over S} (f : T' ⟶ T)
    (g : Points G T) (x : T ⟶ X) :
    f ≫ α.smulPoints g x = α.smulPoints (f ≫ g) (f ≫ x) := by
  simp [smulPoints, ← Category.assoc, comp_lift]

/-- Restriction of an action `Action G X` along a group scheme homomorphism `φ : H ⟶ G`. -/
noncomputable def restrict (α : Action G X) (φ : H ⟶ G) [IsMonHom φ] : Action H X where
  act := (φ ⊗ₘ 𝟙 X) ≫ α.act
  one_act := by
    have h : lift (toUnit X ≫ η[H]) (𝟙 X) ≫ (φ ⊗ₘ 𝟙 X) = lift (toUnit X ≫ η[G]) (𝟙 X) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [← Category.assoc, h, α.one_act]
  mul_act := by
    rw [← Category.assoc]
    have h1 : (μ[H] ⊗ₘ 𝟙 X) ≫ (φ ⊗ₘ 𝟙 X) = ((φ ⊗ₘ φ) ⊗ₘ 𝟙 X) ≫ (μ[G] ⊗ₘ 𝟙 X) := by
      rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id,
        MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, IsMonHom.mul_hom]
    rw [h1, Category.assoc, α.mul_act]
    have h2 : ((φ ⊗ₘ φ) ⊗ₘ 𝟙 X) ≫ (α_ G G X).hom ≫ (𝟙 G ⊗ₘ α.act) =
        (α_ H H X).hom ≫ (𝟙 H ⊗ₘ ((φ ⊗ₘ 𝟙 X) ≫ α.act)) ≫ (φ ⊗ₘ 𝟙 X) := by
      rw [← Category.assoc, MonoidalCategory.associator_naturality, Category.assoc,
        MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom]
      simp only [Category.comp_id, Category.id_comp]
    calc (((φ ⊗ₘ φ) ⊗ₘ 𝟙 X) ≫ (α_ G G X).hom ≫ (𝟙 G ⊗ₘ α.act)) ≫ α.act
        = ((α_ H H X).hom ≫ (𝟙 H ⊗ₘ ((φ ⊗ₘ 𝟙 X) ≫ α.act)) ≫ (φ ⊗ₘ 𝟙 X)) ≫ α.act := by rw [h2]
      _ = (α_ H H X).hom ≫ (𝟙 H ⊗ₘ ((φ ⊗ₘ 𝟙 X) ≫ α.act)) ≫ (φ ⊗ₘ 𝟙 X) ≫ α.act := by
          simp [Category.assoc]

/-- Product of two actions of `G` on `X` and `Y` gives the diagonal action of `G` on `X ⊗ Y`. -/
noncomputable def prod (α : Action G X) (β : Action G Y) : Action G (X ⊗ Y) where
  act := lift (lift (fst G (X ⊗ Y)) (snd G (X ⊗ Y) ≫ fst X Y) ≫ α.act)
    (lift (fst G (X ⊗ Y)) (snd G (X ⊗ Y) ≫ snd X Y) ≫ β.act)
  one_act := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.id_comp]
      have h : lift (toUnit (X ⊗ Y) ≫ η[G]) (𝟙 (X ⊗ Y)) ≫
          lift (fst G (X ⊗ Y)) (snd G (X ⊗ Y) ≫ fst X Y) =
          fst X Y ≫ lift (toUnit X ≫ η[G]) (𝟙 X) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [← Category.assoc, h, Category.assoc, α.one_act, Category.comp_id]
    · rw [Category.assoc, lift_snd, Category.id_comp]
      have h : lift (toUnit (X ⊗ Y) ≫ η[G]) (𝟙 (X ⊗ Y)) ≫
          lift (fst G (X ⊗ Y)) (snd G (X ⊗ Y) ≫ snd X Y) =
          snd X Y ≫ lift (toUnit Y ≫ η[G]) (𝟙 Y) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [← Category.assoc, h, Category.assoc, β.one_act, Category.comp_id]
  mul_act := by
    let g₁ : (G ⊗ G) ⊗ (X ⊗ Y) ⟶ G := fst (G ⊗ G) (X ⊗ Y) ≫ fst G G
    let g₂ : (G ⊗ G) ⊗ (X ⊗ Y) ⟶ G := fst (G ⊗ G) (X ⊗ Y) ≫ snd G G
    let x : (G ⊗ G) ⊗ (X ⊗ Y) ⟶ X := snd (G ⊗ G) (X ⊗ Y) ≫ fst X Y
    let y : (G ⊗ G) ⊗ (X ⊗ Y) ⟶ Y := snd (G ⊗ G) (X ⊗ Y) ≫ snd X Y
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.assoc, Category.assoc, lift_fst]
      have hL : (μ[G] ⊗ₘ 𝟙 (X ⊗ Y)) ≫ lift (fst G (X ⊗ Y)) (snd G (X ⊗ Y) ≫ fst X Y) =
          lift (g₁ * g₂) x := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, lift_fst, tensorHom_fst, Hom.mul_def, g₁, g₂]
          congr 1
          apply CartesianMonoidalCategory.hom_ext <;> simp
        · simp [x]
      have hR : (α_ G G (X ⊗ Y)).hom ≫
            (𝟙 G ⊗ₘ lift (lift (fst G (X ⊗ Y)) (snd G (X ⊗ Y) ≫ fst X Y) ≫ α.act)
              (lift (fst G (X ⊗ Y)) (snd G (X ⊗ Y) ≫ snd X Y) ≫ β.act)) ≫
            lift (fst G (X ⊗ Y)) (snd G (X ⊗ Y) ≫ fst X Y) =
          lift g₁ (α.smulPoints g₂ x) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [g₁]
        · simp only [Category.assoc, lift_snd, tensorHom_snd_assoc, lift_fst, smulPoints]
          rw [← Category.assoc, ← Category.assoc]
          congr 1
          apply CartesianMonoidalCategory.hom_ext <;> simp [g₂, x]
      have hR' := congrArg (· ≫ α.act) hR
      simp only [Category.assoc] at hR'
      rw [← Category.assoc, hL, hR']
      exact α.smulPoints_mul g₁ g₂ x
    · rw [Category.assoc, lift_snd, Category.assoc, Category.assoc, lift_snd]
      have hL : (μ[G] ⊗ₘ 𝟙 (X ⊗ Y)) ≫ lift (fst G (X ⊗ Y)) (snd G (X ⊗ Y) ≫ snd X Y) =
          lift (g₁ * g₂) y := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, lift_fst, tensorHom_fst, Hom.mul_def, g₁, g₂]
          congr 1
          apply CartesianMonoidalCategory.hom_ext <;> simp
        · simp [y]
      have hR : (α_ G G (X ⊗ Y)).hom ≫
            (𝟙 G ⊗ₘ lift (lift (fst G (X ⊗ Y)) (snd G (X ⊗ Y) ≫ fst X Y) ≫ α.act)
              (lift (fst G (X ⊗ Y)) (snd G (X ⊗ Y) ≫ snd X Y) ≫ β.act)) ≫
            lift (fst G (X ⊗ Y)) (snd G (X ⊗ Y) ≫ snd X Y) =
          lift g₁ (β.smulPoints g₂ y) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [g₁]
        · simp only [Category.assoc, lift_snd, tensorHom_snd_assoc, smulPoints]
          rw [← Category.assoc, ← Category.assoc]
          congr 1
          apply CartesianMonoidalCategory.hom_ext <;> simp [g₂, y]
      have hR' := congrArg (· ≫ β.act) hR
      simp only [Category.assoc] at hR'
      rw [← Category.assoc, hL, hR']
      exact β.smulPoints_mul g₁ g₂ y

/-- The trivial action of `G` on the terminal object `𝟙_ (Over S)`. -/
noncomputable def trivialUnit (G : Over S) [GrpObj G] : Action G (𝟙_ (Over S)) where
  act := toUnit _
  one_act := toUnit_unique _ _
  mul_act := toUnit_unique _ _

/-- Left translation action of `G` on itself. -/
noncomputable def mulLeft (G : Over S) [GrpObj G] : Action G G where
  act := μ[G]
  one_act := by
    have : lift (toUnit G ≫ η[G]) (𝟙 G) = (λ_ G).inv ≫ (η[G] ▷ G) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [this, Category.assoc, MonObj.one_mul, Iso.inv_hom_id]
  mul_act := by
    simp [MonObj.mul_assoc]

/-- Conjugation action of `G` on itself: `(g, x) ↦ g * x * g⁻¹`. -/
noncomputable def conj (G : Over S) [GrpObj G] : Action G G where
  act := GrpObj.conj G
  one_act := by
    rw [GrpObj.lift_conj_eq_mul_mul_inv]
    change (1 : Points G G) * 𝟙 G * (1 : Points G G)⁻¹ = 𝟙 G
    simp
  mul_act := by
    have hL : (μ[G] ⊗ₘ 𝟙 G) ≫ GrpObj.conj G =
        (fst (G ⊗ G) G ≫ μ[G]) * snd (G ⊗ G) G * (fst (G ⊗ G) G ≫ μ[G])⁻¹ := by
      have : (μ[G] ⊗ₘ 𝟙 G) = lift (fst (G ⊗ G) G ≫ μ[G]) (snd (G ⊗ G) G) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [this, GrpObj.lift_conj_eq_mul_mul_inv]
    have hR : (α_ G G G).hom ≫ (𝟙 G ⊗ₘ GrpObj.conj G) ≫ GrpObj.conj G =
        (fst (G ⊗ G) G ≫ fst G G) *
          ((fst (G ⊗ G) G ≫ snd G G) * snd (G ⊗ G) G * (fst (G ⊗ G) G ≫ snd G G)⁻¹) *
          (fst (G ⊗ G) G ≫ fst G G)⁻¹ := by
      have h1 : (α_ G G G).hom ≫ (𝟙 G ⊗ₘ GrpObj.conj G) =
          lift (fst (G ⊗ G) G ≫ fst G G)
            (lift (fst (G ⊗ G) G ≫ snd G G) (snd (G ⊗ G) G) ≫ GrpObj.conj G) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp only [Category.assoc, lift_snd, tensorHom_snd]
          have h2 : (α_ G G G).hom ≫ snd G (G ⊗ G) =
              lift (fst (G ⊗ G) G ≫ snd G G) (snd (G ⊗ G) G) := by
            apply CartesianMonoidalCategory.hom_ext <;> simp
          rw [← Category.assoc, h2]
      rw [← Category.assoc, h1, GrpObj.lift_conj_eq_mul_mul_inv, GrpObj.lift_conj_eq_mul_mul_inv]
    have hμ : fst (G ⊗ G) G ≫ μ[G] =
        (fst (G ⊗ G) G ≫ fst G G) * (fst (G ⊗ G) G ≫ snd G G) := by
      have : μ[G] = fst G G * snd G G := by
        change μ[G] = lift (fst G G) (snd G G) ≫ μ[G]
        rw [lift_fst_snd, Category.id_comp]
      rw [this, comp_mul]
    rw [hL, hR, hμ]
    group

@[simp]
lemma conj_smulPoints (G : Over S) [GrpObj G] {T : Over S} (g x : Points G T) :
    (Action.conj G).smulPoints g x = g * x * g⁻¹ := by
  simp [Action.conj, smulPoints]

/-- Base change of an algebraic action `Action G X` along `f : S' ⟶ S`. -/
noncomputable def baseChange {S' : Scheme.{u}} (f : S' ⟶ S) (α : Action G X) :
    Action (GroupScheme.baseChange f G) (GroupScheme.baseChange f X) where
  act := Functor.LaxMonoidal.μ (Over.pullback f) G X ≫ (Over.pullback f).map α.act
  one_act := by
    let F := Over.pullback f
    have h1 : lift (toUnit (F.obj X) ≫ η[F.obj G]) (𝟙 (F.obj X)) ≫
        Functor.LaxMonoidal.μ F G X = F.map (lift (toUnit X ≫ η[G]) (𝟙 X)) := by
      rw [← cancel_mono (Functor.Monoidal.μIso F G X).inv]
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, Functor.Monoidal.μIso_inv,
          Functor.Monoidal.μ_δ, Category.comp_id, lift_fst]
        have hδfst : Functor.OplaxMonoidal.δ F G X ≫ fst (F.obj G) (F.obj X) =
            F.map (fst G X) := by
          rw [← cancel_epi (Functor.Monoidal.μIso F G X).hom, Functor.Monoidal.μIso_hom]
          simp [Functor.Monoidal.μ_fst]
        rw [hδfst, ← F.map_comp, lift_fst, F.map_comp]
        have hη : η[F.obj G] = Functor.LaxMonoidal.ε F ≫ F.map η[G] := rfl
        rw [hη, ← Category.assoc]
        congr 1
        rw [← cancel_mono (Functor.Monoidal.εIso F).inv]
        exact toUnit_unique _ _
      · simp only [Category.assoc, Functor.Monoidal.μIso_inv,
          Functor.Monoidal.μ_δ, Category.comp_id, lift_snd]
        have hδsnd : Functor.OplaxMonoidal.δ F G X ≫ snd (F.obj G) (F.obj X) =
            F.map (snd G X) := by
          rw [← cancel_epi (Functor.Monoidal.μIso F G X).hom, Functor.Monoidal.μIso_hom]
          simp [Functor.Monoidal.μ_snd]
        rw [hδsnd, ← F.map_comp, lift_snd, F.map_id]
    rw [← Category.assoc, h1, ← F.map_comp, α.one_act, F.map_id]
  mul_act := by
    let F := Over.pullback f
    have hμG : μ[F.obj G] = Functor.LaxMonoidal.μ F G G ≫ F.map μ[G] := rfl
    have hstep1 : (μ[F.obj G] ⊗ₘ 𝟙 (F.obj X)) =
        (Functor.LaxMonoidal.μ F G G ▷ F.obj X) ≫ (F.map μ[G] ⊗ₘ F.map (𝟙 X)) := by
      rw [hμG, F.map_id, ← MonoidalCategory.tensorHom_id,
        MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
    have hstep2 : (F.map μ[G] ⊗ₘ F.map (𝟙 X)) ≫ Functor.LaxMonoidal.μ F G X =
        Functor.LaxMonoidal.μ F (G ⊗ G) X ≫ F.map (μ[G] ⊗ₘ 𝟙 X) :=
      Functor.LaxMonoidal.μ_natural F μ[G] (𝟙 X)
    have hstep3 : (Functor.LaxMonoidal.μ F G G ▷ F.obj X) ≫ Functor.LaxMonoidal.μ F (G ⊗ G) X ≫
        F.map (α_ G G X).hom =
        (α_ (F.obj G) (F.obj G) (F.obj X)).hom ≫ (F.obj G ◁ Functor.LaxMonoidal.μ F G X) ≫
          Functor.LaxMonoidal.μ F G (G ⊗ X) :=
      Functor.LaxMonoidal.associativity F G G X
    have hstep4 : Functor.LaxMonoidal.μ F G (G ⊗ X) ≫ F.map (𝟙 G ⊗ₘ α.act) =
        (𝟙 (F.obj G) ⊗ₘ F.map α.act) ≫ Functor.LaxMonoidal.μ F G X := by
      rw [← F.map_id G]
      exact (Functor.LaxMonoidal.μ_natural F (𝟙 G) α.act).symm
    have hstep5 : (F.obj G ◁ Functor.LaxMonoidal.μ F G X) ≫ (𝟙 (F.obj G) ⊗ₘ F.map α.act) =
        𝟙 (F.obj G) ⊗ₘ (Functor.LaxMonoidal.μ F G X ≫ F.map α.act) := by
      rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
        Category.comp_id]
    calc (μ[F.obj G] ⊗ₘ 𝟙 (F.obj X)) ≫ Functor.LaxMonoidal.μ F G X ≫ F.map α.act
        = (Functor.LaxMonoidal.μ F G G ▷ F.obj X) ≫
            ((F.map μ[G] ⊗ₘ F.map (𝟙 X)) ≫ Functor.LaxMonoidal.μ F G X) ≫ F.map α.act := by
          rw [hstep1, Category.assoc, Category.assoc]
      _ = (Functor.LaxMonoidal.μ F G G ▷ F.obj X) ≫ Functor.LaxMonoidal.μ F (G ⊗ G) X ≫
            F.map ((μ[G] ⊗ₘ 𝟙 X) ≫ α.act) := by
          rw [hstep2, Category.assoc, ← F.map_comp]
      _ = ((Functor.LaxMonoidal.μ F G G ▷ F.obj X) ≫ Functor.LaxMonoidal.μ F (G ⊗ G) X ≫
            F.map (α_ G G X).hom) ≫ F.map (𝟙 G ⊗ₘ α.act) ≫ F.map α.act := by
          rw [α.mul_act, F.map_comp, F.map_comp, Category.assoc, Category.assoc]
      _ = (α_ (F.obj G) (F.obj G) (F.obj X)).hom ≫ (F.obj G ◁ Functor.LaxMonoidal.μ F G X) ≫
            (Functor.LaxMonoidal.μ F G (G ⊗ X) ≫ F.map (𝟙 G ⊗ₘ α.act)) ≫ F.map α.act := by
          rw [hstep3, Category.assoc, Category.assoc, Category.assoc]
      _ = (α_ (F.obj G) (F.obj G) (F.obj X)).hom ≫
            ((F.obj G ◁ Functor.LaxMonoidal.μ F G X) ≫ (𝟙 (F.obj G) ⊗ₘ F.map α.act)) ≫
            Functor.LaxMonoidal.μ F G X ≫ F.map α.act := by
          rw [hstep4, Category.assoc, Category.assoc]
      _ = (α_ (F.obj G) (F.obj G) (F.obj X)).hom ≫
            (𝟙 (F.obj G) ⊗ₘ (Functor.LaxMonoidal.μ F G X ≫ F.map α.act)) ≫
            Functor.LaxMonoidal.μ F G X ≫ F.map α.act := by
          rw [hstep5]

/-- The `n`-fold Cartesian power `X^n` in `Over S`, used for simultaneous conjugation and
representation schemes. -/
noncomputable def powerObj (X : Over S) : ℕ → Over S
  | 0 => 𝟙_ (Over S)
  | n + 1 => X ⊗ powerObj X n

/-- Projection from `X^n` to its `i`-th coordinate. -/
noncomputable def powerProj (X : Over S) : ∀ {n : ℕ}, Fin n → (powerObj X n ⟶ X)
  | 0, i => Fin.elim0 i
  | _ + 1, i => Fin.cases (fst X (powerObj X _)) (fun j => snd X (powerObj X _) ≫ powerProj X j) i

/-- Simultaneous conjugation action of `G` on `G^n` (`powerObj G n`). -/
noncomputable def conjPow (G : Over S) [GrpObj G] : (n : ℕ) → Action G (powerObj G n)
  | 0 => Action.trivialUnit G
  | n + 1 => (Action.conj G).prod (conjPow G n)

/-- Orbit morphism `g ↦ g • x` for a rational point `x : 𝟙_ (Over S) ⟶ X`. -/
noncomputable def orbitMap (α : Action G X) (x : 𝟙_ (Over S) ⟶ X) : G ⟶ X :=
  lift (𝟙 G) (toUnit G ≫ x) ≫ α.act

@[simp]
lemma comp_orbitMap (α : Action G X) (x : 𝟙_ (Over S) ⟶ X) {T : Over S} (g : Points G T) :
    g ≫ α.orbitMap x = α.smulPoints g (toUnit T ≫ x) := by
  simp [orbitMap, smulPoints, ← Category.assoc, comp_lift,
    toUnit_unique (g ≫ toUnit G) (toUnit T)]

/-- Fixed-point subscheme `X^g` of a rational point `g : kPoints G` acting on `X`:
defined as the equaliser of `x ↦ g • x` and `𝟙 X`. -/
noncomputable def fixedPoints (α : Action G X) (g : kPoints G) : Over S :=
  Limits.equalizer (lift (toUnit X ≫ g) (𝟙 X) ≫ α.act) (𝟙 X)

/-- The canonical inclusion `X^g ⟶ X`. -/
noncomputable def fixedPointsIncl (α : Action G X) (g : kPoints G) :
    α.fixedPoints g ⟶ X :=
  Limits.equalizer.ι (lift (toUnit X ≫ g) (𝟙 X) ≫ α.act) (𝟙 X)

/-- When `X` is separated over `S`, the fixed-point subscheme `X^g ⟶ X` is a closed immersion. -/
instance isClosedImmersion_fixedPointsIncl (α : Action G X) [IsSeparated X.hom] (g : kPoints G) :
    IsClosedImmersion (α.fixedPointsIncl g).left :=
  isClosedImmersion_equaliser_ι_over _ _

/-- The stabiliser subscheme `Stab_G(x)` of a rational point `x : 𝟙_ (Over S) ⟶ X` as an object
over `S`, defined as the equaliser of `orbitMap α x` and the constant map `toUnit G ≫ x`. -/
noncomputable def stabiliserObj (α : Action G X) (x : 𝟙_ (Over S) ⟶ X) : Over S :=
  Limits.equalizer (α.orbitMap x) (toUnit G ≫ x)

/-- The canonical inclusion `Stab_G(x) ⟶ G`. -/
noncomputable def stabiliserIncl (α : Action G X) (x : 𝟙_ (Over S) ⟶ X) :
    α.stabiliserObj x ⟶ G :=
  Limits.equalizer.ι (α.orbitMap x) (toUnit G ≫ x)

/-- When `X` is separated over `S`, `Stab_G(x) ⟶ G` is a closed immersion. -/
instance isClosedImmersion_stabiliserIncl (α : Action G X) [IsSeparated X.hom]
    (x : 𝟙_ (Over S) ⟶ X) :
    IsClosedImmersion (α.stabiliserIncl x).left :=
  isClosedImmersion_equaliser_ι_over _ _

/-- Universal property of `Stab_G(x)` on `T`-points: a `T`-point `g ∈ G(T)` factors through
`Stab_G(x)` if and only if `g • x_T = x_T`. -/
lemma mem_stabiliser_iff (α : Action G X) (x : 𝟙_ (Over S) ⟶ X) {T : Over S} (g : Points G T) :
    (∃ h : T ⟶ α.stabiliserObj x, h ≫ α.stabiliserIncl x = g) ↔
      α.smulPoints g (toUnit T ≫ x) = toUnit T ≫ x := by
  constructor
  · rintro ⟨h, rfl⟩
    dsimp only [stabiliserObj, stabiliserIncl] at h ⊢
    have hc : (h ≫ Limits.equalizer.ι (α.orbitMap x) (toUnit G ≫ x)) ≫ α.orbitMap x =
        (h ≫ Limits.equalizer.ι (α.orbitMap x) (toUnit G ≫ x)) ≫ (toUnit G ≫ x) := by
      rw [Category.assoc, Category.assoc, Limits.equalizer.condition]
    rw [comp_orbitMap, ← Category.assoc,
      toUnit_unique ((h ≫ Limits.equalizer.ι (α.orbitMap x) (toUnit G ≫ x)) ≫ toUnit G)
        (toUnit T)] at hc
    exact hc
  · intro hfix
    have hcond : g ≫ α.orbitMap x = g ≫ (toUnit G ≫ x) := by
      rw [comp_orbitMap, ← Category.assoc, toUnit_unique (g ≫ toUnit G) (toUnit T), hfix]
    exact ⟨Limits.equalizer.lift g hcond, Limits.equalizer.lift_ι g hcond⟩

/-- `Stab_G(x)` is a closed subgroup scheme of `G` whenever `X` is separated over `S`. -/
noncomputable def stabiliser (α : Action G X) [IsSeparated X.hom] (x : 𝟙_ (Over S) ⟶ X) :
    ClosedSubgroupScheme G := by
  let Sx : Over S := α.stabiliserObj x
  let ιx : Sx ⟶ G := α.stabiliserIncl x
  have h1 : η[G] ≫ α.orbitMap x = η[G] ≫ (toUnit G ≫ x) := by
    rw [comp_orbitMap, ← Category.assoc, toUnit_unique (η[G] ≫ toUnit G) (toUnit (𝟙_ (Over S)))]
    have hη : η[G] = (1 : Points G (𝟙_ (Over S))) := (kPoints_one G).symm
    rw [hη]
    exact α.smulPoints_one _
  let oneSx : 𝟙_ (Over S) ⟶ Sx := Limits.equalizer.lift η[G] h1
  have hmul : ((ιx ⊗ₘ ιx) ≫ μ[G]) ≫ α.orbitMap x =
      ((ιx ⊗ₘ ιx) ≫ μ[G]) ≫ (toUnit G ≫ x) := by
    rw [comp_orbitMap, ← Category.assoc,
      toUnit_unique (((ιx ⊗ₘ ιx) ≫ μ[G]) ≫ toUnit G) (toUnit (Sx ⊗ Sx))]
    have heq : (ιx ⊗ₘ ιx) ≫ μ[G] = (fst Sx Sx ≫ ιx) * (snd Sx Sx ≫ ιx) := by
      change (ιx ⊗ₘ ιx) ≫ μ[G] = lift (fst Sx Sx ≫ ιx) (snd Sx Sx ≫ ιx) ≫ μ[G]
      congr 1
    rw [heq, α.smulPoints_mul]
    have hfix₁ : α.smulPoints (fst Sx Sx ≫ ιx) (toUnit (Sx ⊗ Sx) ≫ x) =
        toUnit (Sx ⊗ Sx) ≫ x :=
      (α.mem_stabiliser_iff x _).mp ⟨fst Sx Sx, rfl⟩
    have hfix₂ : α.smulPoints (snd Sx Sx ≫ ιx) (toUnit (Sx ⊗ Sx) ≫ x) =
        toUnit (Sx ⊗ Sx) ≫ x :=
      (α.mem_stabiliser_iff x _).mp ⟨snd Sx Sx, rfl⟩
    rw [hfix₂, hfix₁]
  let mulSx : Sx ⊗ Sx ⟶ Sx := Limits.equalizer.lift ((ιx ⊗ₘ ιx) ≫ μ[G]) hmul
  have hinv : (ιx ≫ ι[G]) ≫ α.orbitMap x = (ιx ≫ ι[G]) ≫ (toUnit G ≫ x) := by
    rw [comp_orbitMap, ← Category.assoc, toUnit_unique ((ιx ≫ ι[G]) ≫ toUnit G) (toUnit Sx)]
    have hfix : α.smulPoints ιx (toUnit Sx ≫ x) = toUnit Sx ≫ x :=
      (α.mem_stabiliser_iff x ιx).mp ⟨𝟙 Sx, Category.id_comp _⟩
    have hinv_eq : ιx ≫ ι[G] = ιx⁻¹ := rfl
    rw [hinv_eq]
    calc α.smulPoints ιx⁻¹ (toUnit Sx ≫ x)
        = α.smulPoints ιx⁻¹ (α.smulPoints ιx (toUnit Sx ≫ x)) := by rw [hfix]
      _ = α.smulPoints (ιx⁻¹ * ιx) (toUnit Sx ≫ x) := (α.smulPoints_mul _ _ _).symm
      _ = α.smulPoints 1 (toUnit Sx ≫ x) := by rw [inv_mul_cancel]
      _ = toUnit Sx ≫ x := α.smulPoints_one _
  let invSx : Sx ⟶ Sx := Limits.equalizer.lift (ιx ≫ ι[G]) hinv
  have hmono : Mono ιx := Limits.equalizer.ι_mono
  have hmul_ι : mulSx ≫ ιx = (ιx ⊗ₘ ιx) ≫ μ[G] := Limits.equalizer.lift_ι _ _
  have hone_ι : oneSx ≫ ιx = η[G] := Limits.equalizer.lift_ι _ _
  have hinv_ι : invSx ≫ ιx = ιx ≫ ι[G] := Limits.equalizer.lift_ι _ _
  let grpSx : GrpObj Sx :=
    { one := oneSx
      mul := mulSx
      one_mul := by
        rw [← cancel_mono ιx, Category.assoc, hmul_ι, ← Category.assoc]
        have h : (oneSx ▷ Sx) ≫ (ιx ⊗ₘ ιx) = (𝟙 _ ⊗ₘ ιx) ≫ (η[G] ▷ G) := by
          rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.tensorHom_id,
            MonoidalCategory.tensorHom_comp_tensorHom,
            MonoidalCategory.tensorHom_comp_tensorHom]
          simp only [hone_ι, Category.id_comp, Category.comp_id]
        rw [h, Category.assoc, MonObj.one_mul, MonoidalCategory.id_tensorHom,
          MonoidalCategory.leftUnitor_naturality]
      mul_one := by
        rw [← cancel_mono ιx, Category.assoc, hmul_ι, ← Category.assoc]
        have h : (Sx ◁ oneSx) ≫ (ιx ⊗ₘ ιx) = (ιx ⊗ₘ 𝟙 _) ≫ (G ◁ η[G]) := by
          rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom,
            MonoidalCategory.tensorHom_comp_tensorHom,
            MonoidalCategory.tensorHom_comp_tensorHom]
          simp only [hone_ι, Category.id_comp, Category.comp_id]
        rw [h, Category.assoc, MonObj.mul_one, MonoidalCategory.tensorHom_id,
          MonoidalCategory.rightUnitor_naturality]
      mul_assoc := by
        rw [← cancel_mono ιx, Category.assoc, hmul_ι, Category.assoc, Category.assoc, hmul_ι]
        have hL : (mulSx ▷ Sx) ≫ (ιx ⊗ₘ ιx) = ((ιx ⊗ₘ ιx) ⊗ₘ ιx) ≫ (μ[G] ▷ G) := by
          rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.tensorHom_id,
            MonoidalCategory.tensorHom_comp_tensorHom,
            MonoidalCategory.tensorHom_comp_tensorHom,
            hmul_ι, Category.id_comp, Category.comp_id]
        have hR : (α_ Sx Sx Sx).hom ≫ (Sx ◁ mulSx) ≫ (ιx ⊗ₘ ιx) =
            ((ιx ⊗ₘ ιx) ⊗ₘ ιx) ≫ (α_ G G G).hom ≫ (G ◁ μ[G]) := by
          have hR1 : (Sx ◁ mulSx) ≫ (ιx ⊗ₘ ιx) = (ιx ⊗ₘ (ιx ⊗ₘ ιx)) ≫ (G ◁ μ[G]) := by
            rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom,
              MonoidalCategory.tensorHom_comp_tensorHom,
              MonoidalCategory.tensorHom_comp_tensorHom,
              hmul_ι, Category.id_comp, Category.comp_id]
          rw [hR1, ← Category.assoc, ← MonoidalCategory.associator_naturality, Category.assoc]
        rw [← Category.assoc, hL, Category.assoc, MonObj.mul_assoc,
          ← Category.assoc, ← Category.assoc]
        calc (((ιx ⊗ₘ ιx) ⊗ₘ ιx) ≫ (α_ G G G).hom) ≫ (G ◁ μ[G]) ≫ μ[G]
            = (((ιx ⊗ₘ ιx) ⊗ₘ ιx) ≫ (α_ G G G).hom ≫ (G ◁ μ[G])) ≫ μ[G] := by
              simp [Category.assoc]
          _ = ((α_ Sx Sx Sx).hom ≫ (Sx ◁ mulSx) ≫ (ιx ⊗ₘ ιx)) ≫ μ[G] := by rw [← hR]
          _ = (α_ Sx Sx Sx).hom ≫ (Sx ◁ mulSx) ≫ (ιx ⊗ₘ ιx) ≫ μ[G] := by simp [Category.assoc]
      inv := invSx
      left_inv := by
        rw [← cancel_mono ιx, Category.assoc, hmul_ι, Category.assoc, hone_ι]
        have h : lift invSx (𝟙 Sx) ≫ (ιx ⊗ₘ ιx) = ιx ≫ lift ι[G] (𝟙 G) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [hinv_ι]
        rw [← Category.assoc, h, Category.assoc, GrpObj.left_inv, ← Category.assoc,
          toUnit_unique (ιx ≫ toUnit G) (toUnit Sx)]
      right_inv := by
        rw [← cancel_mono ιx, Category.assoc, hmul_ι, Category.assoc, hone_ι]
        have h : lift (𝟙 Sx) invSx ≫ (ιx ⊗ₘ ιx) = ιx ≫ lift (𝟙 G) ι[G] := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [hinv_ι]
        rw [← Category.assoc, h, Category.assoc, GrpObj.right_inv, ← Category.assoc,
          toUnit_unique (ιx ≫ toUnit G) (toUnit Sx)] }
  exact
    { carrier := Sx
      grp := grpSx
      incl := ιx
      isMonHom := { one_hom := hone_ι, mul_hom := hmul_ι }
      isClosedImmersion := inferInstance }

/-- Functor-of-points characterisation of `Action.stabiliser α x`:
`g ∈ (stabiliser α x)(T) ↔ g • x_T = x_T`. -/
lemma mem_stabiliser_pointsSubgroup_iff (α : Action G X) [IsSeparated X.hom]
    (x : 𝟙_ (Over S) ⟶ X) (T : Over S) (g : Points G T) :
    g ∈ (α.stabiliser x).pointsSubgroup T ↔ α.smulPoints g (toUnit T ≫ x) = toUnit T ≫ x :=
  α.mem_stabiliser_iff x g

end Action

section RepresentationSchemes

variable {G : Over S} [GrpObj G]

/-- A group word in `n` generators, represented as a list of `(generator index, exponent : ℤ)`. -/
abbrev GroupWord (n : ℕ) := List (Fin n × ℤ)

/-- Evaluation of a group word `w : GroupWord n` as a morphism `G^n ⟶ G`. -/
noncomputable def evalWord (G : Over S) [GrpObj G] {n : ℕ} :
    GroupWord n → (Action.powerObj G n ⟶ G)
  | [] => toUnit (Action.powerObj G n) ≫ η[G]
  | (i, k) :: ws => ((Action.powerProj G i) ^ k) * evalWord G ws

/-- A single relation `w = 1` cuts out a closed subscheme of `G^n` (when `G` is separated over
`S`): the equaliser of `evalWord G w` and the constant identity morphism `toUnit _ ≫ η[G]`. -/
noncomputable def relationSubscheme (G : Over S) [GrpObj G] {n : ℕ} (w : GroupWord n) :
    Over S :=
  Limits.equalizer (evalWord G w) (toUnit (Action.powerObj G n) ≫ η[G])

/-- The canonical inclusion of a single relation subscheme into `G^n`. -/
noncomputable def relationSubschemeIncl (G : Over S) [GrpObj G] {n : ℕ} (w : GroupWord n) :
    relationSubscheme G w ⟶ Action.powerObj G n :=
  Limits.equalizer.ι (evalWord G w) (toUnit (Action.powerObj G n) ≫ η[G])

instance isClosedImmersion_relationSubschemeIncl (G : Over S) [GrpObj G] [IsSeparated G.hom]
    {n : ℕ} (w : GroupWord n) :
    IsClosedImmersion (relationSubschemeIncl G w).left :=
  isClosedImmersion_equaliser_ι_over _ _

/-- Auxiliary construction for `repScheme`: an iterated pullback of the relation subschemes
`{w = 1} ⊆ G^n`, one for each relator `w` in the list, together with its morphism to `G^n`. (It is
intended to model `Hom(⟨x₁,...,xₙ | w₁,...,wᵣ⟩, G)`; that its functor of points is the set of
relator-satisfying `n`-tuples is not proved here.) -/
noncomputable def repSchemePair (G : Over S) [GrpObj G] {n : ℕ} :
    List (GroupWord n) → Σ R : Over S, (R ⟶ Action.powerObj G n)
  | [] => ⟨Action.powerObj G n, 𝟙 _⟩
  | w :: ws =>
    let tail := repSchemePair G ws
    ⟨Limits.pullback (relationSubschemeIncl G w) tail.2,
      Limits.pullback.fst (relationSubschemeIncl G w) tail.2 ≫ relationSubschemeIncl G w⟩

/-- The representation scheme `Hom(Γ, G)` for `Γ = ⟨x₁,...,xₙ | rels⟩`, as an `S`-scheme: the
iterated pullback of the relation subschemes of `G^n` (see `repSchemePair`). -/
noncomputable abbrev repScheme (G : Over S) [GrpObj G] {n : ℕ} (rels : List (GroupWord n)) :
    Over S :=
  (repSchemePair G rels).1

/-- The canonical morphism `Hom(Γ, G) ⟶ G^n` (a closed immersion when `G` is separated, see
`isClosedImmersion_repSchemeIncl`). -/
noncomputable abbrev repSchemeIncl (G : Over S) [GrpObj G] {n : ℕ} (rels : List (GroupWord n)) :
    repScheme G rels ⟶ Action.powerObj G n :=
  (repSchemePair G rels).2

/-- When `G` is separated over `S`, the representation scheme `Hom(Γ, G)` is a closed subscheme
of `G^n`. -/
lemma isClosedImmersion_repSchemeIncl (G : Over S) [GrpObj G] [IsSeparated G.hom] {n : ℕ} :
    ∀ rels : List (GroupWord n), IsClosedImmersion (repSchemeIncl G rels).left
  | [] => by
    change IsClosedImmersion (𝟙 (Action.powerObj G n).left)
    infer_instance
  | w :: ws => by
    have ih : IsClosedImmersion (repSchemeIncl G ws).left :=
      isClosedImmersion_repSchemeIncl G ws
    have hpb : IsPullback (Limits.pullback.fst (relationSubschemeIncl G w) (repSchemeIncl G ws)).left
        (Limits.pullback.snd (relationSubschemeIncl G w) (repSchemeIncl G ws)).left
        (relationSubschemeIncl G w).left (repSchemeIncl G ws).left :=
      (IsPullback.of_hasPullback _ _).map (Over.forget S)
    have : IsClosedImmersion
        (Limits.pullback.fst (relationSubschemeIncl G w) (repSchemeIncl G ws)).left :=
      MorphismProperty.of_isPullback hpb.flip ih
    change IsClosedImmersion
      ((Limits.pullback.fst (relationSubschemeIncl G w) (repSchemeIncl G ws)).left ≫
        (relationSubschemeIncl G w).left)
    infer_instance

/-- The triangle group relators for `Δ(a, b, c) = ⟨x, y, z | x^a = y^b = z^c = x y z = 1⟩`. -/
def triangleRelators (a b c : ℤ) : List (GroupWord 3) :=
  [ [(0, a)],
    [(1, b)],
    [(2, c)],
    [(0, 1), (1, 1), (2, 1)] ]

/-- The triangle group representation scheme `Hom(Δ(a, b, c), G)` inside `G³`, defined by the
relators `x^a, y^b, z^c, xyz` (see `repScheme`), over any base scheme `S`. -/
noncomputable abbrev triangleRepScheme (G : Over S) [GrpObj G] (a b c : ℤ) : Over S :=
  repScheme G (triangleRelators a b c)

end RepresentationSchemes

end GroupScheme

end AlgebraicGeometry
