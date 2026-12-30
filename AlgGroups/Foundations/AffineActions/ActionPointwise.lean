import AlgGroups.Foundations.AffineActions.ActAlg

/-! # Constructing scheme actions by their pointwise laws -/

open AlgebraicGeometry AlgebraicGeometry.GroupScheme WithConv
open CategoryTheory
open scoped TensorProduct MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.Action

open CartesianMonoidalCategory

variable {S : Scheme.{u}} {G X : Over S} [GrpObj G]

/-- Check a regular operation on all test schemes. -/
noncomputable def ofPointwise (a : G ⊗ X ⟶ X)
    (one : ∀ {T : Over S} (x : T ⟶ X), lift (1 : Points G T) x ≫ a = x)
    (mul : ∀ {T : Over S} (g h : Points G T) (x : T ⟶ X),
      lift (g*h) x ≫ a = lift g (lift h x ≫ a) ≫ a) :
    Action G X where
  act := a
  one_act := one _
  mul_act := by
    let g : Points G ((G ⊗ G) ⊗ X) := fst (G ⊗ G) X ≫ fst G G
    let h : Points G ((G ⊗ G) ⊗ X) := fst (G ⊗ G) X ≫ snd G G
    let x : (G ⊗ G) ⊗ X ⟶ X := snd (G ⊗ G) X
    have hl : (μ[G] ⊗ₘ 𝟙 X) = lift (g*h) x := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [tensorHom_fst,lift_fst,Hom.mul_def,g,h]
        congr 1
        apply CartesianMonoidalCategory.hom_ext <;> simp
      · simp [x]
    have hr : (α_ G G X).hom ≫ (𝟙 G ⊗ₘ a) = lift g (lift h x ≫ a) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [g]
      simp only [Category.assoc,lift_snd,tensorHom_snd]
      rw [← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext <;> simp [h,x]
    rw [hl,← Category.assoc,hr,mul]

end AlgebraicGeometry.GroupScheme.Action
