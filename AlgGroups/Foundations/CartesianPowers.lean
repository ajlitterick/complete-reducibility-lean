import AlgGroups.Foundations.Action

/-! # Points of finite Cartesian powers under simultaneous conjugation -/

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.Action

variable {S : Scheme.{u}} {X Y G T : Over S} [GrpObj G] {n : ℕ}

private noncomputable def assemble (X T : Over S) :
    ∀ n : ℕ, (Fin n → (T ⟶ X)) → (T ⟶ powerObj X n)
  | 0, _ => toUnit T
  | n + 1, x => lift (x 0) (assemble X T n fun i => x i.succ)

private theorem assemble_proj (x : Fin n → (T ⟶ X)) (i : Fin n) :
    assemble X T n x ≫ powerProj X i = x i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact lift_fst _ _
    | succ i =>
      change lift (x 0) (assemble X T n fun j => x j.succ) ≫
        snd X (powerObj X n) ≫ powerProj X i = _
      rw [← Category.assoc,lift_snd]
      exact ih _ _

private theorem power_ext {x y : T ⟶ powerObj X n}
    (h : ∀ i : Fin n, x ≫ powerProj X i = y ≫ powerProj X i) : x = y := by
  induction n with
  | zero => exact toUnit_unique _ _
  | succ n ih =>
    change T ⟶ X ⊗ powerObj X n at x y
    apply CartesianMonoidalCategory.hom_ext
    · exact h 0
    · apply ih
      intro i
      rw [Category.assoc,Category.assoc]
      exact h i.succ

/-- Points of the n-fold product are n-tuples of points. -/
noncomputable def powerPointsEquiv (X T : Over S) (n : ℕ) :
    (T ⟶ powerObj X n) ≃ (Fin n → (T ⟶ X)) where
  toFun x i := x ≫ powerProj X i
  invFun := assemble X T n
  left_inv _ := power_ext fun i => assemble_proj _ i
  right_inv v := funext (assemble_proj v)

private theorem prod_smul_fst (α : Action G X) (β : Action G Y)
    (g : Points G T) (z : T ⟶ X ⊗ Y) :
    (α.prod β).smulPoints g z ≫ fst X Y = α.smulPoints g (z ≫ fst X Y) := by
  simp only [smulPoints,prod,Category.assoc,lift_fst]
  rw [← Category.assoc,comp_lift,lift_fst,lift_snd_assoc]

private theorem prod_smul_snd (α : Action G X) (β : Action G Y)
    (g : Points G T) (z : T ⟶ X ⊗ Y) :
    (α.prod β).smulPoints g z ≫ snd X Y = β.smulPoints g (z ≫ snd X Y) := by
  simp only [smulPoints,prod,Category.assoc,lift_snd]
  rw [← Category.assoc,comp_lift,lift_fst,lift_snd_assoc]

/-- Each coordinate is conjugated by the same group element. -/
theorem conjPow_smul_proj (g : Points G T) (x : T ⟶ powerObj G n) (i : Fin n) :
    (conjPow G n).smulPoints g x ≫ powerProj G i =
      g * (x ≫ powerProj G i) * g⁻¹ := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    change T ⟶ G ⊗ powerObj G n at x
    cases i using Fin.cases with
    | zero =>
      exact (prod_smul_fst (conj G) (conjPow G n) g x).trans (conj_smulPoints _ _ _)
    | succ i =>
      change ((conj G).prod (conjPow G n)).smulPoints g x ≫
        snd G (powerObj G n) ≫ powerProj G i =
          g * (x ≫ snd G (powerObj G n) ≫ powerProj G i) * g⁻¹
      rw [← Category.assoc,prod_smul_snd,ih,Category.assoc]

end AlgebraicGeometry.GroupScheme.Action
