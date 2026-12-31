import AlgGroups.Foundations.Action
import AlgGroups.Structure.Dynamic.Dynamic

/-! # Cocharacter limits on schemes with a group action

The orbit map from the punctured affine line extends over zero.
The target scheme need not be affine.
-/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.Action

variable {k : Type u} [Field k] {G X : Over (Spec ↧k)} [GrpObj G]

/-- The limit of c acting on x is y if the orbit morphism extends to
the affine line with value y at the origin. -/
def HasCocharacterLimit (α : Action G X) (c : Cocharacter k G)
    (x y : baseSpec k ⟶ X) : Prop :=
  ∃ f : A1Scheme k ⟶ X,
    gmToA1 k ≫ f = α.smulPoints c.hom (gmProj k ≫ x) ∧ a1Zero k ≫ f = y

variable {α : Action G X} {c : Cocharacter k G} {x y : baseSpec k ⟶ X}

/-- Translate a limiting curve by g and conjugate the testing cocharacter. -/
theorem HasCocharacterLimit.conj (h : α.HasCocharacterLimit c x y)
    (g : Points G (baseSpec k)) :
    α.HasCocharacterLimit (Cocharacter.conj k ((baseSpecIsoUnit k).inv ≫ g) c)
      (α.smulPoints g x) (α.smulPoints g y) := by
  obtain ⟨f,hf,rfl⟩ := h
  refine ⟨α.smulPoints (a1Proj k ≫ g) f,?_,?_⟩
  · have hg : gmProj k =
        CartesianMonoidalCategory.toUnit (Gm k) ≫ (baseSpecIsoUnit k).inv := by
      rw [← cancel_mono (baseSpecIsoUnit k).hom]
      exact CartesianMonoidalCategory.toUnit_unique _ _
    have hc : (Cocharacter.conj k ((baseSpecIsoUnit k).inv ≫ g) c).hom =
        (gmProj k ≫ g) * c.hom * (gmProj k ≫ g)⁻¹ := by
      change c.hom ≫ conjBy ((baseSpecIsoUnit k).inv ≫ g) = _
      rw [comp_conjBy,hg,Category.assoc]
    rw [comp_smulPoints,← Category.assoc,gmToA1_comp_a1Proj,hf,comp_smulPoints,hc,
      ← smulPoints_mul,← smulPoints_mul,inv_mul_cancel_right]
  · rw [comp_smulPoints,← Category.assoc,a1Zero_comp_a1Proj,Category.id_comp]

end AlgebraicGeometry.GroupScheme.Action
