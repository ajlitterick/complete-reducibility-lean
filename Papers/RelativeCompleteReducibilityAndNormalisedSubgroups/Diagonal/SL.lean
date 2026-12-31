import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.ProjectedTest

/-! # The multiplicity-space action and tensor product in Example 3.10(2) -/

open AlgebraicGeometry
open LinearMap Submodule
universe u v w t

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal

open ClassicalGroups

noncomputable section

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]
  {X : Type w} [AddCommGroup X] [Module k X] {Γ : Type t} [Group Γ]

open TensorProduct

abbrev SL₂ (k : Type u) [Field k] := Matrix.SpecialLinearGroup (Fin 2) k

def matrixAction (g : SL₂ k) : W × W → W × W :=
  blocks (g.val 0 0) (g.val 0 1) (g.val 1 0) (g.val 1 1)

lemma matrixAction_one (z : W × W) : matrixAction (1 : SL₂ k) z = z := by
  simp [matrixAction, blocks]

lemma matrixAction_mul (g h : SL₂ k) (z : W × W) :
    matrixAction (g*h) z = matrixAction g (matrixAction h z) := by
  simp [matrixAction, blocks, Matrix.mul_apply, Fin.sum_univ_two, add_smul, smul_add,
    mul_smul, add_add_add_comm]

/-- The natural SL₂ action on the multiplicity space. -/
def multiplicity (W : Type v) [AddCommGroup W] [Module k W] :
    SL₂ k →* ((W × W) ≃ₗ[k] (W × W)) where
  toFun g :=
    { toFun := matrixAction g
      invFun := matrixAction g⁻¹
      left_inv := fun z => by rw [← matrixAction_mul, inv_mul_cancel, matrixAction_one]
      right_inv := fun z => by rw [← matrixAction_mul, mul_inv_cancel, matrixAction_one]
      map_add' := fun x y => by simp [matrixAction, blocks, smul_add, add_add_add_comm]
      map_smul' := fun a z => by
        simp [matrixAction, blocks, smul_add, smul_comm a] }
  map_one' := LinearEquiv.ext matrixAction_one
  map_mul' g h := LinearEquiv.ext (matrixAction_mul g h)

@[simp] lemma multiplicity_apply (g : SL₂ k) (z : W × W) :
    multiplicity W g z = blocks (g.val 0 0) (g.val 0 1) (g.val 1 0) (g.val 1 1) z := rfl

lemma multiplicity_injective [Nontrivial W] : Function.Injective (multiplicity W (k := k)) := by
  intro g h he
  obtain ⟨x,hx⟩ := exists_ne (0 : W)
  have hl := DFunLike.congr_fun he (x,0)
  have hr := DFunLike.congr_fun he (0,x)
  simp [blocks] at hl hr
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact smul_left_injective k hx hl.1
  · exact smul_left_injective k hx hr.1
  · exact smul_left_injective k hx hl.2
  · exact smul_left_injective k hx hr.2

namespace Frame

variable {D : ClassicalForm k W} {hd : D.B.Nondegenerate} (F : Frame hd)

/-- The centralising SL₂ in the original coordinates. -/
def slAction : SL₂ k →* ((W × W) ≃ₗ[k] (W × W)) :=
  (rebase F.e).toMonoidHom.comp (multiplicity W)

lemma slAction_injective [Nontrivial W] : Function.Injective F.slAction :=
  (rebase F.e).injective.comp multiplicity_injective

lemma slAction_eq (g : SL₂ k) (z : W × W) :
    F.slAction g (F.e z) = F.e (multiplicity W g z) := by
  change F.e (multiplicity W g (F.e.symm (F.e z))) = _
  rw [F.e.symm_apply_apply]

def tensor : W ⊗[k] (k × k) ≃ₗ[k] (W × W) :=
  (TensorProduct.prodRight k k W k k).trans
    (((TensorProduct.rid k W).prodCongr (TensorProduct.rid k W)).trans F.e)

lemma tensor_pure (x : W) (v : k × k) :
    F.tensor (x ⊗ₜ[k] v) = F.e (v.1 • x,v.2 • x) := by simp [tensor]

/-- Joint action of the projected group and its centraliser on pure
tensors, with the second factor the natural two-dimensional SL₂-module. -/
theorem tensor_action (ρ : Representation k Γ W) (g : Γ) (h : SL₂ k) (x : W) (v : k × k) :
    (action (F.projected ρ) g * F.slAction h) (F.tensor (x ⊗ₜ[k] v)) =
      F.tensor ((ρ g x) ⊗ₜ[k] multiplicity k h v) := by
  rw [mul_apply_eq_comp, F.tensor_pure, F.slAction_eq, action_apply, F.projected_action,
    F.tensor_pure]
  simp [blocks, add_smul, mul_smul]

end Frame

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal
