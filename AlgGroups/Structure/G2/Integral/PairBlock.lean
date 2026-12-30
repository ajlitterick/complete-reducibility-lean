import AlgGroups.Structure.G2.Integral.LocalFrame
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-! # The determinant-one subgroup fixing the two end vectors -/

open Matrix

namespace SplitG2

variable {R : Type*} [CommRing R] {g : Transform R}

lemma FixesEnds.inv (h : FixesEnds g) : FixesEnds g⁻¹ :=
  ⟨h.toPreserves.inv, inverse_sends h.first, inverse_sends h.last⟩

def pairStabilizer (R : Type*) [CommRing R] : Subgroup (Transform R) where
  carrier := {g | FixesEnds g}
  one_mem' := ⟨preserves_refl,rfl,rfl⟩
  mul_mem' := fun hx hy => FixesEnds.mul hx hy
  inv_mem' := fun hx => FixesEnds.inv hx

lemma FixesEnds.eq_of_columns {u : Transform R} (hu : FixesEnds u) (hg : FixesEnds g)
    (h1 : u (unitAxis R 1) = g (unitAxis R 1)) (h2 : u (unitAxis R 2) = g (unitAxis R 2)) :
    u = g := by
  apply inv_mul_eq_one.mp
  apply (hu.inv.mul hg).eq_one
  · rw [mul_apply_eq_comp,← h1]
    exact u.symm_apply_apply _
  · rw [mul_apply_eq_comp,← h2]
    exact u.symm_apply_apply _

def blockAction (M : Matrix (Fin 2) (Fin 2) R) (x : V R) : V R :=
  ![x 0, M 0 0*x 1+M 0 1*x 2, M 1 0*x 1+M 1 1*x 2, x 3,
    M 0 0*x 4-M 0 1*x 5, M 1 1*x 5-M 1 0*x 4, x 6]

lemma blockAction_one (x : V R) : blockAction 1 x = x := by
  ext i
  fin_cases i <;> simp [blockAction]

lemma blockAction_mul (M N : Matrix (Fin 2) (Fin 2) R) (x : V R) :
    blockAction (M*N) x = blockAction M (blockAction N x) := by
  ext i
  fin_cases i <;> simp [blockAction,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

lemma blockAction_quad (M : Matrix (Fin 2) (Fin 2) R) (x : V R) :
    q (blockAction M x) = x 3 ^ 2 + x 0*x 6 + M.det * (x 5*x 1 + x 4*x 2) := by
  simp [q,blockAction,Matrix.det_fin_two]
  ring

set_option maxHeartbeats 1200000 in
lemma blockAction_tri (M : Matrix (Fin 2) (Fin 2) R) (x y z : V R) :
    f (blockAction M x) (blockAction M y) (blockAction M z) =
      volume 3 0 6 x y z + M.det * (f x y z - volume 3 0 6 x y z) := by
  simp [f,volume,blockAction,Matrix.det_fin_two]
  ring

variable (M N : SpecialLinearGroup (Fin 2) R)

def blockEquiv : Transform R where
  toFun := blockAction M
  invFun := blockAction (M⁻¹ : SpecialLinearGroup (Fin 2) R)
  left_inv x := by rw [← blockAction_mul,← SpecialLinearGroup.coe_mul,inv_mul_cancel,
    SpecialLinearGroup.coe_one,blockAction_one]
  right_inv x := by rw [← blockAction_mul,← SpecialLinearGroup.coe_mul,mul_inv_cancel,
    SpecialLinearGroup.coe_one,blockAction_one]
  map_add' x y := by ext i; fin_cases i <;> simp [blockAction] <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp [blockAction] <;> ring

lemma blockEquiv_apply (x : V R) : blockEquiv M x = blockAction M x := rfl

lemma fixesEnds_block : FixesEnds (blockEquiv M) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro x
    rw [blockEquiv_apply,blockAction_quad,SpecialLinearGroup.det_coe,one_mul, q]
    simp only [add_assoc]
  · intro x y z
    rw [blockEquiv_apply,blockEquiv_apply,blockEquiv_apply,blockAction_tri,
      SpecialLinearGroup.det_coe,one_mul,add_sub_cancel]
  · ext i
    fin_cases i <;> simp [blockEquiv_apply,blockAction,unitAxis]
  · ext i
    fin_cases i <;> simp [blockEquiv_apply,blockAction,unitAxis]

variable (R) in
def pairBlock : SpecialLinearGroup (Fin 2) R →* pairStabilizer R where
  toFun M := ⟨blockEquiv M,fixesEnds_block M⟩
  map_one' := Subtype.ext (LinearEquiv.ext (fun x => blockAction_one x))
  map_mul' M N := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    change blockAction (↑(M*N) : Matrix (Fin 2) (Fin 2) R) x =
      blockAction M (blockAction N x)
    rw [SpecialLinearGroup.coe_mul,blockAction_mul]

end SplitG2
