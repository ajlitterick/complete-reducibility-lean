import Papers.OnRelativeCompleteReducibility.G2.Roots.LieColumns

/-! # Reading off the twelve weights from the tangent vectors -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme AlgebraicGeometry.GroupScheme.«GL»
open scoped MonoidalCategory MonObj

universe u

namespace SplitG2

variable {k : Type u} [Field k]

abbrev Lattice := Fin 2 → ℤ

def direction : Fin 6 → Direction :=
  ![.longA,.longB,.longC,.short0,.short1,.short2]

def signedIndex (neg : Bool) (i : Fin 7) : Fin 7 := if neg then i.rev else i

def rootRow (a : Fin 6) (neg : Bool) : Fin 7 := signedIndex neg (![0,0,1,3,3,3] a)

def rootCol (a : Fin 6) (neg : Bool) : Fin 7 := signedIndex neg (![5,4,2,6,5,4] a)

def rootCoord (a : Fin 6) (neg : Bool) : Lattice :=
  sevenWeights (rootRow a neg) - sevenWeights (rootCol a neg)

/-- The positive list in this order is
(1,1), (2,-1), (-1,2), (1,0), (0,1), (1,-1). -/
def Phi : Set Lattice := {v | ∃ a neg, v = rootCoord a neg}

instance (v : Lattice) : Decidable (v ∈ Phi) :=
  inferInstanceAs (Decidable (∃ a neg, v = rootCoord a neg))

lemma rootCoord_ne : ∀ a neg, rootCoord a neg ≠ 0 := by decide

set_option maxHeartbeats 700000 in
lemma diff_mem : ∀ i j : Fin 7, i ≠ j → i ≠ j.rev → sevenWeights i - sevenWeights j ∈ Phi := by
  decide

lemma rootCurve_entry (a : Fin 6) (neg : Bool) :
    rootCurve k (direction a) neg (rootRow a neg) (rootCol a neg) = Polynomial.X := by
  fin_cases a <;> cases neg <;> simp [rootCurve,rootMatrix,rootOp,positive,reverseOp_apply,
    swapAB_apply,rootRow,rootCol,signedIndex,Fin.rev,direction,longFirst_apply,
    longSecond_apply,up_apply,shortA_apply,shortB_apply,shortC_apply]

lemma root_entry [IsAlgClosed k] (a : Fin 6) (neg : Bool) :
    ∃ X, InLieOf (formIdeal k) X ∧ X (rootRow a neg) (rootCol a neg) = 1 := by
  refine ⟨_,inLieOf_curve (rootCurve_in (k := k) (direction a) neg),?_⟩
  simp only [Matrix.of_apply,rootCurve_entry,Polynomial.derivative_X,Polynomial.eval_one]

lemma lie_diff_mem {X : Matrix (Fin 7) (Fin 7) k} (h : InLieOf (formIdeal k) X)
    (i j : Fin 7) (hij : sevenWeights i - sevenWeights j ≠ 0) (hne : X i j ≠ 0) :
    sevenWeights i - sevenWeights j ∈ Phi := by
  have he : i ≠ j := fun h => hij (by rw [h,sub_self])
  apply diff_mem i j he
  rintro rfl
  exact hne (lie_anti_diagonal h j (by rintro rfl; exact he rfl))

end SplitG2
