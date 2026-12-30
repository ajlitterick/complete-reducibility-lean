import AlgGroups.Structure.G2.Integral.CellNaturality
import AlgGroups.Foundations.Algebra.PrincipalOpenPoints
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.DeriveFintype

/-! # A coordinate ring for twelve affine and two invertible parameters -/

open MvPolynomial

namespace SplitG2

inductive CellIndex where
  | a
  | left (i : Fin 5)
  | right (i : Fin 5)
  | b
  | c
  | d
  deriving DecidableEq, Fintype

theorem cellIndex_card : Fintype.card CellIndex = 14 := by decide +kernel

variable {R T : Type*} [CommRing R] [CommRing T]

def cellValues (z : CellData T) : CellIndex → T
  | .a => z.1
  | .left i => z.2.1 i
  | .right i => z.2.2.1 i
  | .b => z.2.2.2.1
  | .c => z.2.2.2.2.1
  | .d => z.2.2.2.2.2

lemma cellValues_map (φ : R →+* T) (z : CellData R) (i : CellIndex) :
    cellValues (mapCellData φ z) i = φ (cellValues z i) := by
  cases i <;> rfl

lemma cellValues_ext {z w : CellData R} (h : ∀ i, cellValues z i = cellValues w i) : z = w := by
  exact Prod.ext (Units.ext (h .a)) (Prod.ext (funext (fun i => h (.left i)))
    (Prod.ext (funext (fun i => h (.right i)))
      (Prod.ext (Units.ext (h .b)) (Prod.ext (h .c) (h .d)))))

variable (R)

abbrev CellPoly := MvPolynomial CellIndex R

noncomputable def cellDenom : CellPoly R := X .a * X .b

abbrev CellRing := Localization.Away (cellDenom R)

noncomputable def cellVariable (i : CellIndex) : CellRing R :=
  algebraMap (CellPoly R) (CellRing R) (X i)

lemma cellVariable_units : IsUnit (cellVariable R .a * cellVariable R .b) := by
  rw [cellVariable,cellVariable,← map_mul]
  exact IsLocalization.Away.algebraMap_isUnit (cellDenom R)

noncomputable def universalData : CellData (CellRing R) :=
  ((isUnit_of_mul_isUnit_left (cellVariable_units R)).unit,
    fun i => cellVariable R (.left i),fun i => cellVariable R (.right i),
    (isUnit_of_mul_isUnit_right (cellVariable_units R)).unit,
    cellVariable R .c,cellVariable R .d)

lemma universalData_apply (i : CellIndex) :
    cellValues (universalData R) i = cellVariable R i := by
  cases i <;> rfl

variable [Algebra R T]

noncomputable def readData (φ : CellRing R →ₐ[R] T) : CellData T :=
  mapCellData φ.toRingHom (universalData R)

lemma readData_apply (φ : CellRing R →ₐ[R] T) (i : CellIndex) :
    cellValues (readData R φ) i = φ (cellVariable R i) := by
  rw [readData,cellValues_map,universalData_apply]
  rfl

theorem cellRing_ext {φ ψ : CellRing R →ₐ[R] T}
    (h : ∀ i, φ (cellVariable R i) = ψ (cellVariable R i)) : φ = ψ := by
  apply IsLocalization.algHom_ext (Submonoid.powers (cellDenom R))
  apply MvPolynomial.algHom_ext
  exact h

lemma cellDenom_unit (z : CellData T) : IsUnit (aeval (cellValues z) (cellDenom R)) := by
  rw [cellDenom,map_mul,aeval_X,aeval_X]
  exact z.1.isUnit.mul z.2.2.2.1.isUnit

noncomputable def evalData (z : CellData T) : CellRing R →ₐ[R] T :=
  IsLocalization.Away.liftAlgHom _ (cellDenom_unit R z)

lemma evalData_apply (z : CellData T) (i : CellIndex) :
    evalData R z (cellVariable R i) = cellValues z i := by
  exact (IsLocalization.Away.liftAlgHom_algebraMap (cellDenom R) (cellDenom_unit R z) (X i)).trans
    (aeval_X _ i)

variable (T) in
noncomputable def dataEquiv : (CellRing R →ₐ[R] T) ≃ CellData T where
  toFun := readData R
  invFun := evalData R
  left_inv _ := cellRing_ext R fun i => (evalData_apply R _ i).trans (readData_apply R _ i)
  right_inv _ := cellValues_ext fun i => (readData_apply R _ i).trans (evalData_apply R _ i)

end SplitG2
