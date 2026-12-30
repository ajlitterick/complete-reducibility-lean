import AlgGroups.Structure.G2.Integral.BigCell
import AlgGroups.Structure.G2.Roots.RootNaturality

/-! # The integral big cell is natural in its coefficient ring -/

open Matrix

namespace SplitG2

variable {R : Type*} [CommRing R]
variable {T : Type*} [CommRing T] (φ : R →+* T)

def mapCellData (z : CellData R) : CellData T :=
  (Units.map φ z.1,φ ∘ z.2.1,φ ∘ z.2.2.1,Units.map φ z.2.2.2.1,φ z.2.2.2.2.1,φ z.2.2.2.2.2)

lemma map_diagonalOp (a b : Rˣ) (x : V R) :
    φ ∘ diagonalOp a b x = diagonalOp (Units.map φ a) (Units.map φ b) (φ ∘ x) := by
  ext i
  fin_cases i <;> simp [diagonalOp,unitScale_apply,torusUnits,div_eq_mul_inv,← map_inv]

lemma chartWord_positive (q : Five R) : chartWord q =
      positive .longB (q 4) * (positive .longA (q 3) * (positive .short0 (q 2) *
        (positive .short2 (q 1) * positive .short1 (q 0)))) := rfl

lemma map_chartWord (p : Five R) (x : V R) :
    φ ∘ chartWord p x = chartWord (φ ∘ p) (φ ∘ x) := by
  simp only [chartWord_positive,mul_apply_eq_comp,map_positive,Function.comp_apply]

lemma map_cellBlock (a : Rˣ) (b c : R) (x : V R) :
    φ ∘ (cellBlock (a,b,c)).val x = (cellBlock (Units.map φ a,φ b,φ c)).val (φ ∘ x) := by
  change φ ∘ blockAction (blockChart (a,b,c)) x =
    blockAction (blockChart (Units.map φ a,φ b,φ c)) (φ ∘ x)
  ext i
  fin_cases i <;> simp [blockAction,blockChart,← map_inv]

lemma cellWord_apply (a : Rˣ) (p q : Five R) (s : BlockData R) (x : V R) :
    cellWord (a,p,q,s) x =
      swapAB (chartWord p (swapAB (diagonalOp a 1 (chartWord q ((cellBlock s).val x))))) := by
  dsimp only [cellWord,pivotWord,opening,assembleFibre]
  simp only [mul_apply_eq_comp,reverseOp_apply]

theorem map_cellWord (z : CellData R) (x : V R) :
    φ ∘ cellWord z x = cellWord (mapCellData φ z) (φ ∘ x) := by
  rcases z with ⟨a,p,q,b,c,d⟩
  simp only [mapCellData,cellWord_apply,map_swapAB,map_chartWord,map_diagonalOp,
    map_one,map_cellBlock]

end SplitG2
