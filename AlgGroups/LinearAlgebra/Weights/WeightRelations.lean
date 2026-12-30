import AlgGroups.LinearAlgebra.Weights.WeightGenerators
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators

/-! # Integral weights defined by rows of linear relations -/

namespace AlgebraicGeometry.GroupScheme.«GL»

variable {n : ℕ} {R : List (Fin n → ℤ)}

theorem sum_standardWeights {α : Type*} [Fintype α] [DecidableEq α] (v : α → ℤ) :
    ∑ i, v i • (Pi.single i (1 : ℤ) : α → ℤ) = v := by
  ext i
  simp [Finset.sum_apply,Pi.single_apply,mul_ite]

/-- Rows act by the dot product, with no rank or primitivity condition. -/
def weightRow {α : Type*} [Fintype α] (r : α → ℤ) : (α → ℤ) →+ ℤ where
  toFun w := ∑ i, r i * w i
  map_zero' := by simp
  map_add' a b := by simp [mul_add,Finset.sum_add_distrib]

theorem eval_weightRow {α : Type*} [Fintype α] [DecidableEq α]
    (f : (α → ℤ) →+ ℤ) (w : α → ℤ) :
    weightRow (fun i => f (Pi.single i 1)) w = f w := by
  have he := congrArg f (sum_standardWeights w)
  rw [map_sum] at he
  exact (Finset.sum_congr rfl fun i _ => by rw [map_zsmul,smul_eq_mul,mul_comm]).trans he

def matrixWeights (R : List (Fin n → ℤ)) : AddSubgroup (Fin n → ℤ) :=
  weightKernel (R.map weightRow)

theorem matrixWeights_iff {w : Fin n → ℤ} :
    w ∈ matrixWeights R ↔ ∀ r ∈ R, ∑ i, r i * w i = 0 := by
  change (∀ f ∈ R.map weightRow, f w = 0) ↔ _
  simp only [List.forall_mem_map]
  rfl

end AlgebraicGeometry.GroupScheme.«GL»
