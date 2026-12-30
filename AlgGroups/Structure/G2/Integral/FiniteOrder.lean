import AlgGroups.Structure.G2.Integral.QuadricCount
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-! # The order of the simultaneous isometry group over a finite field -/

open Matrix

namespace SplitG2

variable (k : Type*) [Field k] [Finite k]

theorem card_sl₂ : Nat.card (SpecialLinearGroup (Fin 2) k) =
    Nat.card k * (Nat.card k ^ 2 - 1) := by
  let := Fintype.ofFinite k
  rw [card_SL_field,Fin.prod_univ_two,Nat.card_eq_fintype_card]
  let n := Fintype.card k
  change (n ^ 2 - n ^ 0) * (n ^ 2 - n ^ 1) / (n-1) = n * (n ^ 2 - 1)
  have hp : 1 < n := Fintype.one_lt_card
  have he : n ^ 2 - n = n * (n-1) := by rw [Nat.mul_sub,pow_two,mul_one]
  rw [pow_zero,pow_one,he,← mul_assoc,Nat.mul_div_cancel _ (by omega),mul_comm]

theorem card_firstFibre : Nat.card (FirstFibre (unitAxis k 0)) =
    Nat.card k ^ 6 * (Nat.card k ^ 2 - 1) := by
  rw [Nat.card_congr (fixedVectorParameters k),Nat.card_prod,Nat.card_fun,Nat.card_fin,card_sl₂]
  ring

/-- The formula includes the exceptional small fields. -/
theorem card_isometries : Nat.card (Isometries k) =
    Nat.card k ^ 6 * (Nat.card k ^ 6 - 1) * (Nat.card k ^ 2 - 1) := by
  rw [Nat.card_congr (localParameters k),Nat.card_prod,Nat.card_congr (fixedVectorParameters k).symm,
    card_primitiveNull,card_firstFibre]
  ring

end SplitG2
