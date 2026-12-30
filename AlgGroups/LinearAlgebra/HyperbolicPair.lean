import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Tactic.ApplyFun

/-! # Point counts after adjoining a hyperbolic plane

The residual equation can be any function. No restriction on characteristic.
-/

namespace HyperbolicPair

variable {k Y : Type*} [Field k] (r : Y → k) (c : k)

def addPair (z : k × k × Y) : k := z.1 * z.2.1 + r z.2.2

abbrev Fibre (f : Y → k) (a : k) := {y : Y // f y = a}

/-- On the open piece the first coordinate is invertible. On the
closed piece the second coordinate is free. -/
def solve : (kˣ × Y) ⊕ (k × Fibre r c) → Fibre (addPair r) c
  | .inl (a,y) => ⟨(a,(c - r y) / a,y), by
    change (a : k) * ((c - r y) / a) + r y = c
    rw [mul_div_cancel₀ _ a.ne_zero, sub_add_cancel]⟩
  | .inr (b,y) => ⟨(0,b,y.val), by simp [addPair,y.property]⟩

theorem solve_bijective : Function.Bijective (solve r c) := by
  constructor
  · rintro (⟨a,x⟩|⟨a,x⟩) (⟨b,y⟩|⟨b,y⟩) h <;> apply_fun Subtype.val at h <;>
      simp only [solve, Prod.mk.injEq] at h
    · rw [Units.ext h.1,h.2.2]
    · exact (a.ne_zero h.1).elim
    · exact (b.ne_zero h.1.symm).elim
    · rw [h.2.1,Subtype.ext h.2.2]
  · rintro ⟨⟨a,b,y⟩,h⟩
    change a*b + r y = c at h
    by_cases ha : a = 0
    · subst a
      exact ⟨.inr (b,⟨y,by simpa using h⟩),rfl⟩
    · refine ⟨.inl (Units.mk0 a ha,y), Subtype.ext ?_⟩
      change (a,(c-r y)/a,y) = (a,b,y)
      rw [(div_eq_iff ha).mpr (by rw [← h,add_sub_cancel_right,mul_comm])]

noncomputable def solveEquiv := Equiv.ofBijective _ (solve_bijective r c)

theorem card_fibre [Finite k] [Finite Y] :
    Nat.card (Fibre (addPair r) c) =
      (Nat.card k - 1) * Nat.card Y + Nat.card k * Nat.card (Fibre r c) := by
  rw [← Nat.card_congr (solveEquiv r c),Nat.card_sum,Nat.card_prod,Nat.card_prod,
    Nat.card_units]

end HyperbolicPair
