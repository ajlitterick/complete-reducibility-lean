import ReductiveReps.SmallModules.Labels

/-!
# Numerical certificates for exceptional linkage

Let `c` express the Serre height in Dynkin labels. The vector `w`
is the highest weight of the small module, supported at `t`. We
record bounds on the simple-root coefficients of `w - v` as `v`
runs through its Weyl orbit and zero. Using the integral matrix
`d M⁻¹` avoids division in the finite checks.
-/

namespace IntVector.Dat

variable (D : Dat) {r : ℕ}

/-- Bounds on one translation step, scaled by the Cartan determinant. -/
def StepCheck (c : Fin r → ℤ) (t : Fin r) (w v : List ℤ) : Prop :=
  let z : Fin r → ℤ := fun i => (D.up w).getD i 0 - (D.up v).getD i 0
  (0 < z t ∨ v = w) ∧ z t ≤ 4 * D.d ∧
    (∀ i, 2 * z i * D.qq r i ≤ D.d * c i) ∧
    (∑ i, z i * D.qq r i * (vec r w i - vec r v i + 2)) ≤
      2 * ∑ i, z i + 8 * z t

instance (c : Fin r → ℤ) (t : Fin r) (w v : List ℤ) : Decidable (D.StepCheck c t w v) := by
  unfold StepCheck
  infer_instance

/-- The conditions used for the translation argument with the given orbit. -/
structure LowData (c : Fin r → ℤ) (t : Fin r) (w : List ℤ) (L : List (List ℤ)) : Prop where
  label : ∀ i, vec r w i = if i = t then 1 else 0
  length : D.qq r t = 1
  large : ∀ i, 6 ≤ c i
  height : ∀ i, ∑ j, D.cart r i j * c j = 2
  column : ∀ i, 8 * D.G r i t ≤ D.d * c i
  step : ∀ v ∈ List.replicate r 0 :: L, D.StepCheck c t w v

end IntVector.Dat
