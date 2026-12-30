import Papers.OnRelativeCompleteReducibility.Examples.RealForms.MatrixBlocks
import Papers.OnRelativeCompleteReducibility.Examples.RealForms.RealBasis

/-! # Exchange of two summands by complex conjugation -/

open CategoryTheory AlgebraicGeometry WithConv Matrix
open scoped MonoidalCategory MonObj TensorProduct

namespace AlgebraicGeometry.GroupScheme.RealForm

variable {m n : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
open scoped ComplexConjugate

variable (n) in
/-- The matrix interchanging the two copies of the same space. -/
def exchange : GL (n ⊕ n) ℂ where
  val := fromBlocks 0 1 1 0
  inv := fromBlocks 0 1 1 0
  val_inv := by simp [fromBlocks_multiply]
  inv_val := by simp [fromBlocks_multiply]

theorem exchange_blocks (X Y : GL n ℂ) :
    exchange n * blocks X Y * (exchange n)⁻¹ = blocks Y X := by
  apply Units.ext
  simp [exchange, blocks, fromBlocks_multiply]

private theorem change_inv (n : Type) [Fintype n] [DecidableEq n] :
    fromBlocks (1 : Matrix n n ℂ) (1 : Matrix n n ℂ)
      (scalar n Complex.I) (scalar n (-Complex.I)) *
      fromBlocks (scalar n (1/2)) (scalar n (-Complex.I/2))
        (scalar n (1/2)) (scalar n (Complex.I/2)) = 1 := by
  rw [fromBlocks_multiply]
  simp only [one_mul, ← map_mul, ← map_add]
  have h : (1:ℂ)/2 + 1/2 = 1 := by norm_num
  have h' : -Complex.I/2 + Complex.I/2 = 0 := by ring
  have hu : Complex.I * (1/2) + -Complex.I * (1/2) = 0 := by ring
  have hv : Complex.I * (-Complex.I/2) + -Complex.I * (Complex.I/2) = 1 := by
    rw [← mul_div_assoc, ← mul_div_assoc, mul_neg, neg_mul, Complex.I_mul_I]
    norm_num
  rw [h, h', hu, hv, map_one, map_zero, fromBlocks_one]

variable (n) in
/-- Coordinates given by the sum and by i times the difference. -/
noncomputable def basisChange : GL (n ⊕ n) ℂ :=
  ⟨_, _, change_inv n, mul_eq_one_comm.mp (change_inv n)⟩

private theorem conj_scalar (z : ℂ) :
    (scalar n z).map (starRingEnd ℂ) = scalar n (conj z) := by
  ext i j
  simp [scalar_apply, diagonal_apply, apply_ite (starRingEnd ℂ)]

theorem basisChange_exchange :
    basisChange n * exchange n = GeneralLinearGroup.map (starRingEnd ℂ) (basisChange n) := by
  apply Units.ext
  change fromBlocks (1 : Matrix n n ℂ) (1 : Matrix n n ℂ)
      (scalar n Complex.I) (scalar n (-Complex.I)) * fromBlocks 0 1 1 0 =
    (fromBlocks (1 : Matrix n n ℂ) (1 : Matrix n n ℂ)
      (scalar n Complex.I) (scalar n (-Complex.I))).map (starRingEnd ℂ)
  rw [fromBlocks_multiply, fromBlocks_map, Matrix.map_one _ (map_zero _) (map_one _),
    conj_scalar, conj_scalar]
  simp

end AlgebraicGeometry.GroupScheme.RealForm
