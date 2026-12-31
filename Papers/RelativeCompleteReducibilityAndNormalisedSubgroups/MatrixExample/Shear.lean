import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.MatrixExample.Radical

/-! # The matrix h of Example 4.10

With the distinguished coordinate written first, this is the identity
matrix with its first row replaced by ones. -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.MatrixExample
open «GL»

variable {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]

variable (k) in
noncomputable def row (a : n) : Matrix n n k :=
  Matrix.of fun i j => if i = a ∧ j ≠ a then 1 else 0

private theorem row_sq (a : n) : row k a * row k a = 0 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.zero_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases h : l = a <;> simp [row,h]

variable (k) in
noncomputable def shear (a : n) : Matrix.GeneralLinearGroup n k where
  val := 1 + row k a
  inv := 1 - row k a
  val_inv := by rw [add_mul,one_mul,mul_sub,row_sq,mul_one,sub_zero,sub_add_cancel]
  inv_val := by rw [sub_mul,one_mul,mul_add,row_sq,mul_one,add_zero,add_sub_cancel_right]

theorem shear_ne_one {a b : n} (h : a ≠ b) : shear k a ≠ 1 := by
  intro he
  have hh := congrArg (fun t : Matrix.GeneralLinearGroup n k => t.val a b) he
  simp [shear,row,h,Ne.symm h] at hh

theorem shear_mem_radical [IsAlgClosed k] (a : n) :
    ofMatrix k (shear k a) ∈ unipotentRadicalOfPoints (stabiliser k a) := by
  rw [stabiliser,unipotentRadicalOfPoints_dynamicParabolic (isReductive_GLScheme k n),
    unipotent_iff]
  constructor
  · intro i j hij
    have hi : i ≠ a := by
      intro h
      by_cases hj : j = a <;> simp [lineWeight,h,hj] at hij
    have hij' : i ≠ j := fun e => by subst i;omega
    simp [shear,row,hi,hij']
  · intro i j hij
    have h : ¬(i = a ∧ j ≠ a) := by
      rintro ⟨rfl,h⟩
      simp [lineWeight,h] at hij
    simp [shear,row,h,Matrix.one_apply]

local notation:max "e" i:max => Pi.single i (1 : k)

private theorem row_a (a : n) : row k a *ᵥ e a = 0 := by
  rw [Matrix.mulVec_single_one]
  ext i
  simp [Matrix.col,row]

private theorem row_b {a b : n} (h : a ≠ b) : row k a *ᵥ e b = e a := by
  rw [Matrix.mulVec_single_one]
  ext i
  simp [Matrix.col,row,Ne.symm h,Pi.single_apply]

theorem conj_column {a b : n} (h : a ≠ b) (t : kˣ) (D : Matrix.GeneralLinearGroup n k)
    (hd : D.val = Matrix.diagonal (fun i => (t : k) ^ flagWeight a b i)) :
    (shear k a * D * (shear k a)⁻¹).val *ᵥ e b =
      ((t : k)⁻¹ - (t : k)) • e a + (t : k)⁻¹ • e b := by
  have hl (i : n) :
      D.val *ᵥ e i = ((t : k) ^ flagWeight a b i) • e i := by
    rw [hd,Matrix.diagonal_mulVec_single]
    ext j
    simp [Pi.single_apply]
  rw [Units.val_mul,Units.val_mul,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  change (1 + row k a) *ᵥ (D.val *ᵥ ((1 - row k a) *ᵥ e b)) = _
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,row_b h,Matrix.mulVec_sub,hl,hl]
  simp only [flagWeight,Ne.symm h,ite_false,ite_true,zpow_neg,zpow_one]
  rw [Matrix.add_mulVec,Matrix.one_mulVec,Matrix.mulVec_sub,Matrix.mulVec_smul,
    Matrix.mulVec_smul,row_b h,row_a,smul_zero,sub_zero,sub_smul]
  abel

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.MatrixExample
