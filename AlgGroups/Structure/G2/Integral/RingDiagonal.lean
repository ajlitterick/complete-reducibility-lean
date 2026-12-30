import AlgGroups.Structure.G2.Integral.NullFibres

/-! # The diagonal torus on points over a commutative ring -/

open Matrix

namespace SplitG2

variable {R : Type*} [CommRing R]

variable (d : Fin 7 → Rˣ)

def unitScale : Transform R where
  toFun x i := d i * x i
  invFun x i := ↑(d i)⁻¹ * x i
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  map_add' x y := by ext i; simp [mul_add]
  map_smul' r x := by ext i; simp [mul_left_comm]

lemma unitScale_apply (x : V R) (i : Fin 7) :
    unitScale d x i = ↑(d i) * x i := rfl

lemma unitScale_axis (i : Fin 7) :
    unitScale d (unitAxis R i) = (d i : R) • unitAxis R i := by
  ext j
  by_cases h : j = i <;> simp [unitScale_apply,h,unitAxis]

lemma unitScale_volume (x y z : V R) (i j l : Fin 7) :
    volume i j l (unitScale d x) (unitScale d y) (unitScale d z) =
      ↑(d i * d j * d l) * volume i j l x y z := by
  simp only [volume,unitScale_apply,Units.val_mul]
  ring

lemma unitScale_pair (x : V R) (i j : Fin 7) :
    unitScale d x i * unitScale d x j = ↑(d i * d j) * (x i * x j) := by
  simp only [unitScale_apply,Units.val_mul]
  ring

variable (a b : Rˣ)

def torusUnits : Fin 7 → Rˣ := ![a,b,a/b,1,b/a,b⁻¹,a⁻¹]

def diagonalOp := unitScale (torusUnits a b)

lemma diagonalOp_preserves : Preserves (diagonalOp a b) := by
  unfold diagonalOp
  constructor
  · intro x
    simp only [q,unitScale_pair]
    simp [unitScale_apply,torusUnits]
  · intro x y z
    simp only [f,unitScale_volume]
    simp [torusUnits,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]

lemma diagonalOp_first :
    diagonalOp a b (unitAxis R 0) = (a : R) • unitAxis R 0 :=
  unitScale_axis _ _

lemma diagonalOp_one : diagonalOp (1 : Rˣ) 1 = 1 := by
  apply LinearEquiv.ext
  intro x
  ext i
  fin_cases i <;> simp [diagonalOp,unitScale_apply,torusUnits]

end SplitG2
