import AlgGroups.Structure.G2.Roots.RootOperations
import Mathlib.Tactic.LinearCombination

/-! # A polynomial parametrisation of the affine chart on the split quadric -/

open Matrix

namespace SplitG2

variable {R : Type*} [CommRing R]

def chartWord (p : Fin 5 → R) : Transform R :=
  longSecond (p 4) * (longFirst (p 3) * (shortA (p 2) * (shortC (p 1) * shortB (p 0))))

lemma chartWord_preserves (p : Fin 5 → R) : Preserves (chartWord p) :=
  (preserves_longSecond _).mul ((preserves_longFirst _).mul
    ((preserves_shortA _).mul ((preserves_shortC _).mul (preserves_shortB _))))

lemma chartWord_mem {S : Subgroup (Transform R)} (h : ContainsRoots S) (p : Fin 5 → R) :
    chartWord p ∈ S ∧ reverseOp (chartWord p) ∈ S := by
  have step {u v : Transform R} (hu : u ∈ S ∧ reverseOp u ∈ S)
      (hv : v ∈ S ∧ reverseOp v ∈ S) : u*v ∈ S ∧ reverseOp (u*v) ∈ S :=
    ⟨S.mul_mem hu.1 hv.1, by rw [reverseOp_mul]; exact S.mul_mem hu.2 hv.2⟩
  exact step (h.both .longB _) (step (h.both .longA _)
    (step (h.both .short0 _) (step (h.both .short2 _) (h.both .short1 _))))

lemma chartWord_first (p : Fin 5 → R) : chartWord p (Pi.single 0 1) = Pi.single 0 1 := by
  ext i
  fin_cases i <;> simp [chartWord,mul_apply_eq_comp,longSecond_apply,longFirst_apply,
    shortA_apply,shortB_apply,shortC_apply]

def chart (p : Fin 5 → R) : V R := chartWord p (Pi.single 6 1)

lemma q_chart (p : Fin 5 → R) : q (chart p) = 0 := by
  rw [chart,(chartWord_preserves p).quad]
  simp [q]

lemma chart_last (p : Fin 5 → R) : chart p 6 = 1 := by
  simp [chart,chartWord,mul_apply_eq_comp,longSecond_apply,longFirst_apply,shortA_apply,
    shortB_apply,shortC_apply]

def parameters (x : V R) : Fin 5 → R :=
  let a := x 4
  let b := -x 5
  let c := x 3 - a*b
  ![a,b,c,a*c-x 1,-a*b^2+b*c-x 2]

set_option maxHeartbeats 700000 in
lemma parameters_chart (p : Fin 5 → R) : parameters (chart p) = p := by
  ext i
  fin_cases i <;> simp [parameters,chart,chartWord,mul_apply_eq_comp,longSecond_apply,
    longFirst_apply,shortA_apply,shortB_apply,shortC_apply] <;> ring

set_option maxHeartbeats 900000 in
lemma chart_parameters {x : V R} (hx : q x = 0) (h6 : x 6 = 1) : chart (parameters x) = x := by
  simp only [q,h6,mul_one] at hx
  ext i
  fin_cases i <;> simp [parameters,chart,chartWord,mul_apply_eq_comp,longSecond_apply,
    longFirst_apply,shortA_apply,shortB_apply,shortC_apply,h6] <;> first | ring1 | linear_combination -hx

def chartPoint (p : Fin 5 → R) : {x : V R // q x = 0 ∧ x 6 = 1} :=
  ⟨chart p,q_chart p,chart_last p⟩

lemma chartPoint_inverse (x : {x : V R // q x = 0 ∧ x 6 = 1}) :
    chartPoint (parameters x.val) = x := by
  apply Subtype.ext
  change chart (parameters x.val) = x.val
  exact chart_parameters x.property.1 x.property.2

/-- The chart is an affine five-space, by integral formulas. -/
def quadricChart : (Fin 5 → R) ≃ {x : V R // q x = 0 ∧ x 6 = 1} where
  toFun := chartPoint
  invFun x := parameters x.val
  left_inv := parameters_chart
  right_inv := chartPoint_inverse

end SplitG2
