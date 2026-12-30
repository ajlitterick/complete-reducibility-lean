import AlgGroups.Structure.G2.Integral.RingDiagonal

/-! # Factoring the open subset where the leading entry is invertible -/

open Matrix

namespace SplitG2

variable {R : Type*} [CommRing R]

abbrev Five (R : Type*) := Fin 5 → R

def opening (a : Rˣ) (p : Five R) : Transform R :=
  reverseOp (chartWord p) * diagonalOp a 1

lemma opening_preserves (a : Rˣ) (p : Five R) : Preserves (opening a p) :=
  (chartWord_preserves p).reverseOp.mul (diagonalOp_preserves _ _)

lemma reverse_chart_row_zero (p : Five R) (x : V R) :
    reverseOp (chartWord p) x 0 = x 0 := by
  simp [reverseOp_apply,swapAB_apply,chartWord,mul_apply_eq_comp,
    longSecond_apply,longFirst_apply,shortA_apply,shortB_apply,shortC_apply]

lemma reverse_chart_row_one (p : Five R) (x : V R) :
    reverseOp (chartWord p) x 1 = x 1 - p 1 * x 0 := by
  simp [reverseOp_apply,swapAB_apply,chartWord,mul_apply_eq_comp,
    longSecond_apply,longFirst_apply,shortA_apply,shortB_apply,shortC_apply]
  ring

lemma opening_zero (a : Rˣ) (p : Five R) (x : V R) :
    opening a p x 0 = (a : R) * x 0 := by
  rw [opening,mul_apply_eq_comp,reverse_chart_row_zero]
  rfl

lemma opening_one (a : Rˣ) (p : Five R) (x : V R) :
    opening a p x 1 = x 1 - p 1 * ((a : R) * x 0) := by
  rw [opening,mul_apply_eq_comp,reverse_chart_row_one]
  simp [diagonalOp,unitScale_apply,torusUnits]

def chartExtract (a : Rˣ) (x : V R) : V R := (-↑(a⁻¹) : R) • swapAB x

lemma extract_opening (a : Rˣ) (p : Five R) :
    chartExtract a (opening a p (unitAxis R 0)) = chart p := by
  rw [chartExtract,opening,mul_apply_eq_comp,diagonalOp_first,reverseOp_apply,swap_twice,
    map_smul,swap_unitAxis,map_smul,map_neg]
  simp [neg_smul,smul_smul,chart,unitAxis]

lemma opening_parameters {x : V R} (a : Rˣ) (hx : q x = 0) (ha : x 0 = a) :
    opening a (parameters (chartExtract a x)) (unitAxis R 0) = x := by
  have hq : q (chartExtract a x) = 0 := by
    rw [chartExtract,q_smul,preserves_swapAB.quad,hx,mul_zero]
  have h6 : chartExtract a x 6 = 1 := by
    change -↑(a⁻¹) * -x 0 = 1
    rw [ha,neg_mul_neg,Units.inv_mul]
  rw [opening,mul_apply_eq_comp,diagonalOp_first,reverseOp_apply,map_smul,swap_unitAxis,
    map_smul,map_neg,chartWord_parameters hq h6]
  simp [chartExtract,neg_smul,smul_smul,swap_twice]

def pivotWord (z : Rˣ × Five R × FirstFibre (unitAxis R 0)) : Transform R :=
  opening z.1 z.2.1 * z.2.2.val

lemma pivotWord_first (z : Rˣ × Five R × FirstFibre (unitAxis R 0)) :
    pivotWord z (unitAxis R 0) = opening z.1 z.2.1 (unitAxis R 0) := by
  rw [pivotWord,mul_apply_eq_comp,z.2.2.property.2]

lemma pivotWord_entry (z : Rˣ × Five R × FirstFibre (unitAxis R 0)) :
    pivotWord z (unitAxis R 0) 0 = z.1 := by
  rw [pivotWord_first,opening_zero]
  simp [unitAxis]

def pivotParams (g : Transform R) (a : Rˣ) : Five R :=
  parameters (chartExtract a (g (unitAxis R 0)))

lemma pivotParams_word (z : Rˣ × Five R × FirstFibre (unitAxis R 0)) :
    pivotParams (pivotWord z) z.1 = z.2.1 := by
  rw [pivotParams,pivotWord_first,extract_opening,parameters_chart]

lemma pivotWord_injective : Function.Injective (pivotWord (R := R)) := by
  intro s t he
  have ha : s.1 = t.1 := Units.ext (by rw [← pivotWord_entry s,he,pivotWord_entry])
  have hp : s.2.1 = t.2.1 := by rw [← pivotParams_word s,he,ha,pivotParams_word]
  rcases s with ⟨a,p,g⟩
  rcases t with ⟨b,q,h⟩
  change a = b at ha
  change p = q at hp
  subst b q
  have hg : opening a p * g.val = opening a p * h.val := he
  rw [show g = h from Subtype.ext (mul_left_cancel hg)]

theorem pivotWord_range (g : Transform R) :
    g ∈ Set.range pivotWord ↔ Preserves g ∧ IsUnit (g (unitAxis R 0) 0) := by
  constructor
  · rintro ⟨z,rfl⟩
    rw [pivotWord_entry]
    exact ⟨(opening_preserves _ _).mul z.2.2.property.1,z.1.isUnit⟩
  · rintro ⟨hg,⟨a,ha⟩⟩
    have hq : q (g (unitAxis R 0)) = 0 := by rw [hg.quad]; simp [q,unitAxis]
    have he := opening_parameters a hq ha.symm
    generalize parameters (chartExtract a (g (unitAxis R 0))) = p at he
    refine ⟨⟨a,p,(opening a p)⁻¹ * g,(opening_preserves _ _).inv.mul hg,?_⟩,
      mul_inv_cancel_left (opening a p) g⟩
    rw [mul_apply_eq_comp,inverse_sends he]

end SplitG2
