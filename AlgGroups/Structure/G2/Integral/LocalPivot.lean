import AlgGroups.Structure.G2.Roots.QuadricChart
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! # Reduction of a hyperbolic pair over a local ring

The form B can have a radical. We use only the normalisation B(x,y) = 1.
The residue field enters solely to find a unit among six possible pivots.
-/

open Matrix

namespace SplitG2

variable {R : Type*} [CommRing R] {S : Subgroup (Transform R)}
  {x y : V R} {g : Transform R}

abbrev unitAxis (R : Type*) [CommRing R] (i : Fin 7) : V R := Pi.single i 1

lemma unitAxis_last (x : V R) : B (unitAxis R 0) x = x 6 := by
  simp [B,unitAxis]

lemma swap_unitAxis : swapAB (unitAxis R 0) = -unitAxis R 6 := by
  ext i
  fin_cases i <;> simp [swapAB_apply,unitAxis]

open IsLocalRing in
lemma ContainsRoots.unit_pivot [IsLocalRing R] (h : ContainsRoots S)
    (hx : q x = 0) (hb : B x y = 1) :
    ∃ u ∈ S, Preserves u ∧ IsUnit (u x 0) := by
  by_contra! hn
  have h0 : residue R (x 0) = 0 := by
    by_contra he
    exact hn 1 S.one_mem preserves_refl ((residue_ne_zero_iff_isUnit _).mp he)
  have he (d : Direction) : residue R (positive d 1 x 0) = 0 := by
    by_contra h'
    exact hn _ (h d false 1) (preserves_positive d 1) ((residue_ne_zero_iff_isUnit _).mp h')
  have h5 : residue R (x 5) = 0 := by simpa [positive,longFirst_apply,h0] using he .longA
  have h4 : residue R (x 4) = 0 := by simpa [positive,longSecond_apply,h0] using he .longB
  have h2 : residue R (x 2) = 0 := by simpa [positive,shortB_apply,h0] using he .short1
  have h1 : residue R (x 1) = 0 := by simpa [positive,shortC_apply,h0] using he .short2
  have h3 : residue R (x 3) = 0 := by
    simpa [q,h0,h4,h5] using congrArg (residue R) hx
  have h6 : residue R (x 6) = 0 := by simpa [positive,shortA_apply,h0,h3] using he .short0
  have bad := congrArg (residue R) hb
  simp [B,h0,h1,h2,h3,h4,h5,h6] at bad

/-- The unit at the pivot can be absorbed in three long root elements. -/
lemma ContainsRoots.normalize_unit (h : ContainsRoots S) {a b : R} (hba : b*a = 1) :
    ∃ u ∈ S, Preserves u ∧ u (a • unitAxis R 0) = unitAxis R 0 := by
  let v := reverseOp (longFirst (-b))
  let w := longFirst (1-a)
  let z := reverseOp (longFirst (1 : R))
  have hv : v (a • unitAxis R 0) = a • unitAxis R 0 + unitAxis R 5 := by
    ext i
    fin_cases i <;> simp [v,unitAxis,reverseOp_apply,swapAB_apply,longFirst_apply,show a*b=1 from (mul_comm a b).trans hba]
  have hw : w (a • unitAxis R 0 + unitAxis R 5) = unitAxis R 0 + unitAxis R 5 := by
    ext i
    fin_cases i <;> simp [w,unitAxis,longFirst_apply]
  have hz : z (unitAxis R 0 + unitAxis R 5) = unitAxis R 0 := by
    ext i
    fin_cases i <;> simp [z,unitAxis,reverseOp_apply,swapAB_apply,longFirst_apply]
  exact ⟨z*(w*v),S.mul_mem (h.both .longA _).2
    (S.mul_mem (h.both .longA _).1 (h.both .longA _).2),
    (preserves_longFirst _).reverseOp.mul
      ((preserves_longFirst _).mul (preserves_longFirst _).reverseOp),
    by rw [mul_apply_eq_comp,mul_apply_eq_comp,hv,hw,hz]⟩

lemma chartWord_parameters {z : V R} (hz : q z = 0) (h6 : z 6 = 1) :
    chartWord (parameters z) (unitAxis R 6) = z := by
  have he := chart_parameters (x := z) hz h6
  unfold chart at he
  unfold unitAxis
  rw [he]

lemma inverse_sends {u : Transform R} (h : u x = y) : u⁻¹ y = x :=
  (congrArg u.symm h.symm).trans (u.symm_apply_apply x)

lemma ContainsRoots.unit_first (h : ContainsRoots S) (hx : q x = 0) (hu : IsUnit (x 0)) :
    ∃ u ∈ S, Preserves u ∧ u x = unitAxis R 0 := by
  obtain ⟨b,hb⟩ := hu.exists_left_inv
  let y := (-b) • swapAB x
  have hy : q y = 0 := by unfold y; rw [q_smul,preserves_swapAB.quad,hx,mul_zero]
  have h6 : y 6 = 1 := by
    change -b * -x 0 = 1
    rw [neg_mul_neg,hb]
  let v := reverseOp (chartWord (parameters y))
  have hv : v (x 0 • unitAxis R 0) = x := by
    have he : chartWord (parameters y) (unitAxis R 6) = y := chartWord_parameters hy h6
    unfold v
    rw [reverseOp_apply,map_smul,swap_unitAxis,map_smul,map_neg,he]
    simp only [y,neg_smul,neg_neg,smul_smul,mul_comm (x 0),hb,one_smul,swap_twice]
  obtain ⟨u,hu,hp,he⟩ := h.normalize_unit hb
  refine ⟨u*v⁻¹,S.mul_mem hu (S.inv_mem (chartWord_mem h _).2),
    hp.mul (chartWord_preserves _).reverseOp.inv,?_⟩
  rw [mul_apply_eq_comp,inverse_sends hv,he]

/-- Transitivity on ordered null pairs with pairing one, including
over nonreduced local rings. -/
theorem ContainsRoots.local_pair [IsLocalRing R] (h : ContainsRoots S)
    (hx : q x = 0) (hy : q y = 0) (hb : B x y = 1) :
    ∃ u ∈ S, Preserves u ∧ u x = unitAxis R 0 ∧ u y = unitAxis R 6 := by
  obtain ⟨u,hu,hp,h0⟩ := h.unit_pivot hx hb
  obtain ⟨v,hv,hq,he⟩ := h.unit_first ((hp.quad _).trans hx) h0
  let w := v * u
  have hw : Preserves w := hq.mul hp
  have hwx : w x = unitAxis R 0 := he
  have h6 : w y 6 = 1 := by rw [← unitAxis_last (w y),← hwx,hw.pair,hb]
  let p := parameters (w y)
  have hpy := chartWord_parameters (z := w y) ((hw.quad _).trans hy) h6
  have hpx : chartWord p (unitAxis R 0) = unitAxis R 0 := by
    unfold unitAxis
    exact chartWord_first p
  refine ⟨(chartWord p)⁻¹ * w,S.mul_mem (S.inv_mem (chartWord_mem h _).1) (S.mul_mem hv hu),
    (chartWord_preserves _).inv.mul hw,?_,?_⟩
  · rw [mul_apply_eq_comp,hwx,inverse_sends hpx]
  · rw [mul_apply_eq_comp,inverse_sends hpy]

end SplitG2
