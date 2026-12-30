import Papers.OnRelativeCompleteReducibility.Examples.RealForms.RealEvaluation
import Papers.OnRelativeCompleteReducibility.Examples.RealForms.RealDual

/-! # Diagonal cocharacters for real forms given by a dual representation -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct ComplexConjugate

namespace AlgebraicGeometry.GroupScheme.RealForm

variable {R A : Type} [CommRing R] [CommRing A]

variable [HopfAlgebra ℝ R] [HopfAlgebra ℂ A]

open Matrix
variable {n : Type} [Fintype n] [DecidableEq n]

variable {ρ : CPoint A →* GL n ℂ} {τ : CPoint A → CPoint A}
  {σ : Equiv.Perm n} {d : Cocharacter ℂ (Spec[ℂ] A)} {w : n → ℤ}

theorem dual_weight_entry
    (hs : ∀ x, ρ (τ x) = dualPerm σ (GeneralLinearGroup.map (starRingEnd ℂ) (ρ x)))
    (hw : ∀ t i j, (ρ (cocharEval (k := ℂ) d t)).val i j =
      if i = j then (t : ℂ) ^ w i else 0)
    (t : ℂˣ) (ht : conj (t : ℂ) = t) (i j : n) :
    (ρ (τ (cocharEval (k := ℂ) d t))).val i j =
      if i = j then (t : ℂ) ^ (-w (σ i)) else 0 := by
  have hi : (cocharEval (k := ℂ) d t)⁻¹ = cocharEval (k := ℂ) d t⁻¹ := by
    simpa only [_root_.zpow_neg_one] using (cocharEval_zpow d t (-1)).symm
  rw [hs, dualPerm_apply, ← map_inv, ← map_inv, hi, GeneralLinearGroup.map_apply, hw]
  by_cases h : i = j
  · subst j
    simp only [↓reduceIte, Units.val_inv_eq_inv_val, map_zpow₀,
      map_inv₀, ht, _root_.inv_zpow, _root_.zpow_neg]
  · have h' : σ j ≠ σ i := fun e => h (σ.injective e).symm
    simp only [h', h, ↓reduceIte, map_zero]

/-- The weights of a real diagonal cocharacter are anti-invariant
under the permutation used to identify the representation with its dual. -/
theorem rational_dual_weights_iff {e : (ℂ ⊗[ℝ] R) ≃ₐc[ℂ] A}
    (ht : ∀ x, Paired e.toBialgHom x (τ x)) (hi : Function.Injective ρ)
    (hs : ∀ x, ρ (τ x) = dualPerm σ (GeneralLinearGroup.map (starRingEnd ℂ) (ρ x)))
    (hw : ∀ t i j, (ρ (cocharEval (k := ℂ) d t)).val i j =
      if i = j then (t : ℂ) ^ w i else 0) :
    RationalCochar (k := ℂ) (A₀ := R) ℝ (cocharPush (k := ℂ) (B := (ℂ ⊗[ℝ] R)) e.toBialgHom d) ↔
      ∀ i, w (σ i) = -w i := by
  rw [real_iff_fixed_two ht, ← hi.eq_iff]
  have ht' : conj (groundUnit ℂ twoUnit : ℂ) = groundUnit ℂ twoUnit := by rw [ground_two, map_ofNat]
  constructor
  · intro h i
    have he := dual_weight_entry hs hw _ ht' i i
    simp only [h, hw, ↓reduceIte, ground_two] at he
    have he' : w i = -w (σ i) := by
      apply zpow_right_injective₀ (a := (2 : ℝ)) (by norm_num) (by norm_num)
      apply Complex.ofReal_injective
      simpa only [Complex.ofReal_zpow, Complex.ofReal_ofNat] using he
    omega
  · intro h
    ext i j
    rw [dual_weight_entry hs hw _ ht', hw, h, neg_neg]

end AlgebraicGeometry.GroupScheme.RealForm
