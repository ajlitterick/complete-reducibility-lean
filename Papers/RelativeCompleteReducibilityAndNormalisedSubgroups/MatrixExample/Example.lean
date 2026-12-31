import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.MatrixExample.Counterexample
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.MatrixExample.Irreducible

/-! # Journal Example 4.10 in all degrees at least three

In even degree use the split form ∑ xᵢ yᵢ. In odd degree add the
square of the extra coordinate. This also treats characteristic two.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.MatrixExample
open FlagParabolics «GL» Orth ClassicalForms

variable {k : Type u} [Field k] [IsAlgClosed k]

theorem flag_factor_D {r : ℕ} [NeZero r] :
    CocharFactorsThrough (soD k r)
      (cocharOfWeights k (flagWeight (.inl (0 : Fin r)) (.inr (0 : Fin r)))) := by
  rw [flag_D]
  exact cocharFactorsThrough_cocharOfWeights_wt (flagWt r 1) _
    (flagNuD_eq_sum r 1 (orthWeightsD r) (fun _ => rfl) (fun _ => rfl))
    _ (soIdeal_qD_le_wtTorusIdeal k r)

theorem flag_factor_B {r : ℕ} [NeZero r] :
    CocharFactorsThrough (soB k r)
      (cocharOfWeights k (flagWeight (some (.inl (0 : Fin r))) (some (.inr (0 : Fin r))))) := by
  rw [flag_B]
  exact cocharFactorsThrough_cocharOfWeights_wt (flagWt r 1) _
    (flagNuB_eq_sum r 1 (orthWeightsB r) rfl (fun _ => rfl) (fun _ => rfl))
    _ (soIdeal_qB_le_wtTorusIdeal k r)

/-- The line stabiliser for SO₂ᵣ with r at least two. -/
theorem example_4_10_even (k : Type u) [Field k] [IsAlgClosed k] {r : ℕ}
    [NeZero r] (hr : 2 ≤ r) :
    Example410 (soD k r) (qD (Fin r) k) (.inl 0) (.inr 0) := by
  refine example_of_orthogonal _ (isReductive_soD_all r) (by simp)
    (irreducible_D hr _) flag_factor_D _ ?_ (mem_oGroup_of_kills_D k) ?_ ?_
  · intro x y
    simp [qD_apply,Pi.single_apply]
  · intro v hv
    rw [line_eq_positive _ (.inr (0 : Fin r)),flag_D] at hv
    exact flag_singular_D r 1 hv
  · intro v
    rw [line_eq_positive _ (.inr (0 : Fin r)),flag_D]
    exact mem_levelGE_zero_D_iff r 1 v

/-- The line stabiliser for SO₂ᵣ₊₁ with r positive. -/
theorem example_4_10_odd (k : Type u) [Field k] [IsAlgClosed k] (r : ℕ)
    [NeZero r] :
    Example410 (soB k r) (qB (Fin r) k) (some (.inl 0)) (some (.inr 0)) := by
  refine example_of_orthogonal _ (isReductive_soB_all r) (by simp)
    (irreducible_B _) flag_factor_B _ ?_ (mem_oGroup_of_kills_B k) ?_ ?_
  · intro x y
    simp [qB_apply,Pi.single_apply]
  · intro v hv
    rw [line_eq_positive _ (some (.inr (0 : Fin r))),flag_B] at hv
    exact flag_singular_B r 1 hv
  · intro v
    rw [line_eq_positive _ (some (.inr (0 : Fin r))),flag_B]
    exact mem_levelGE_zero_B_iff r 1 v

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.MatrixExample
