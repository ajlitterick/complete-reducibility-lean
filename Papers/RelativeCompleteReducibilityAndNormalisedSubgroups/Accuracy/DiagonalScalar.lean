import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.MatrixExample.Example

/-! # A nonidentity diagonal element fixed by the shear of Example 4.10

In even degree, evaluate the cocharacter for the complete isotropic
half-space at −1. It belongs to the connected special orthogonal group
and commutes with the displayed shear, so a diagonal witness to failure
of normalisation must be chosen with care. -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.MatrixExample
open FlagParabolics «GL» Orth ClassicalForms

variable (k : Type u) [Field k] [IsAlgClosed k] [NeZero (2 : k)] (r : ℕ) [NeZero r]
local notation "ι" => Fin r ⊕ Fin r
local notation "K" => ClosedSubgroupScheme.pointsSubgroup
  (ClosedSubgroupScheme.ofHopfIdeal k _ (soD k r)) (baseSpec k)
local notation "h" => shear k (Sum.inl (0 : Fin r) (β := Fin r))

/-- The diagonal choice −I contradicts the universal reading of the
last assertion in Example 4.10. -/
theorem example_4_10_scalar :
    ∃ D : Matrix.GeneralLinearGroup ι k, D.val = Matrix.diagonal (fun _ => (-1 : k)) ∧
      D ≠ 1 ∧ ofMatrix k D ∈ K ∧
      ofMatrix k h * ofMatrix k D * (ofMatrix k h)⁻¹ ∈ K := by
  let c := cocharOfWeights k (flagNuD r r)
  have hc : CocharFactorsThrough (soD k r) c :=
    cocharFactorsThrough_cocharOfWeights_wt (flagWt r r) _
      (flagNuD_eq_sum r r (orthWeightsD r) (fun _ => rfl) (fun _ => rfl))
      _ (soIdeal_qD_le_wtTorusIdeal k r)
  let d := cocharEval c (-1 : kˣ)
  let D := GLHopf.pointsEquiv k k ι d
  have hd : D.val = Matrix.diagonal (fun _ => (-1 : k)) := by
    have E : D.val = Matrix.diagonal (fun i => ((-1 : kˣ) : k) ^ flagNuD r r i) :=
      FormsCR.pm_cocharEval (flagNuD r r) (-1 : kˣ)
    rw [E]
    congr 1
    funext i
    rcases i with i|i <;> simp [flagWt,i.isLt]
  have he : D.val = -1 := by
    rw [hd,← Matrix.diagonal_one,← Matrix.diagonal_neg]
  have hK : ofMatrix k D ∈ K := by
    rw [mem_orthogonal_point,show GLHopf.glPoint D = d from glPoint_pointsEquiv d]
    exact (cocharFactorsThrough_iff_forall_cocharEval _ _).mp hc _
  refine ⟨D,hd,?_,hK,?_⟩
  · intro eq
    have H := congrArg (fun M : Matrix.GeneralLinearGroup ι k =>
      M.val (Sum.inl 0) (Sum.inl 0)) eq
    simp [hd] at H
    apply NeZero.ne (2 : k)
    rw [← one_add_one_eq_two]
    simpa only [H] using neg_add_cancel (1 : k)
  · have comm : h * D = D * h := by
      apply Units.ext
      change (h).val * D.val = D.val * (h).val
      rw [he,mul_neg_one,neg_one_mul]
    rw [← map_mul,comm,map_mul,mul_inv_cancel_right]
    exact hK

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.MatrixExample
