import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.AdjointExample.Weights

/-! # Maximality of the three-parameter diagonal torus -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix TensorProduct
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.AdjointExample

open ClassicalRoots

variable {k : Type u} [Field k]
local notation "I" => matrixGroupIdeal k IX (actor k)
local notation "A₆" => GLHopf k IX

theorem actor_diagonal (u : Fin 3 → kˣ) :
    actorRep k (u 0,diag2 (u 1),diag2 (u 2)) =
      Matrix.GeneralLinearGroup.diagonal (weightValues weights u) := by
  apply Units.ext
  rw [actorRep_val,blocks_val,singleBlock_val,singleBlock_val]
  change _ = Matrix.diagonal (fun i => (weightValues weights u i : k))
  have hd (t : kˣ) :
      (diag2 t).val.val = Matrix.diagonal (fun i => (![t,t⁻¹] i : kˣ).val) := rfl
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · fin_cases i <;> fin_cases j <;>
      simp [scalarBlock,hd,weightValues,weights,eps,Fin.prod_univ_three]
  · simp
  · simp
  · fin_cases i <;> fin_cases j <;>
      simp [scalarBlock,hd,weightValues,weights,eps,Fin.prod_univ_three]

theorem diagonal_in_actor (u : Fin 3 → kˣ) :
    Matrix.GeneralLinearGroup.diagonal (weightValues weights u) ∈ actor k :=
  ⟨_,actor_diagonal u⟩

theorem actor_of_diagonal (g : Matrix.GeneralLinearGroup IX k)
    (hg : g ∈ actor k) (ho : ∀ i j, i ≠ j → g.val i j = 0) :
    ∃ u : Fin 3 → kˣ, g = Matrix.GeneralLinearGroup.diagonal (weightValues weights u) := by
  obtain ⟨⟨t,B,C⟩,rfl⟩ := hg
  rw [actorRep_val,blocks_val,singleBlock_val,singleBlock_val] at ho
  obtain ⟨b,rfl⟩ := diagonal_of_off B
    (ho (.inl 1) (.inl 2) (by decide)) (ho (.inl 2) (.inl 1) (by decide))
  obtain ⟨c,rfl⟩ := diagonal_of_off C
    (ho (.inr 1) (.inr 2) (by decide)) (ho (.inr 2) (.inr 1) (by decide))
  exact ⟨![t,b,c],actor_diagonal ![t,b,c]⟩

variable [IsAlgClosed k]

theorem actor_torus : I ≤ wtTorusIdeal k weights :=
  matrixGroupIdeal_le_of_diagonal diagonal_in_actor

theorem actor_maximal : IsMaxTorusIdeal k (A₆ ⧸ I)
    ((wtTorusIdeal k weights).map (Ideal.Quotient.mk I)) :=
  maxTorus_of_diagonal generates distinct diagonal_in_actor
    fun g hg => actor_of_diagonal g (actor_reductive.closed g hg)

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.AdjointExample
