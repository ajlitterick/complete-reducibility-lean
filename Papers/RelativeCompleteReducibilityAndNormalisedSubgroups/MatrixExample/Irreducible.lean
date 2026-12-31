import CompleteReducibility.Relative.DiagonalWeights
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.MatrixExample.Line

/-! # Relative irreducibility of the line stabiliser

A nontrivial cocharacter of an orthogonal group of degree at least
three has two weights above its minimum, counted with multiplicity.
Conjugating to the standard maximal torus reduces the assertion to
the coordinate flag calculation. -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.MatrixExample
open FlagParabolics «GL» Orth

variable {k : Type u} [Field k] [IsAlgClosed k] {n : Type} [Fintype n] [DecidableEq n]
local notation:max "A" => GLHopf k n

private theorem two_weights {r : ℕ} {w : n → Fin r → ℤ}
    (hw : AddSubgroup.closure (Set.range w) = ⊤)
    (K : Ideal A) [K.IsHopfIdeal k] [IsDomain (A ⧸ K)] (hK : K ≤ wtTorusIdeal k w)
    (hT : IsMaxTorusIdeal k (A ⧸ K) ((wtTorusIdeal k w).map (Ideal.Quotient.mk K)))
    (hw' : ∀ y : Fin r → ℤ, y ≠ 0 →
      let z (i : n) := ∑ l, y l * w i l
      ∃ i j s, i ≠ j ∧ z s < z i ∧ z s < z j) (a : n) :
    IsRelativelyGIrreducible k A (ClosedSubgroupScheme.ofHopfIdeal k A K) (stabiliser k a) := by
  apply isRelativelyGIrreducible_of_weight_test hw K hK hT
  intro x _ y hp
  by_contra hn
  obtain ⟨i,j,s,hij,hi,hj⟩ := hw' y hn
  exact no_two a (Spec.mapMulEquiv x) _ hp hij hi hj

/-- Even degree at least four. -/
theorem irreducible_D {r : ℕ} (hr : 2 ≤ r) (a : Fin r ⊕ Fin r) :
    IsRelativelyGIrreducible k _ (ClosedSubgroupScheme.ofHopfIdeal k _ (soD k r))
      (stabiliser k a) := by
  refine two_weights (closure_orthWeightsD r) _ (soIdeal_qD_le_wtTorusIdeal k r)
    (isMaxTorusIdeal_torusIdealD k r) ?_ a
  intro y hy z
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
  have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr hr
  obtain ⟨j,hj⟩ := exists_ne i
  change y i ≠ 0 at hi
  have h₁ (m) : z (.inl m) = y m := by simp [z,ClassicalRoots.eps,Pi.single_apply]
  have h₂ (m) : z (.inr m) = -y m := by simp [z,ClassicalRoots.eps,Pi.single_apply]
  by_cases hj' : 0 ≤ y j
  · rcases lt_or_gt_of_ne hi with h|h
    · exact ⟨.inr i,.inl j,.inl i,by simp,by rw [h₁,h₂];omega,by rw [h₁,h₁];omega⟩
    · exact ⟨.inl i,.inl j,.inr i,by simp [Ne.symm hj],by rw [h₂,h₁];omega,by rw [h₂,h₁];omega⟩
  · rcases lt_or_gt_of_ne hi with h|h
    · exact ⟨.inr i,.inr j,.inl i,by simp [Ne.symm hj],by rw [h₁,h₂];omega,by rw [h₁,h₂];omega⟩
    · exact ⟨.inl i,.inr j,.inr i,by simp,by rw [h₂,h₁];omega,by rw [h₂,h₂];omega⟩

/-- Odd degree, including characteristic two. -/
theorem irreducible_B {r : ℕ} (a : Option (Fin r ⊕ Fin r)) :
    IsRelativelyGIrreducible k _ (ClosedSubgroupScheme.ofHopfIdeal k _ (soB k r))
      (stabiliser k a) := by
  refine two_weights (closure_orthWeightsB r) _ (soIdeal_qB_le_wtTorusIdeal k r)
    (isMaxTorusIdeal_torusIdealB k r) ?_ a
  intro y hy z
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
  change y i ≠ 0 at hi
  have h₁ : z (some (.inl i)) = y i := by simp [z,ClassicalRoots.eps,Pi.single_apply]
  have h₂ : z (some (.inr i)) = -y i := by simp [z,ClassicalRoots.eps,Pi.single_apply]
  have h₀ : z none = 0 := by simp [z]
  rcases lt_or_gt_of_ne hi with h|h
  · exact ⟨some (.inr i),none,some (.inl i),by simp,by omega,by omega⟩
  · exact ⟨some (.inl i),none,some (.inr i),by simp,by omega,by omega⟩

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.MatrixExample
