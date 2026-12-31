import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Blocks

/-! # Nonempty root system with no root differences for the three-block Levi -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy

namespace ThreeBlocks
variable {k : Type u} [Field k] [IsAlgClosed k]
local notation "n" => Fin 6
local notation "A" => GLHopf k n
local notation "M" => Matrix n n k
local notation "c" => «GL».cocharOfWeights k block
local notation "K" => dynamicLeviIdeal k A c
local notation "T" => glTorusIdeal k 6
local notation "J" => Ideal.map (Ideal.Quotient.mk K) T

local notation "hw" => IsLinearSplit.closure_eq (isLinearSplit_gl k 6)
local notation "ψ" => wtPsi hw K torus_le
local notation "Φ" => rootSet J
  (IsTorusIdeal.isTorus (IsMaxTorusIdeal.toIsTorusIdeal (max_torus (k := k))))

/-- Sum the first coordinates of the three pairs. On roots this gives ±1. -/
private def alternating (v : Fin 6 → ℤ) : ℤ := v 0 + v 2 + v 4

private theorem pair (i j : n) (hi : i ≠ j) (hb : block i = block j) :
    alternating (glWeights 6 i - glWeights 6 j) = 1 ∨
    alternating (glWeights 6 i - glWeights 6 j) = -1 := by
  exact (show ∀ i j : Fin 6, i ≠ j → block i = block j →
    alternating (glWeights 6 i - glWeights 6 j) = 1 ∨
    alternating (glWeights 6 i - glWeights 6 j) = -1 by decide) i j hi hb

private theorem odd (α : CharLattice k J) (hα : α ∈ Φ) :
    alternating (ψ α).down = 1 ∨ alternating (ψ α).down = -1 := by
  obtain ⟨hz,X,hX,i,j,hα,hij⟩ := (mem_rootSet_wt_iff_psi hw K torus_le α).mp hα
  have hi : i ≠ j := fun he => hz (by rw [hα,he,sub_self])
  have hb : block i = block j := by_contra fun he => hij ((in_lie_iff _).mp hX i j he)
  rw [hα]
  exact pair i j hi hb

theorem roots :
    Nonempty (Φ) ∧ ∀ α β : Φ, α.val - β.val ∉ Φ := by
  constructor
  · let X : M := Matrix.single 0 1 1
    have hx : InLieOf K X := by
      rw [in_lie_iff]
      intro i j hij
      simp [X,Matrix.single_apply]
      rintro rfl rfl
      exact hij rfl
    let a := wtVec.{u} (glWeights 6) 0 - wtVec.{u} (glWeights 6) 1
    let α := (ψ).symm a
    have he : ψ α = a := (ψ).apply_symm_apply _
    refine ⟨⟨α,(mem_rootSet_wt_iff_psi hw K torus_le α).mpr
      ⟨?_,X,hx,0,1,he,by simp [X]⟩⟩⟩
    rw [he]
    intro hz
    have ht := congrArg (fun v => v.down 0) hz
    exact (by decide : ¬ (glWeights 6 0 - glWeights 6 1) 0 = 0) ht
  · intro α β h
    have ha := odd α.val α.property
    have hb := odd β.val β.property
    have hc := odd _ h
    rw [map_sub] at hc
    change alternating ((ψ α.val).down - (ψ β.val).down) = 1 ∨
      alternating ((ψ α.val).down - (ψ β.val).down) = -1 at hc
    simp only [alternating,Pi.sub_apply] at ha hb hc
    omega

end ThreeBlocks

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy
