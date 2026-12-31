import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.AdjointExample.Constraints
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.AdjointExample.Torus

/-! # Vanishing of every weight in the actor's parabolic test -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix TensorProduct
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.AdjointExample

open ClassicalRoots

variable {k : Type u} [Field k] [CharP k 2]

def profile (y : Fin 3 → ℤ) (i : IX) : ℤ := ∑ l, y l * weights i l

theorem profile_left (y : Fin 3 → ℤ) :
    (fun i => profile y (.inl i)) = ![y 0,y 1,-y 1] := by
  ext i
  fin_cases i <;> simp [profile,weights,eps,Pi.single_apply]

theorem profile_right (y : Fin 3 → ℤ) :
    (fun i => profile y (.inr i)) = ![-y 0,y 2,-y 2] := by
  ext i
  fin_cases i <;> simp [profile,weights,eps,Pi.single_apply]

theorem conjugated_blocks (t : kˣ) (A B C D : SL k) :
    (actorRep k (t,A,B) * bothRep k (C,D) * (actorRep k (t,A,B))⁻¹).val =
      Matrix.fromBlocks (test t A C) 0 0 (test t⁻¹ B D) := by
  rw [actorRep_val,bothRep_val,← map_inv,← map_mul,← map_mul]
  exact blocks_val _ _

theorem profile_vanishes (y : Fin 3 → ℤ) {g : Matrix.GeneralLinearGroup IX k}
    (hg : g ∈ actor k)
    (h : ∀ m ∈ both k, ∀ i j, profile y i < profile y j → (g*m*g⁻¹).val i j = 0) :
    y = 0 := by
  obtain ⟨⟨t,A,B⟩,rfl⟩ := hg
  have hl := constraints t A (fun i => profile y (.inl i)) (by
    intro C i j hij
    have he := h _ ⟨(C,1),rfl⟩ (.inl i) (.inl j) hij
    rwa [conjugated_blocks,Matrix.fromBlocks_apply₁₁] at he)
  have hr := constraints t⁻¹ B (fun i => profile y (.inr i)) (by
    intro D i j hij
    have he := h _ ⟨(1,D),rfl⟩ (.inr i) (.inr j) hij
    rwa [conjugated_blocks,Matrix.fromBlocks_apply₂₂] at he)
  have hleft (i : Fin 3) := congrFun (profile_left y) i
  have hright (i : Fin 3) := congrFun (profile_right y) i
  simp only [hleft,hright] at hl hr
  change y 1 = -y 1 ∧ -y 1 ≤ y 0 at hl
  change y 2 = -y 2 ∧ -y 2 ≤ -y 0 at hr
  ext i
  fin_cases i
  · change y 0 = 0;omega
  · change y 1 = 0;omega
  · change y 2 = 0;omega

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.AdjointExample
