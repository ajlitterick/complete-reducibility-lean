import Mathlib.Data.Matrix.PEquiv
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Converse.Levi

/-! # Permutation matrices in the normaliser -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.ReverseExample

variable {k : Type u} [Field k] [IsAlgClosed k]
local notation "n" => Fin 6
local notation "A" => GLHopf k n
local notation "Pt" => WithConv (A →ₐ[k] k)
local notation "M" => Matrix n n k
local notation "c" => «GL».cocharOfWeights k block
local notation "K" => dynamicLeviIdeal k A c
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)
local notation "N" => normaliserPoints k K
local notation "C" => centraliserPoints k K
local notation "Rₙ" => vanishingIdeal k A N
local notation "Npts" => WithConv ((A ⧸ Rₙ) →ₐ[k] k)
local notation "mat" => GLHopf.pointsEquiv k k n

open Equiv

private def permutationMatrix : Perm n →* M where
  toFun σ := σ⁻¹.toPEquiv.toMatrix
  map_one' := by
    ext i j
    simp [PEquiv.toMatrix_apply,Matrix.one_apply]
  map_mul' σ τ := by
    rw [mul_inv_rev,Perm.mul_def,toPEquiv_trans,PEquiv.toMatrix_trans]

noncomputable def perm : Perm n →* Pt :=
  (MulEquiv.symm mat).toMonoidHom.comp (MonoidHom.toHomUnits permutationMatrix)

omit [IsAlgClosed k] in
theorem mat_perm (σ : Perm n) : (mat (perm σ)).val = σ⁻¹.toPEquiv.toMatrix := by
  unfold perm
  rw [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.apply_symm_apply]
  rfl

omit [IsAlgClosed k] in
theorem perm_entry (σ : Perm n) (i j : n) :
    (mat (perm σ)).val i j = if i = σ j then 1 else 0 := by
  simp only [mat_perm,PEquiv.toMatrix_apply,toPEquiv_apply,Option.mem_def,
    Option.some.injEq,Perm.inv_eq_iff_eq]

omit [IsAlgClosed k] in
theorem perm_conj (σ : Perm n) (X : M) (i j : n) :
    ((mat (perm σ)).val * X * (mat (perm σ)⁻¹).val) i j = X (σ⁻¹ i) (σ⁻¹ j) := by
  rw [← map_inv,mat_perm,mat_perm,inv_inv,PEquiv.toMatrix_toPEquiv_mul,
    PEquiv.mul_toMatrix_toPEquiv]
  rfl

/-- The permutations in the example fix the two coordinates of the large block. -/
def tail (σ : Perm n) : Prop := σ 0 = 0 ∧ σ 1 = 1

private theorem block_perm (σ : Perm n) (hσ : tail σ) (i j : n) :
    block (σ i) = block (σ j) ↔ block i = block j := by
  have h : ∀ i j, block i = block j ↔ i = j ∨ i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by
    decide
  rw [h,h i j,← hσ.1,← hσ.2]
  simp
  rw [hσ.1,hσ.2]

theorem perm_normalises (σ : Perm n) (hσ : tail σ) : (perm σ : Pt) ∈ N := by
  have := isDomain_dynamicLevi c
  rw [normaliser_points_eq,mem_normalizer_iff]
  intro x
  change x ∈ V K ↔ (perm σ : Pt) * x * (perm σ)⁻¹ ∈ V K
  rw [mem_levi,mem_levi,map_mul,map_mul,Units.val_mul,Units.val_mul]
  simp only [perm_conj]
  constructor
  · intro h i j hij
    refine h _ _ fun he => hij ?_
    simpa using (block_perm σ hσ _ _).mpr he
  · intro h i j hij
    simpa using h (σ i) (σ j) (mt (block_perm σ hσ i j).mp hij)

omit [IsAlgClosed k] in
theorem swap_levi : (perm (swap 0 1) : Pt) ∈ V K := by
  rw [mem_levi]
  intro i j hij
  rw [perm_entry,ite_eq_right]
  intro h
  exact hij (h ▸ (show ∀ j : n, block (swap 0 1 j) = block j by decide) j)

def cycle : Perm n := swap 2 3 * swap 3 4

def klein : Perm n := swap 2 3 * swap 4 5

theorem cycle_tail : tail cycle := by constructor <;> decide
theorem klein_tail : tail klein := by constructor <;> decide

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.ReverseExample
