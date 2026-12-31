import AlgGroups.Structure.MatrixGroup.AdMatrix
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Converse.Generators

/-! # The augmentation subspace on the four one-dimensional blocks -/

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

local notation "𝔤" => PointDerivation k A
local notation "E" => PointDerivation.glToMatrix
local notation:max "m" x:max => Units.val (mat x)

noncomputable def plane : Submodule k 𝔤 where
  carrier := {x | (∀ i j, i ≠ j → E x i j = 0) ∧ E x 0 0 = 0 ∧
    E x 1 1 = 0 ∧ (E x).trace = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx,h₀,h₁,ht⟩ ⟨hy,g₀,g₁,gt⟩
    simp only [Set.mem_ofPred_eq,map_add,Matrix.add_apply,Matrix.trace_add,
      ht,gt,g₀,g₁,h₀,h₁,add_zero,and_true]
    intro i j hij
    rw [hx _ _ hij,hy _ _ hij,add_zero]
  smul_mem' := by
    rintro a x ⟨hx,h₀,h₁,ht⟩
    simp only [Set.mem_ofPred_eq,map_smul,Matrix.smul_apply,Matrix.trace_smul,
      ht,h₀,h₁,smul_zero,and_true]
    intro i j hij
    rw [hx _ _ hij,smul_zero]

omit [IsAlgClosed k] in
theorem plane_nontrivial : Nontrivial (plane (k := k)) := by
  let D : M := Matrix.diagonal ![0,0,1,-1,0,0]
  let x := PointDerivation.glOfMatrix D
  have he : E x = D := PointDerivation.glToMatrix_glOfMatrix _
  have hx : x ∈ plane := by
    change (∀ i j, i ≠ j → E x i j = 0) ∧ E x 0 0 = 0 ∧ E x 1 1 = 0 ∧ (E x).trace = 0
    rw [he]
    refine ⟨fun _ _ h => Matrix.diagonal_apply_ne _ h,?_,?_,?_⟩
    · rfl
    · rfl
    · simp [D,Matrix.trace_diagonal,Fin.sum_univ_succ]
  refine ⟨⟨⟨x,hx⟩,0,fun h => one_ne_zero (α := k) ?_⟩⟩
  have hz : x = 0 := congrArg Subtype.val h
  have hh : D = 0 := he.symm.trans ((congrArg _ hz).trans (map_zero _))
  exact congrArg (fun Z : M => Z 2 2) hh

omit [IsAlgClosed k] in
theorem plane_diag {x : 𝔤} (hx : x ∈ plane) :
    E x = Matrix.diagonal (Matrix.diag (E x)) := by
  ext i j
  by_cases h : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq,Matrix.diag_apply]
  · exact (hx.1 i j h).trans (Matrix.diagonal_apply_ne _ h).symm

omit [IsAlgClosed k] in
theorem plane_comm {x : 𝔤} (hx : x ∈ plane) {g : Pt} (hg : g ∈ V K) :
    E x * m g = m g * E x := by
  rw [plane_diag hx]
  ext i j
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.diag_apply,Matrix.diag_apply]
  by_cases h : block i = block j
  · have he : E x i i = E x j j := by
      rcases (show ∀ i j, block i = block j →
          i = j ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) by decide) i j h with
        rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rfl
      · exact hx.2.1.trans hx.2.2.1.symm
      · exact hx.2.2.1.trans hx.2.1.symm
    rw [he,mul_comm]
  · rw [(mem_levi _).mp hg i j h,mul_zero,zero_mul]

omit [IsAlgClosed k] in
theorem matrix_ad (g : Pt) (x : 𝔤) :
    E (Ad g x) = m g * E x * m (g⁻¹) := by
  rw [glToMatrix_Ad,← ptMatrix_inv]
  rfl

omit [IsAlgClosed k] in
theorem plane_fixed {x : 𝔤} (hx : x ∈ plane) {g : Pt} (hg : g ∈ V K) :
    Ad g x = x := by
  apply PointDerivation.glToMatrix_injective
  rw [matrix_ad,← plane_comm hx hg,mul_assoc,← Units.val_mul,← map_mul,
    mul_inv_cancel,map_one,Units.val_one,mul_one]

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.ReverseExample
