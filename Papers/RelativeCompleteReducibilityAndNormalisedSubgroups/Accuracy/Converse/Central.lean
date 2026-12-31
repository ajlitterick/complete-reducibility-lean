import AlgGroups.Structure.Lie.Cochar
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Converse.Levi

/-! # Diagonal directions in the Lie algebra of the centraliser -/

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

private def label (i : n) : n := if i = 1 then 0 else i

private theorem label_eq (i j : n) (h : block i = block j) : label i = label j := by
  exact (show ∀ i j, block i = block j → label i = label j by decide) i j h

private def indicator (a i : n) : ℤ := if a = label i then 1 else 0

local notation "Z" => vanishingIdeal k A C
local notation:max "diag" a:max => «GL».cocharOfWeights k (indicator a)

private theorem central_diag (a : n) :
    cocharDer k (diag a) ∈ pointDerivationKill (k := k) Z := by
  have := isDomain_dynamicLevi c
  refine cocharDer_mem_pointDerivationKill Z
    ((cocharFactorsThrough_iff_forall_cocharEval _ _).mpr fun t =>
      (mem_killSubgroup_iff _ _).mp (le_killSubgroup_vanishingIdeal C ?_))
  refine (central_iff K _).mpr fun y hy => ?_
  refine (killsIdeal_dynamicLeviIdeal_iff_commute (diag a) y).mp ?_ t
  refine (killsIdeal_dynamicLeviIdeal_cocharOfWeights_iff _ _).mpr fun i j hij =>
    (mem_levi _).mp hy i j fun h => hij ?_
  simp only [indicator,label_eq i j h]

omit [IsAlgClosed k] in
private theorem diag_matrix (a i j : n) :
    PointDerivation.glToMatrix (cocharDer k (diag a)) i j =
      if i = j then (indicator a i : k) else 0 := by
  rw [PointDerivation.glToMatrix_apply,cocharDer_apply,cocharAlg_cocharOfWeights]
  change ((PointDerivation.gmEquiv k).symm (1 : k) : PointDerivation k (GmHopf k))
    (GLHopf.cocharBialgHom k (indicator a) (glX k n i j)) = _
  rw [GLHopf.cocharBialgHom_glX]
  split
  · exact (gmDer_single _ (1 : k)).trans (one_mul _)
  · exact map_zero _

theorem central_lie (x : PointDerivation k (A ⧸ Rₙ))
    (hd : PointDerivation.glToMatrix (subgroupLieMap k Rₙ x) 0 0 =
      PointDerivation.glToMatrix (subgroupLieMap k Rₙ x) 1 1)
    (h₁ : PointDerivation.glToMatrix (subgroupLieMap k Rₙ x) 0 1 = 0)
    (h₂ : PointDerivation.glToMatrix (subgroupLieMap k Rₙ x) 1 0 = 0) :
    subgroupLieMap k Rₙ x ∈ pointDerivationKill (k := k) Z := by
  let X := PointDerivation.glToMatrix (subgroupLieMap k Rₙ x)
  have hsum : subgroupLieMap k Rₙ x = ∑ a : n, X a a • cocharDer k (diag a) := by
    apply PointDerivation.glToMatrix_injective
    ext i j
    rw [map_sum,Matrix.sum_apply]
    simp only [map_smul,Matrix.smul_apply,diag_matrix,smul_eq_mul]
    by_cases h : i = j
    · subst j
      simp [indicator]
      by_cases hi : i = 1
      · subst i
        exact hd.symm
      · simp [label,hi,X]
    · simp only [ite_eq_right h,mul_zero,Finset.sum_const_zero]
      by_cases hb : block i = block j
      · rcases (show ∀ i j, i ≠ j → block i = block j →
            (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) by decide) i j h hb with
          ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact h₁
        · exact h₂
      exact lie_entries x i j hb
  rw [hsum]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (central_diag a)

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.ReverseExample
