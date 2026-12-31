import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Separability.Examples.CoordinateSwap

/-! # Diagonal entries modulo scalars

In PGL₂ the class of a diagonal matrix depends only on the ratio of its
diagonal entries. This gives a parametrisation by one copy of Gₘ. -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.PGLTwo

variable {k : Type u} [Field k] [IsAlgClosed k]
local notation "A" => GLHopf k (Fin 2)
local notation "Pt" => WithConv (A →ₐ[k] k)
local notation "M" => GLHopf.pointsEquiv k k (Fin 2)
local notation "T" => killSubgroup (k := k) (glTorusIdeal k 2)

theorem ratio {x : Pt} (hx : x ∈ T) : ∃ t : kˣ, diag t * x ∈ center Pt := by
  obtain ⟨h₁,h₂⟩ := (mem_torus x).mp hx
  have hdet : (M x).val.det ≠ 0 := (Matrix.isUnit_det_of_invertible _).ne_zero
  rw [Matrix.det_fin_two,h₁,zero_mul,sub_zero] at hdet
  obtain ⟨h₀,h₃⟩ := mul_ne_zero_iff.mp hdet
  let t := Units.mk0 ((M x).val 1 1 / (M x).val 0 0) (div_ne_zero h₃ h₀)
  have ht : (t : k) * (M x).val 0 0 = (M x).val 1 1 := div_mul_cancel₀ _ h₀
  have h : M (diag t * x) ∈ center (Matrix.GeneralLinearGroup (Fin 2) k) := by
    rw [Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
    refine ⟨(M x).val 1 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diag_val,h₁,h₂,Matrix.mul_apply,Fin.sum_univ_two,ht]
  exact ⟨t,mem_center_iff.mpr fun y => (M).injective
    (by rw [map_mul,map_mul _ _ y,mem_center_iff.mp h])⟩

def weights (i : Fin 2) (_ : Fin 1) : ℤ := if i = 0 then 1 else 0

theorem kills_diag (t : kˣ) : KillsIdeal k A (wtTorusIdeal.{u} k weights) (diag t) := by
  rw [← glPoint_pointsEquiv (diag t)]
  refine killsIdeal_wtTorusIdeal_of_diagonal ?_ (fun _ => t) ?_
  · intro i j hij
    rw [diag_val]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | rfl
  · intro i
    fin_cases i <;> simp [weights,diag_val]

theorem diagonal_weight (y : WithConv (DiagHopf k (DiagM.{u} 1) →ₐ[k] k)) :
    kPointsPullHom (wtBialgHom k weights) y ∈ T := by
  rw [mem_torus]
  change (wtPoint weights y.ofConv).val 0 1 = 0 ∧ (wtPoint weights y.ofConv).val 1 0 = 0
  rw [wtPoint_coe]
  exact ⟨Matrix.diagonal_apply_ne _ (by decide), Matrix.diagonal_apply_ne _ (by decide)⟩

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.PGLTwo
