import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Separability.Examples.CoordinateSwap

/-! # In degree two the diagonal normaliser has two cosets -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.PGLTwo

variable {k : Type u} [Field k] [IsAlgClosed k]
local notation "A" => GLHopf k (Fin 2)
local notation "Pt" => WithConv (A →ₐ[k] k)
local notation "M" => GLHopf.pointsEquiv k k (Fin 2)
local notation "T" => killSubgroup (k := k) (glTorusIdeal k 2)

theorem exists_unit_ne_one (k : Type u) [Field k] [IsAlgClosed k] : ∃ t : kˣ, t ≠ 1 := by
  classical
  obtain ⟨a,ha⟩ := Infinite.exists_notMem_finset ({0,1} : Finset k)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ha
  exact ⟨Units.mk0 a ha.1,fun he => ha.2 (congrArg Units.val he)⟩

private theorem row_zero {x : Pt} (hx : x ∈ normalizer (T : Set Pt)) (i : Fin 2) :
    (M x).val i 0 = 0 ∨ (M x).val i 1 = 0 := by
  obtain ⟨t,ht⟩ := exists_unit_ne_one k
  let y := x * diag t * x⁻¹
  have hy : y ∈ T := (mem_normalizer_iff.mp hx _).mp (diag_mem t)
  obtain ⟨h₀,h₁⟩ := (mem_torus y).mp hy
  have he : x * diag t = y * x := by simp [y]
  have hm (j : Fin 2) :
      (M x).val i 0 * (M (diag t)).val 0 j + (M x).val i 1 * (M (diag t)).val 1 j =
      (M y).val i i * (M x).val i j := by
    have h := congrArg (fun z : Pt => (M z).val i j) he
    fin_cases i <;> simpa [Matrix.mul_apply,Fin.sum_univ_two,h₀,h₁] using h
  have a := hm 0
  have b := hm 1
  simp [diag_val] at a b
  by_cases h : (M x).val i 1 = 0
  · exact .inr h
  have hyi : (M y).val i i = 1 :=
    mul_right_cancel₀ h (b.symm.trans (one_mul _).symm)
  rw [hyi,one_mul] at a
  refine .inl (by_contra fun h₀' => ht ?_)
  exact Units.ext (mul_left_cancel₀ h₀' (a.trans (mul_one _).symm))

theorem monomial {x : Pt} (hx : x ∈ normalizer (T : Set Pt)) :
    x ∈ T ∨ x * swap k ∈ T := by
  have hdet : (M x).val.det ≠ 0 := (Matrix.isUnit_det_of_invertible _).ne_zero
  rw [Matrix.det_fin_two] at hdet
  rcases row_zero hx 0 with ha|hb <;> rcases row_zero hx 1 with hc|hd
  · simp [ha,hc] at hdet
  · right
    rw [mem_torus]
    simp [swap_val,Matrix.mul_apply,Fin.sum_univ_two,ha,hd]
  · exact .inl ((mem_torus x).mpr ⟨hb,hc⟩)
  · simp [hb,hd] at hdet

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.PGLTwo
