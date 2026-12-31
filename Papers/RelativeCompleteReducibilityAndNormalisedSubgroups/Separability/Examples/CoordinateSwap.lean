import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import AlgGroups.Structure.Classical.Linear

/-! # The diagonal torus and its normaliser in GL₂

Calculations for the counterexamples in Journal Remarks 5.2 and 5.3. -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.PGLTwo

variable {k : Type u} [Field k]
local notation "A" => GLHopf k (Fin 2)
local notation "Pt" => WithConv (A →ₐ[k] k)
local notation "M" => GLHopf.pointsEquiv k k (Fin 2)
local notation "Mat" => Matrix (Fin 2) (Fin 2) k

noncomputable def swap (k : Type u) [Field k] : WithConv (GLHopf k (Fin 2) →ₐ[k] k) :=
  let s : Matrix (Fin 2) (Fin 2) k := !![0,1;1,0]
  have h : s * s = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [s,Matrix.mul_apply, Fin.sum_univ_two]
  GLHopf.glPoint ⟨s,s,h,h⟩

theorem swap_val : (M (swap k)).val = !![0,1;1,0] := by
  unfold swap
  rw [GLHopf.pointsEquiv_glPoint]

theorem swap_sq : swap k * swap k = 1 := by
  apply (M).injective
  apply Units.ext
  rw [map_mul,map_one,Units.val_mul,swap_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]

theorem swap_inv : (swap k)⁻¹ = swap k := inv_eq_of_mul_eq_one_right swap_sq

noncomputable def diag (t : kˣ) : Pt :=
  let d (a : kˣ) : Mat := !![(a : k),0;0,1]
  have h (a : kˣ) : d a * d a⁻¹ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [d,Matrix.mul_apply,Fin.sum_univ_two]
  GLHopf.glPoint ⟨d t,d t⁻¹,h t,by simpa using h t⁻¹⟩

theorem diag_val (t : kˣ) : (M (diag t)).val = !![(t : k),0;0,1] := by
  unfold diag
  rw [GLHopf.pointsEquiv_glPoint]

theorem diag_noncentral {t : kˣ} (ht : t ≠ 1) : diag t ∉ center Pt := by
  intro hc
  have h := congrArg (fun g : Pt => (M g).val 0 1) (mem_center_iff.mp hc (swap k))
  simp [diag_val,swap_val,Matrix.mul_apply,Fin.sum_univ_two] at h
  exact ht (Units.ext h.symm)

variable [IsAlgClosed k]
local notation "T" => killSubgroup (k := k) (glTorusIdeal k 2)

theorem mem_torus (x : Pt) :
    x ∈ T ↔ (M x).val 0 1 = 0 ∧ (M x).val 1 0 = 0 := by
  let g := M x
  have hx : x = GLHopf.glPoint g := ((M).symm_apply_apply x).symm
  change x ∈ T ↔ g.val 0 1 = 0 ∧ g.val 1 0 = 0
  rw [hx,mem_killSubgroup_iff]
  refine ⟨fun h => ⟨eq_zero_of_killsIdeal_wtTorusIdeal h (by decide),
    eq_zero_of_killsIdeal_wtTorusIdeal h (by decide)⟩, ?_⟩
  rintro ⟨h₁,h₂⟩
  exact (isLinearSplit_gl k 2).torus_of_diagonal g (mem_top _) (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact h₁ | exact h₂ | exact absurd rfl hij)

theorem diag_mem (t : kˣ) : diag t ∈ T := by
  rw [mem_torus,diag_val]
  exact ⟨rfl,rfl⟩

theorem swap_normalises : swap k ∈ normalizer (T : Set Pt) := by
  apply mem_normalizer_iff.mpr
  intro x
  change x ∈ T ↔ swap k * x * (swap k)⁻¹ ∈ T
  rw [mem_torus,mem_torus,swap_inv]
  simp [swap_val,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,and_comm]

theorem swap_inverts {x : Pt} (hx : x ∈ T) : swap k * x * (swap k)⁻¹ * x ∈ center Pt := by
  obtain ⟨h₁,h₂⟩ := (mem_torus x).mp hx
  have h : M (swap k * x * (swap k)⁻¹ * x) ∈ center (Matrix.GeneralLinearGroup (Fin 2) k) := by
    rw [Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
    refine ⟨(M x).val 0 0 * (M x).val 1 1, ?_⟩
    rw [swap_inv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [swap_val,h₁,h₂,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,mul_comm]
  exact mem_center_iff.mpr fun y => (M).injective
    (by rw [map_mul,map_mul _ _ y,(mem_center_iff.mp h) (M y)])

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.PGLTwo
