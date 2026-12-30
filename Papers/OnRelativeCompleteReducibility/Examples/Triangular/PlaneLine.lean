import Papers.OnRelativeCompleteReducibility.GL.Weights.WeightOrder
import Papers.OnRelativeCompleteReducibility.Opposition.Overgroups

/-!
# The common torus step in the proof of Theorem 1.4

A cocharacter defining the plane stabilizer commutes with representatives
for the line stabilizer and its chosen opposite. The last two need not
commute. In this example a conjugated diagonal torus H is completely
reducible, yet no choice of opposite containing H can repair that step
while retaining the fixed line cocharacter. The simultaneous conjugator in
RelativeLeviMeets avoids this requirement.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

namespace PlaneLine

abbrev A (k : Type u) [Field k] := GLHopf k (Fin 3)
abbrev X (k : Type u) [Field k] := Points (Spec[k] (A k)) (baseSpec k)

def a : Fin 3 → ℤ := ![1,1,0]
def b : Fin 3 → ℤ := ![1,0,0]

noncomputable abbrev plane (k : Type u) [Field k] := GL.cocharOfWeights k a
noncomputable abbrev line (k : Type u) [Field k] := GL.cocharOfWeights k b
noncomputable abbrev regular (k : Type u) [Field k] := GL.cocharOfWeights k (a + b)

def shear (k : Type u) [Field k] : Matrix.GeneralLinearGroup (Fin 3) k :=
  transvectionGL (show (0 : Fin 3) ≠ 1 by decide) 1

noncomputable abbrev g (k : Type u) [Field k] := GL.ofMatrix k (shear k)

noncomputable abbrev moved (k : Type u) [Field k] :=
  Cocharacter.conj k ((baseSpecIsoUnit k).inv ≫ g k) (line k)

noncomputable abbrev H (k : Type u) [Field k] :=
  conjSubgroup (g k) (dynamicLevi k (A k) (regular k))

theorem H_isGCR : IsGCompletelyReducible k (A k) (H k) := by
  rw [H, isGCompletelyReducible_conj_iff]
  exact GL.isGCompletelyReducible_of_injective_weights (w := a + b)
    (by intro i j; fin_cases i <;> fin_cases j <;> decide)

theorem maximal (w : Fin 3 → ℤ) (hw : w = a ∨ w = b) :
    IsMaximalRelativeRParabolic k (A k) (ClosedSubgroupScheme.top _)
      (dynamicParabolic k (A k) (GL.cocharOfWeights k w)) := by
  apply (GL.maximal_iff_two_weights w).mpr
  refine ⟨2, 0, ?_, ?_⟩ <;> rcases hw with rfl|rfl <;> decide

section MatrixFacts

omit [IsAlgClosed k]

theorem shear_mem_plane : g k ∈ dynamicLevi k (A k) (plane k) := by
  rw [g, plane, GL.mem_dynamicLevi_cocharOfWeights_iff]
  simp [a, Fin.forall_fin_succ, shear, transvectionGL, Matrix.transvection]

theorem shear_mem_unipotent : g k ∈ dynamicUnipotent k (A k) (line k) := by
  rw [g, line, GL.ofMatrix, MulEquiv.trans_apply, ← killsIdeal_unipotent_iff_mem,
    killsIdeal_dynamicUnipotentIdeal_cocharOfWeights_iff]
  simp only [← pointsEquiv_apply_entry k, MulEquiv.apply_symm_apply]
  simp [b, Fin.forall_fin_succ, shear, transvectionGL, Matrix.transvection]

theorem shear_mem_line : g k ∈ dynamicParabolic k (A k) (line k) :=
  dynamicUnipotent_le_dynamicParabolic k (A k) _ shear_mem_unipotent

theorem moved_eq : dynamicParabolic k (A k) (moved k) = dynamicParabolic k (A k) (line k) :=
  dynamicParabolic_conj_of_mem k (A k) _ shear_mem_line

theorem regular_parabolic : dynamicParabolic k (A k) (regular k) =
    dynamicParabolic k (A k) (plane k) ⊓ dynamicParabolic k (A k) (line k) := by
  ext x
  obtain ⟨s, rfl⟩ := (GL.ofMatrix k (n := Fin 3)).surjective x
  simp [regular, plane, line, Subgroup.mem_inf, GL.mem_dynamicParabolic_cocharOfWeights_iff,
    a, b, Fin.forall_fin_succ]
  tauto

theorem regular_levi : dynamicLevi k (A k) (regular k) =
    dynamicLevi k (A k) (plane k) ⊓ dynamicLevi k (A k) (line k) := by
  ext x
  obtain ⟨s, rfl⟩ := (GL.ofMatrix k (n := Fin 3)).surjective x
  simp [regular, plane, line, Subgroup.mem_inf, GL.mem_dynamicLevi_cocharOfWeights_iff,
    a, b, Fin.forall_fin_succ]
  tauto

theorem H_le_plane : H k ≤ dynamicLevi k (A k) (plane k) := by
  intro x hx
  rw [H, mem_conjSubgroup_iff, regular_levi] at hx
  have h := mul_mem (mul_mem shear_mem_plane hx.1) (inv_mem shear_mem_plane)
  simpa only [mul_inv_cancel_left, mul_inv_cancel_right, mul_assoc, mul_inv_cancel, one_mul, mul_one]
    using h

theorem H_le_moved : H k ≤ dynamicLevi k (A k) (moved k) := by
  intro x hx
  rw [H, mem_conjSubgroup_iff, regular_levi] at hx
  exact (mem_dynamicLevi_conj_iff k _ _ _ x).mpr hx.2

end MatrixFacts

theorem H_not_le_line : ¬ H k ≤ dynamicLevi k (A k) (line k) := by
  intro h
  classical
  obtain ⟨v, hx⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset k)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  obtain ⟨hv, hv'⟩ := hx
  let t := Units.mk0 v hv
  have ht : t ≠ 1 := fun he => hv' (congrArg Units.val he)
  let y := Matrix.GeneralLinearGroup.diagonal (![t,1,1] : Fin 3 → kˣ)
  have hy : GL.ofMatrix k y ∈ dynamicLevi k (A k) (regular k) := by
    apply (GL.mem_dynamicLevi_cocharOfWeights_iff _ _ _).mpr
    intro i j hij
    change (Matrix.diagonal fun l : Fin 3 => ((![t,1,1] : Fin 3 → kˣ) l : k)) i j = 0
    exact Matrix.diagonal_apply_ne _ (ne_of_apply_ne _ hij)
  have hx : g k * GL.ofMatrix k y * (g k)⁻¹ ∈ H k := by
    rw [H, mem_conjSubgroup_iff]
    simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using hy
  have he := h hx
  rw [g, ← map_inv, ← map_mul, ← map_mul, line, GL.mem_dynamicLevi_cocharOfWeights_iff] at he
  have hz := he 0 1 (by decide)
  change ((shear k).val * Matrix.diagonal (fun l : Fin 3 => ((![t,1,1] : Fin 3 → kˣ) l : k)) *
    (shear k).inv) 0 1 = 0 at hz
  simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal_apply, shear,
    transvectionGL, Matrix.transvection] at hz
  change -(t : k) + (1 : Matrix (Fin 3) (Fin 3) k) 1 1 = 0 at hz
  rw [Matrix.one_apply_eq] at hz
  exact ht (Units.ext (by change (t : k) = 1; linear_combination -hz))

omit [IsAlgClosed k] in
theorem H_le_flag : H k ≤ dynamicParabolic k (A k) (regular k) := by
  rw [regular_parabolic, ← moved_eq]
  exact le_inf (H_le_plane.trans (dynamicLevi_le_dynamicParabolic _ _ _))
    (H_le_moved.trans (dynamicLevi_le_dynamicParabolic _ _ _))

theorem H_not_le_negative_flag : ¬ H k ≤ dynamicParabolic k (A k) (regular k).neg := by
  intro h
  have hl := (le_dynamicLevi_iff _).mpr ⟨H_le_flag, h⟩
  rw [regular_levi] at hl
  exact H_not_le_line (hl.trans inf_le_right)

/-- No choice of opposite to the line parabolic containing H can be
represented in a common torus with the fixed line cocharacter. -/
theorem no_commuting_opposite {ρ : Cocharacter k (Spec[k] (A k))}
    (hp : dynamicParabolic k (A k) ρ.neg = dynamicParabolic k (A k) (line k))
    (hh : H k ≤ dynamicParabolic k (A k) ρ) :
    ¬ CocharFactorsThrough (dynamicLeviIdeal k (A k) (line k)) ρ := by
  intro h
  have he := dynamicLevi_eq_of_commute_of_parabolic_eq (glHopf_isReductive k 3)
    (CocharFactorsThrough.neg _ h) hp.symm
  apply H_not_le_line (k := k)
  rw [he, dynamicLevi_neg, le_dynamicLevi_iff, hp]
  exact ⟨hh, H_le_moved.trans ((dynamicLevi_le_dynamicParabolic _ _ _).trans moved_eq.le)⟩

/-- The two individual commutations with the plane cocharacter give
no common torus, even under the maximal and complete reducibility
hypotheses used in the proof of Theorem 1.4. -/
theorem common_torus_step (k : Type u) [Field k] [IsAlgClosed k] :
    let c := plane k
    let d := line k
    let ρ := (moved k).neg
    IsReductive k (Spec[k] (A k)) ∧ IsGCompletelyReducible k (A k) (H k) ∧
    IsMaximalRelativeRParabolic k (A k) (ClosedSubgroupScheme.top _) (dynamicParabolic k (A k) c) ∧
    IsMaximalRelativeRParabolic k (A k) (ClosedSubgroupScheme.top _) (dynamicParabolic k (A k) d) ∧
    dynamicParabolic k (A k) (regular k) =
      dynamicParabolic k (A k) c ⊓ dynamicParabolic k (A k) d ∧
    H k ≤ dynamicParabolic k (A k) (regular k) ∧
    g k ∈ dynamicUnipotent k (A k) d ∧
    H k ≤ dynamicLevi k (A k) c ∧ H k ≤ dynamicLevi k (A k) ρ ∧
    dynamicParabolic k (A k) ρ.neg = dynamicParabolic k (A k) d ∧
    CocharFactorsThrough (dynamicLeviIdeal k (A k) c) d ∧
    CocharFactorsThrough (dynamicLeviIdeal k (A k) c) ρ ∧
    ¬ (∃ I : Ideal (A k), IsTorusIdeal k (A k) I ∧
      CocharFactorsThrough I d ∧ CocharFactorsThrough I ρ) ∧
    ¬ H k ≤ dynamicParabolic k (A k) (regular k).neg := by
  have hd := GL.weights_factor_levi (k := k) a b
  have hρ : H k ≤ dynamicLevi k (A k) (moved k).neg := by
    rw [dynamicLevi_neg]
    exact H_le_moved
  have he : dynamicParabolic k (A k) (moved k).neg.neg = dynamicParabolic k (A k) (line k) := by
    rw [Cocharacter.neg_involutive k _, moved_eq]
  refine ⟨glHopf_isReductive k 3, H_isGCR, maximal a (.inl rfl), maximal b (.inr rfl),
    regular_parabolic, H_le_flag, shear_mem_unipotent, H_le_plane, hρ, he, hd,
    CocharFactorsThrough.neg _ (hd.conj_in_levi shear_mem_plane), ?_, H_not_le_negative_flag⟩
  rintro ⟨I, ht, h₁, h₂⟩
  have := ht.isHopfIdeal
  exact no_commuting_opposite he (hρ.trans (dynamicLevi_le_dynamicParabolic _ _ _))
    (cocharFactorsThrough_dynamicLeviIdeal_of_torus _ ht.isTorus h₁ h₂)

end PlaneLine
end AlgebraicGeometry.GroupScheme
