import AlgGroups.Structure.MatrixGroup.DynamicBlocks
import CompleteReducibility.LeviCR
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Monomial

/-! # The rank-one parabolic in Remark 2.3 -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy

variable {k : Type u} [Field k] [IsAlgClosed k] [CharP k 2]
local notation "S" => slGroupIdeal k (Fin 2)
local notation "A" => GLHopf k (Fin 2) ⧸ S
local notation "T" => slTorusIdeal k 1
local notation "D" => killSubgroup (k := k) T

private def weight : Fin 2 → ℤ := ![1,-1]

private theorem sl_weight (i : Fin 2) : weight i = ∑ l, (1 : ℤ) * slWeights 1 i l := by
  fin_cases i <;> decide

/-- The cocharacter diag(t,t⁻¹) of SL₂. -/
noncomputable def diagonal_cochar : Cocharacter k (Spec[k] A) :=
  cocharOfWeightsWt (fun _ : Fin 1 => 1) weight sl_weight S (isLinearSplit_sl k 1).le_wtTorusIdeal

local notation "c" => diagonal_cochar (k := k)
local notation "P" => parSubgroup k k c
local notation "L" => leviSubgroup k k c
local notation "U" => uniSubgroup k k c
local notation "R" => dynamicParabolicIdeal k A c

omit [CharP k 2] in
theorem levi_torus : L = D := by
  ext x
  rw [← killsIdeal_levi_iff,diagonal_cochar,killsIdeal_dynamicLeviIdeal_wt_iff,diagonal]
  constructor
  · intro h
    exact ⟨h 0 1 (by decide),h 1 0 (by decide)⟩
  · rintro ⟨h,h'⟩ i j hij
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | exact h | exact h'

omit [CharP k 2] in
theorem borel_points : killSubgroup (k := k) R = P := by
  ext x
  rw [mem_killSubgroup_iff,killsIdeal_parabolic_iff]

omit [CharP k 2] in
theorem torus_in_borel : R ≤ T := by
  intro f hf
  refine mem_of_forall_killsIdeal (k := k) T fun x hx => ?_
  have hp := leviSubgroup_le_parSubgroup c k
    (levi_torus.ge ((mem_killSubgroup_iff T x).mpr hx))
  exact (killsIdeal_parabolic_iff k x).mpr hp f hf

omit [CharP k 2] in
theorem cochar_in_torus (t : kˣ) : cocharEval c t ∈ D := by
  rw [← levi_torus,mem_leviSubgroup_iff_commute]
  intro s
  rw [← cocharEval_mul,← cocharEval_mul,mul_comm]

theorem borel_proper : P ≠ ⊤ := by
  obtain ⟨s,_,hs⟩ := swap_normalizer (k := k)
  intro h
  have hh := (killsIdeal_parabolic_iff k s).mpr (show s ∈ P by rw [h]; exact mem_top _)
  unfold diagonal_cochar at hh
  have he : (mat s).val 1 0 = 0 :=
    (killsIdeal_dynamicParabolicIdeal_wt_iff _ _ _ _ _ s).mp hh 1 0 (by decide)
  rw [hs] at he
  exact one_ne_zero he

omit [CharP k 2] in
theorem borel_unipotent : ∃ x ∈ U, x ∉ L := by
  obtain ⟨x,hx,_⟩ := upper_transvection (1 : k)
  refine ⟨x,?_,?_⟩
  · rw [← killsIdeal_unipotent_iff,diagonal_cochar,killsIdeal_dynamicUnipotentIdeal_wt_iff]
    change (∀ i j, weight i < weight j → (mat x).val i j = 0) ∧
      ∀ i j, weight i = weight j → (mat x).val i j = if i = j then 1 else 0
    rw [hx]
    constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;> simp [weight]
  · rw [levi_torus,diagonal,hx]
    simp

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy
