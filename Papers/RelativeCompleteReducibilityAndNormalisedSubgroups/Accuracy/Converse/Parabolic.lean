import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Converse.Generators

/-! # A parabolic containing the subgroup -/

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

def line (i : n) : ℤ := if i = 0 then 1 else 0
local notation "δ" => «GL».cocharOfWeights k line

omit [IsAlgClosed k] in
theorem line_eval (s : kˣ) : cocharEval δ s ∈ V K := by
  rw [mem_levi]
  intro i j hij
  have h : i ≠ j := fun h => hij (congrArg _ h)
  change (cocharEval δ s).ofConv (glX k n i j) = _
  rw [cocharEval_apply,cocharAlg_cocharOfWeights,BialgHom.coe_toAlgHom,
    GLHopf.cocharBialgHom_glX,ite_eq_right h,map_zero]

omit [IsAlgClosed k] in
private theorem perm_par {σ : Equiv.Perm n} (hσ : tail σ) :
    (perm σ : Pt) ∈ parSubgroup k k δ := by
  rw [← killsIdeal_parabolic_iff,killsIdeal_dynamicParabolicIdeal_cocharOfWeights_iff]
  intro i j hij
  change (mat (perm σ)).val i j = 0
  rw [perm_entry,ite_eq_right]
  intro h
  subst i
  have he : σ j = 0 ↔ j = 0 := by rw [← hσ.1]; simp; rw [hσ.1]
  simp [line,he] at hij

omit [IsAlgClosed k] in
private theorem transv_par : (transv : Pt) ∈ parSubgroup k k δ := by
  rw [← killsIdeal_parabolic_iff,killsIdeal_dynamicParabolicIdeal_cocharOfWeights_iff]
  intro i j hij
  change (mat transv).val i j = 0
  have h : i ≠ j := fun h => ne_of_lt hij (congrArg _ h)
  have h' : ¬ (0 = i ∧ 1 = j) := by
    rintro ⟨rfl,rfl⟩
    exact (show ¬ line 0 < line 1 by decide) hij
  simp [mat_transv,Matrix.transvection,h,h']

theorem subgroup_par : Subgroup.map (inc Rₙ) subgroup ≤ parSubgroup k k δ := by
  rw [subgroup_image,Subgroup.closure_le]
  exact Set.insert_subset_iff.mpr
    ⟨Subgroup.mul_mem _ (perm_par cycle_tail) transv_par,
      Set.singleton_subset_iff.mpr (perm_par klein_tail)⟩

omit [IsAlgClosed k] in
theorem unit_entry {a : Pt} (ha : a ∈ uniSubgroup k k δ) (i : n) :
    (mat a).val i i = 1 := by
  rw [← killsIdeal_unipotent_iff,killsIdeal_dynamicUnipotentIdeal_cocharOfWeights_iff] at ha
  exact (ha.2 i i rfl).trans (ite_eq_left rfl)

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.ReverseExample
