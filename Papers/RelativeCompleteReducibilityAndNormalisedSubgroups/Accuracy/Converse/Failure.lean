import CompleteReducibility.Relative.Actors
import CompleteReducibility.Relative.QuotientCriterion
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Converse.Parabolic

/-! # Failure of relative complete reducibility -/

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

local notation "δ" => «GL».cocharOfWeights k line

omit [IsAlgClosed k] in
private theorem pair_entry {x : Pt} (hx : x ∈ V K) (Y : M) :
    ((mat x).val * Y) 0 1 =
    (mat x).val 0 0 * Y 0 1 + (mat x).val 0 1 * Y 1 1 := by
  rw [Matrix.mul_apply,← Finset.sum_subset (Finset.subset_univ ({0,1} : Finset n))]
  · rw [Finset.sum_insert (by decide),Finset.sum_singleton]
  · intro i _ hi
    have hb : block 0 ≠ block i :=
      (show ∀ i : n, i ∉ ({0,1} : Finset n) → block 0 ≠ block i by decide) i hi
    rw [(mem_levi x).mp hx _ _ hb,zero_mul]

omit [IsAlgClosed k] in
private theorem turn_entries (Y : M) :
    ((mat turn).val * Y) 0 1 = Y 0 1 + Y 1 1 ∧ ((mat turn).val * Y) 1 1 = Y 1 1 := by
  rw [turn,map_mul,Units.val_mul,mul_assoc,mat_perm,PEquiv.toMatrix_toPEquiv_mul,
    Matrix.submatrix_apply,Matrix.submatrix_apply,mat_transv,Matrix.transvection,
    add_mul,one_mul,Matrix.add_apply,Matrix.add_apply]
  change Y 0 1 + ((Matrix.single 0 1 1 : M) * Y) 0 1 = _ ∧
    Y 1 1 + ((Matrix.single 0 1 1 : M) * Y) 1 1 = _
  rw [Matrix.single_mul_apply_same,one_mul,Matrix.single_mul_apply_of_ne _ _ _ _ _ (by decide),
    add_zero]
  exact ⟨rfl,rfl⟩

omit [IsAlgClosed k] in
private theorem turn_conjugate {a : Pt} (ha : a ∈ uniSubgroup k k δ) (hk : a ∈ V K) :
    (mat (a⁻¹ * turn * a)).val 0 1 = 1 := by
  have h₀ := unit_entry (Subgroup.inv_mem _ ha) 0
  have h₁ := unit_entry ha 1
  have hz := pair_entry (Subgroup.inv_mem _ hk) (mat a).val
  rw [← Units.val_mul,← map_mul,inv_mul_cancel,map_one,Units.val_one,Matrix.one_apply,
    ite_eq_right (by decide),h₀,h₁,one_mul,mul_one] at hz
  rw [mul_assoc,map_mul,map_mul,Units.val_mul,Units.val_mul,pair_entry (Subgroup.inv_mem _ hk),
    (turn_entries _).1,(turn_entries _).2,h₀,h₁,one_mul,mul_one,add_right_comm,← hz,zero_add]

theorem failure :
    ¬ IsRelativelyGCompletelyReducible k A (ClosedSubgroupScheme.ofHopfIdeal k A K)
      ((Subgroup.map (inc Rₙ) subgroup).map
        (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
  rw [actor_test (glHopf_isReductive k 6)]
  intro h
  obtain ⟨a,ha,hk,hl⟩ := h δ line_eval subgroup_par
  have ht := hl turn (by rw [subgroup_image]; exact Subgroup.subset_closure (.inl rfl))
  rw [← killsIdeal_levi_iff,killsIdeal_dynamicLeviIdeal_cocharOfWeights_iff] at ht
  exact one_ne_zero ((turn_conjugate ha hk).symm.trans (ht 0 1 (by decide)))

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.ReverseExample
