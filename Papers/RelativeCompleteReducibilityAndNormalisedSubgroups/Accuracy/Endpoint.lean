import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Height
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Scalar
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Applications.RadicalCriterion

/-! # Accuracy check for the weak inequality printed in Corollary 4.4 -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy

variable {k : Type u} [Field k] [IsAlgClosed k] [CharP k 2]
local notation "S" => slGroupIdeal k (Fin 2)
local notation "A" => GLHopf k (Fin 2) ⧸ S
local notation "Pt" => WithConv (A →ₐ[k] k)
local notation "T" => slTorusIdeal k 1

omit [CharP k 2] in
private theorem component_one : componentOrder (⊤ : Subgroup Pt) = 1 := by
  have hc : closureIdentityIdeal (⊤ : Subgroup Pt) ≤ ⊥ := by
    apply closureIdentityIdeal_le
    · intro a ha
      exact Ideal.mem_bot.mpr (eq_zero_of_forall_ofConv (k := k) fun g =>
        (mem_vanishingIdeal_iff _ _ _ _).mp ha g (mem_top g))
    · intro a ha
      rw [Ideal.mem_bot.mp ha,map_zero]
  rw [componentOrder,relIndex_eq_one]
  intro x _
  apply (mem_killSubgroup_iff _ _).mpr
  intro a ha
  rw [Ideal.mem_bot.mp (hc ha),map_zero]

variable (k) in
/-- Take G = K = H = SL₂. The characteristic equals the maximum root
pairing 2h − 2 and is prime to the component order. The whole group
is relatively completely reducible with trivial unipotent radical, but
Lie(SL₂) is not semisimple under its adjoint action. -/
theorem corollary_4_4_endpoint :
    IsDomain A ∧ IsReductive k (Spec[k] A) ∧
    (∃ b : (reductiveRootDatum T (isReductive_sl k 2) (isMaxTorusIdeal_slTorus k 1)).Base,
      IsGreatest (Set.range fun i : rootSet T (isMaxTorusIdeal_slTorus k 1).isTorus =>
        serreHeight T (isReductive_sl k 2) (isMaxTorusIdeal_slTorus k 1) b i.val) 2) ∧
    componentOrder (⊤ : Subgroup Pt) = 1 ∧
    (¬ 2 ∣ componentOrder (⊤ : Subgroup Pt)) ∧
    IsRelativelyGCompletelyReducible k A (ClosedSubgroupScheme.top _) ⊤ ∧
    unipotentRadicalOfPoints (⊤ : Subgroup (Points (Spec[k] A) (baseSpec k))) = ⊥ ∧
    ¬ IsSemisimpleAd (⊥ : Ideal A) (⊤ : Subgroup Pt) := by
  have := finite_rootSet_subtype T (isMaxTorusIdeal_slTorus k 1)
  have := moduleFinite_charLattice T (isMaxTorusIdeal_slTorus k 1).isTorus
  have := isReduced_reductiveRootDatum T (isReductive_sl k 2) (isMaxTorusIdeal_slTorus k 1)
  obtain ⟨b,_⟩ := (reductiveRootDatum T (isReductive_sl k 2)
    (isMaxTorusIdeal_slTorus k 1)).exists_base_dominant 0
  refine ⟨inferInstance,isReductive_sl k 2,⟨b,endpoint b⟩,component_one,?_,
    IsRelativelyGIrreducible.isRelativelyGCompletelyReducible (fun _ h => top_le_iff.mp h),
    ?_,lie_not_semisimple⟩
  · rw [component_one]
    decide
  · have hr := unipotentRadicalOfPoints_dynamicParabolic (isReductive_sl k 2)
      (trivialCocharacter k (Spec[k] A))
    rwa [dynamicParabolic_trivial,dynamicUnipotent_trivial] at hr

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy
