import AlgGroups.Structure.Lie.CocharacterDifferential
import ReductiveReps.Lie.PositiveStabiliser

/-! # A fixed cocharacter with a free, transitive contracting action

The differential of the sum of the positive coroots can be changed
arbitrarily in the positive weight spaces, uniquely, by conjugation
in the contracting subgroup. The choice is fixed by every automorphism
fixing the original cocharacter.
-/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.LieCorrection

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] [IsDomain A]
local notation "L" => PointDerivation k A
local notation "G" => WithConv (A →ₐ[k] k)
local notation:max "pull" f:max => kPointsPullHom (k := k) f

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
private theorem ad_injective (g : G) : Function.Injective (Ad g) := by
  intro x y h
  have he := congrArg (Ad g⁻¹) h
  rwa [← Ad_mul_apply',← Ad_mul_apply',inv_mul_cancel,map_one,one_apply_eq_self,one_apply_eq_self] at he

variable (T : Ideal A) [T.IsHopfIdeal k] [IsDomain (A ⧸ T)]
    (hr : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A T)

/-- The cocharacter d may be chosen for every c without requiring c
to lie in the fixed maximal torus T. -/
theorem exists_fixed_cochar (b : (reductiveRootDatum T hr hT).Base)
    (p : ℕ) [CharP k p] (hp : AboveTwiceCoxeter T hr hT b p)
    (c : Cocharacter k (Spec[k] A)) :
    ∃ d : Cocharacter k (Spec[k] A),
      cocharDer k d ∈ dynWeightSpace c 0 ∧
      (∀ e : A ≃ₐc[k] A, (∀ t, pull e.toBialgHom (cocharEval c t) = cocharEval c t) →
        ∀ t, pull e.toBialgHom (cocharEval d t) = cocharEval d t) ∧
      (∀ E : L, (∀ i ≤ 0, pdWeightProj c i E = 0) →
        ∃ u ∈ uniSubgroup k k c, Ad u (cocharDer k d) = cocharDer k d + E) ∧
      (∀ u ∈ uniSubgroup k k c, Ad u (cocharDer k d) = cocharDer k d → u = 1) := by
  obtain ⟨g,hc⟩ := exists_cocharFactorsThrough_cocharConj c hT
  let y := cocharLatticeOf T _ hc
  obtain ⟨d,hd,he⟩ := exists_cocharLatticeOf_eq T hT.isTorus (positiveCorootSum T hr hT y)
  have hunit (α : CharLattice k T) (hα : α ∈ rootSet T hT.isTorus) (ha : 0 < y α) :
      (cocharLatticeOf T d hd α : k) ≠ 0 := by
    rw [he]
    exact positiveCorootSum_unit T hr hT b p hp y hα ha
  refine ⟨cocharConj g⁻¹ d,?_,fixed_after_conjugation g c d
    (positiveCorootSum_fixed T hr hT _ _ hc hd he),?_,?_⟩
  · have hw : cocharDer k d ∈ pdWeightSpace T hT.isTorus 0 := by
      rw [pdWeightSpace_zero_of_isReductive T hr hT]
      exact cocharDer_mem_pointDerivationKill T hd
    have hm := mem_dynWeightSpace_of_mem_pdWeightSpace T hT.isTorus _ hc hw
    rw [map_zero,mem_dynWeightSpace_iff] at hm
    rw [mem_dynWeightSpace_iff,cocharDer_conj]
    apply ad_injective g
    rw [← pdWeightProj_cocharConj_Ad,Ad_apply_Ad_inv,hm]
  · intro E hE
    obtain ⟨v,hv,h⟩ := positive_orbit T hr hT _ _ hc hd hunit (Ad g E)
      (fun i hi => by rw [pdWeightProj_cocharConj_Ad,hE i hi,map_zero])
    refine ⟨_,(mem_uniSubgroup_conj_iff _ _ _).mp hv,?_⟩
    rw [cocharDer_conj,Ad_mul_apply',Ad_apply_Ad_inv,Ad_mul_apply',h,map_add,
      ← Ad_mul_apply' g⁻¹ g,inv_mul_cancel,map_one,one_apply_eq_self]
  · intro u hu h
    have hv : g * u * g⁻¹ ∈ uniSubgroup k k (cocharConj g c) := by
      rw [mem_uniSubgroup_conj_iff,← mul_assoc g⁻¹,inv_mul_cancel_left,inv_mul_cancel_right]
      exact hu
    rw [cocharDer_conj] at h
    have hfix : Ad (g * u * g⁻¹) (cocharDer k d) = cocharDer k d := by
      rw [Ad_mul_apply',Ad_mul_apply',h,Ad_apply_Ad_inv]
    have h' := positive_stabiliser T hr hT _ _ hc hd hunit hv hfix
    simpa [mul_assoc] using congrArg (fun x => g⁻¹ * x * g) h'

end AlgebraicGeometry.GroupScheme.LieCorrection
