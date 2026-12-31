import ReductiveReps.Separability.RootDifferentials

/-! # The differential of a simply connected covering in very good characteristic -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
variable {B : Type u} [CommRing B] [HopfAlgebra k B]
  [Algebra.FiniteType k B] [IsDomain B] {J : Ideal B} [J.IsHopfIdeal k] [IsDomain (B ⧸ J)]
  {hred' : IsReductive k (Spec[k] B)} {hT' : IsMaxTorusIdeal k B J}

theorem bijective_covering (p : ℕ) [Fact p.Prime] [CharP k p]
    {t : SimpleDynkinType} (hc : t.IsCanonical) (ht : IsOfDynkinType I hred hT t)
    (hvg : t.IsVeryGoodChar p) {f : A →ₐc[k] B} {hle : I ≤ J.comap f}
    (hf : IsCentralIsogenyData f I J hred hred' hT hT' hle) :
    Function.Bijective (PointDerivation.map f) := by
  have h := hf.isRootIsogeny
  have he : Module.finrank k (PointDerivation k B) = Module.finrank k (PointDerivation k A) := by
    rw [algDim_eq_finrank_pointDerivation,algDim_eq_finrank_pointDerivation]
    exact h.algDim_eq_algDim (centraliserIdeal_maximalTorus_eq_self hred I hT)
      (centraliserIdeal_maximalTorus_eq_self hred' J hT')
  suffices hin : Function.Injective (PointDerivation.map f) from
    ⟨hin,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hin⟩
  rw [injective_iff_map_eq_zero]
  intro D hD
  refine h.eq_zero_of_map_eq_zero ?_ hD
  have hm := torusWeightProj_mem_pdWeightSpace J hT'.isTorus 0 D
  rw [pdWeightSpace_zero_of_isReductive J hred' hT'] at hm
  refine eq_zero_of_droots p hf.2.2.1.isSemisimpleGroup hc (hf.isOfDynkinType ht) hvg hm ?_
  intro β hβ
  obtain ⟨α,_,rfl⟩ := h.bijOn_roots.surjOn hβ
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (Additive.toMul α).val
  have heval : Ideal.Quotient.mk J (f a) = (Additive.toMul (charLatticeRes f I J hle α)).val := by
    change _ = quotLiftBialgHom _ _ _ (Additive.toMul α).val
    rw [← ha]; rfl
  rw [dchar_apply hm heval, ← PointDerivation.map_apply, ← map_zero (charLatticeRes f I J hle),
    ← torusWeightProj_map f I J hle hT.isTorus hT'.isTorus h.comap_eq, hD, map_zero]
  rfl

end AlgebraicGeometry.GroupScheme
