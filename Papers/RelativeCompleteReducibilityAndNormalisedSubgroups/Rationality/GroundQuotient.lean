import AlgGroups.Structure.Morphisms.Quotient.GroundExistence
import AlgGroups.Structure.Rationality.GroundInclusion
import AlgGroups.Structure.Subgroups.ReducedNormaliser
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Rationality.Normaliser

/-! # Existence of the ground normaliser quotient in §7

For Theorems 7.4, 7.7 and 7.9 the field-of-definition hypotheses on
K, N and C give all the ground models, morphisms and geometric
reducedness assumptions used by the rational comparison theorems.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups

variable {F k A : Type u} [Field F] [Field k] [Algebra F k] [IsAlgClosed k]
  [CommRing A] [HopfAlgebra F A] [Algebra.FiniteType F A]
  {K : Ideal (k ⊗[F] A)} [K.IsHopfIdeal k]
local notation:max "Geo" R:max => (k ⊗[F] R)
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation "spec" => MulEquiv.toMonoidHom (Spec.mapMulEquiv (R := k) (S := Geo A) (T := k))
local notation "I₀" => Ideal.comap (Ideal.Quotient.mk K) (identityComponentIdeal k (Geo A ⧸ K))
local notation "N" => normaliserPoints k I₀
local notation "C" => centraliserPoints k I₀

/-- The normaliser and its quotient by the centraliser are defined
over F, with the reduced centraliser as geometric scheme kernel. -/
theorem GroundNormaliser.exists_of_defined
    (hG : IsReductive k (Spec[k] (Geo A)))
    (hK : IsReductive k (Spec[k] (Geo A ⧸ K)))
    (hd : IsDefinedOver (A₀ := A) F
      ((ClosedSubgroupScheme.ofHopfIdeal k (Geo A) K).pointsSubgroup (baseSpec k)))
    (hN : IsDefinedOver (A₀ := A) F ((N).map spec))
    (hC : IsDefinedOver (A₀ := A) F ((C).map spec)) :
    ∃ (D : Type u) (_ : CommRing D) (_ : HopfAlgebra F D) (_ : Algebra.FiniteType F D)
      (_ : _root_.IsReduced (Geo D))
      (B : Type u) (_ : CommRing B) (_ : HopfAlgebra F B) (_ : Algebra.FiniteType F B)
      (_ : _root_.IsReduced (Geo B)) (j : Geo A →ₐc[k] Geo D) (π : Geo B →ₐc[k] Geo D),
      GroundNormaliser F K j π ∧ kerIdeal π = vanishingIdeal k (Geo D) (pull π).ker ∧
      _root_.IsReduced (Geo D ⧸ kerIdeal π) := by
  have := isReduced_of_isReductive hK
  obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) K (identityComponentIdeal k (Geo A ⧸ K))
  have : IsDomain (Geo A ⧸ I₀) := isDomain_of_bialgEquiv e
  obtain ⟨I,_,hi,hn⟩ := GroundQuotient.model_of_defined N hN
  obtain ⟨J,_,hj,hc⟩ := GroundQuotient.model_of_defined C hC
  have hle : (pull (scalarQuotient F k J)).range ≤ (pull (scalarQuotient F k I)).range := by
    rw [hc,hn,centraliser_points_eq,normaliser_points_eq]
    exact centralizer_le_normalizer _
  obtain ⟨q,hq⟩ := GroundQuotient.subgroup_in_model I J hle
  rw [hc] at hq
  have hnorm : (pull (extendMap k q)).range.Normal := by
    rw [hq]
    have hm : (Subgroup.subgroupOf C N).Normal := by
      rw [normaliser_points_eq,centraliser_points_eq]
      infer_instance
    have hn' (x) := hn.le (show pull (scalarQuotient F k I) x ∈
      (pull (scalarQuotient F k I)).range from ⟨x,rfl⟩)
    constructor
    intro x hx g
    rw [mem_comap,map_mul,map_mul,map_inv]
    exact hm.conj_mem ⟨_,hn' x⟩ hx ⟨_,hn' g⟩
  obtain ⟨B,_,_,_,_,p,hs,hp,hker⟩ := GroundQuotient.exists_quotient q hnorm
  refine ⟨A ⧸ I,inferInstance,inferInstance,inferInstance,hi,B,inferInstance,inferInstance,
    inferInstance,inferInstance,scalarQuotient F k I,extendMap k p,
    ⟨hG,hK,hd,scalar_immersion _,hn,defined_extendMap _,hs,hp.trans hq⟩,?_,?_⟩
  · rw [hp,hker]
  · rw [hker]
    infer_instance

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
