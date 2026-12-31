import AlgGroups.Structure.Rationality.GroundSubgroup
import AlgGroups.Structure.Rationality.ScalarImmersion

/-! # Compatible ground models of two nested closed subgroups -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme.GroundQuotient

variable {F k A : Type u} [Field F] [Field k] [Algebra F k]
  [CommRing A] [HopfAlgebra F A]
local notation:max "Geo" R:max => (k ⊗[F] R)
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation "spec" => MulEquiv.toMonoidHom (Spec.mapMulEquiv (R := k) (S := Geo A) (T := k))

/-- Recover the reduced geometric subgroup as the base change of a
closed subgroup over F. -/
theorem model_of_defined (H : Subgroup (Pt (Geo A)))
    (hH : IsDefinedOver (A₀ := A) F (H.map spec)) :
    ∃ (I : Ideal A) (_ : I.IsHopfIdeal F), _root_.IsReduced (Geo (A ⧸ I)) ∧
      (pull (scalarQuotient F k I)).range = H := by
  obtain ⟨I,hi,he⟩ := hH.exists_hopfIdeal
  have hc := hH.1
  rw [algPoints,comap_map_eq_self_of_injective Spec.mapMulEquiv.injective] at he hc
  have : _root_.IsReduced (Geo A ⧸ extendIdeal F k I) := by rw [← he]; infer_instance
  have : (extendIdeal F k I).IsHopfIdeal k := isHopfIdeal_extendIdeal F k I
  refine ⟨I,hi,isReduced_tensorQuotient F k I,?_⟩
  rw [scalar_image]
  ext x
  rw [mem_killSubgroup_iff,← he]
  exact ⟨hc x,fun hx a ha => (mem_vanishingIdeal_iff _ _ _ a).mp ha x hx⟩

/-- A geometric inclusion between these reduced subgroups comes from
a ground morphism. -/
theorem subgroup_in_model [IsAlgClosed k] [Algebra.FiniteType F A]
    (I J : Ideal A) [I.IsHopfIdeal F] [J.IsHopfIdeal F]
    [_root_.IsReduced (Geo (A ⧸ J))]
    (hle : (pull (scalarQuotient F k J)).range ≤ (pull (scalarQuotient F k I)).range) :
    ∃ q : (A ⧸ I) →ₐc[F] (A ⧸ J), (pull (extendMap k q)).range =
      (pull (scalarQuotient F k J)).range.comap (pull (scalarQuotient F k I)) := by
  have hij (a : A) (ha : a ∈ I) : Ideal.Quotient.mk J a = 0 := by
    apply Algebra.TensorProduct.includeRight_injective (algebraMap F k).injective
    rw [map_zero,Algebra.TensorProduct.includeRight_apply,← scalarQuotient_tmul]
    apply eq_zero_of_forall_ofConv (k := k)
    intro y
    obtain ⟨x,hx⟩ := hle (show pull (scalarQuotient F k J) y ∈
      (pull (scalarQuotient F k J)).range from ⟨y,rfl⟩)
    change (pull (scalarQuotient F k J) y).ofConv (1 ⊗ₜ[F] a) = 0
    rw [← hx]
    change x.ofConv (scalarQuotient F k I (1 ⊗ₜ[F] a)) = 0
    rw [scalarQuotient_tmul,Ideal.Quotient.eq_zero_iff_mem.mpr ha,TensorProduct.tmul_zero,map_zero]
  let q := quotLiftBialgHom I (Bialgebra.Quotient.mkBialgHom (R := F) J) hij
  have he : (extendMap k q).comp (scalarQuotient F k I) = scalarQuotient F k J := by
    apply BialgHom.ext
    intro a
    induction a using TensorProduct.inductionOn with
    | add _ _ hx hy => rw [map_add,map_add,hx,hy]
    | tmul t x => rw [BialgHom.comp_apply,scalarQuotient_tmul,extendMap_tmul,scalarQuotient_tmul]; rfl
  have hi : Function.Injective (pull (scalarQuotient F k I)) := by
    intro x y h
    apply WithConv.ofConv_injective
    apply AlgHom.ext
    intro b
    obtain ⟨a,rfl⟩ := scalarQuotient_surjective F k I b
    exact AlgHom.congr_fun (congrArg WithConv.ofConv h) a
  refine ⟨q,?_⟩
  rw [← he,kPointsPullHom_comp,MonoidHom.range_comp,comap_map_eq_self_of_injective hi]

end AlgebraicGeometry.GroupScheme.GroundQuotient
