import AlgGroups.Structure.Radical.ConnectedImage
import AlgGroups.Structure.Subgroups.IntegralComponent
import AlgGroups.Structure.Subgroups.ReducedNormaliser
import ReductiveReps.Separability.AdjointComplement
import ReductiveReps.Weights.EndomorphismAction
import CompleteReducibility.Relative.IntrinsicCriterion
import CompleteReducibility.ToralKernelCR
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Separability.GeneralLinear

/-! # The connected image in Journal Corollary 4.6

Apply Theorem 5 to the image in GL(V), where the hypothesis on
V ⊗ V* supplies both the reductive pair and the semisimplicity of its
Lie algebra. Reflect complete reducibility along the nondegenerate
representation. -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u v
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A]
  {W : Type v} [AddCommGroup W] [Module k W] [Module.Finite k W]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (Bialgebra.Quotient.mkBialgHom (R := k) I)
local notation:max "pts" D:max => MulEquiv.toMonoidHom (Spec.mapMulEquiv (R := k) (S := D) (T := k))

theorem cr_of_tensor_semisimple (hA : IsReductive k (Spec[k] A))
    (ρ : Representation k (Pt A) W) (hρ : IsRational ρ)
    (hT : IsTorusIdeal k A (closureIdentityIdeal ρ.ker))
    (H : Subgroup (Pt A))
    (hss : ((ρ.tprod ρ.dual).restrict H).IsSemisimpleRepresentation) :
    IsGCompletelyReducible k A (H.map (pts A)) := by
  classical
  let m := Module.finrank k W
  let b := Module.finBasis k W
  let B := GLHopf k (Fin m)
  obtain ⟨f,hf⟩ := exists_glHopf hρ b
  obtain ⟨e,he⟩ := tensor_lie ρ b f hf
  let K := vanishingIdeal k B (pull f).range
  obtain ⟨hd,hr,q,hi,hs,hq⟩ := connected_reductive_projection hA f
  have hmap : H.map (pull f) = (H.map (pull q)).map (inc K) :=
    (congrArg (fun j => H.map j) hq.symm).trans (Subgroup.map_map _ _ _).symm
  have hk : (pull q).ker = ρ.ker := by
    refine Eq.trans ?_ ((congrArg MonoidHom.ker hq).trans (tensor_kernel ρ b f hf))
    ext x
    rw [MonoidHom.mem_ker,MonoidHom.mem_ker,MonoidHom.comp_apply,
      ← (kPointsPullHom_mk_injective K).eq_iff,map_one]
  have hl : H.map (pull f) ≤ V K := by
    rw [hmap]
    exact (Subgroup.map_le_range _ _).trans (inc_range K).le
  have hn : H.map (pull f) ≤ normaliserPoints k K := by
    rw [normaliser_points_eq]
    exact hl.trans le_normalizer
  obtain ⟨hp,had⟩ := pair_of_semisimple_ad _ _ _ e he hss K (stable_of_normalises K _ hn)
  have hn' : H.map (pull f) ≤ normaliserPoints k
      (Ideal.comap (Ideal.Quotient.mk K) (identityComponentIdeal k (B ⧸ K))) := by
    rwa [component_comap_of_domain (k := k) K]
  have hcr := theorem_5 K hr (H.map (pull f)) hn' hp had
  rw [hmap] at hcr
  exact cr_reflect_torus_kernel q hi hr (hk.symm ▸ hT) H
    ((isRelativelyGCompletelyReducible_iff_of_subgroup K hr (glHopf_isReductive k m) _).mp hcr)

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
