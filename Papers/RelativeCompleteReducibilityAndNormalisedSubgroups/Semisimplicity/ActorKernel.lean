import AlgGroups.Structure.Kempf.RationalPullback
import AlgGroups.Structure.Morphisms.NestedEmbeddings
import AlgGroups.Structure.Subgroups.NondegenerateKernel
import AlgGroups.Structure.Subgroups.ToralKernel
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.ClosedOrbits.Actors
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.LieAlgebras.LiePreimages

/-!
# Nondegeneracy on restriction to K, journal Remark 4.7

An element in a contracting subgroup of K acting trivially on V has
trivial image in N/C by nondegeneracy. It therefore centralises K°
and belongs to the corresponding Levi as well.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u v

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups

variable {k A B : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
  {W : Type v} [AddCommGroup W] [Module k W]

local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)

variable (K : Ideal A) [K.IsHopfIdeal k] (hK : IsReductive k (Spec[k] (A ⧸ K)))
local notation "D₀" => identityComponentIdeal k (A ⧸ K)
local notation "I₀" => Ideal.comap (Ideal.Quotient.mk K) D₀
local notation "Rₙ" => vanishingIdeal k A (normaliserPoints k I₀)
local notation "Nₐ" => A ⧸ Rₙ
include hK

/-- The inclusion K → N of the full acting subgroup. -/
theorem exists_actor_inclusion :
    ∃ i : Nₐ →ₐc[k] (A ⧸ K), i.comp (mkH Rₙ) = mkH K := by
  have := isReduced_of_isReductive hK
  have hr : (inc K).range ≤ (inc Rₙ).range := by
    rw [inc_range]
    exact (actor_in_normaliser K hK).ge.trans (map_le_range _ _)
  obtain ⟨i,_,hi⟩ := exists_surjective_comp_eq_of_range_le (mkH Rₙ) (mkH K)
    Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective hr
  exact ⟨i,hi⟩

/-- Remark 4.7. Every nondegenerate rational N/C-module is
nondegenerate on pullback to K. Neither K nor N/C need be connected. -/
theorem remark_4_7_nondegenerate
    (i : Nₐ →ₐc[k] (A ⧸ K)) (hi : i.comp (mkH Rₙ) = mkH K)
    (π : B →ₐc[k] Nₐ)
    (hk : (pull π).ker = (centraliserPoints k I₀).comap (inc Rₙ))
    (ρ : Representation k (Pt B) W) (hρ : IsRational ρ)
    (hT : IsTorusIdeal k B (closureIdentityIdeal ρ.ker)) :
    IsTorusIdeal k (A ⧸ K) (closureIdentityIdeal (ρ.comp (pull (i.comp π))).ker) := by
  refine nondegenerate_of_uni_kernel hK _ (hρ.comp_pull _) ?_
  intro c x hx he
  have hc (s : kˣ) : inc Rₙ (cocharEval (cocharPush i c) s) ∈ (V D₀).map (inc K) := by
    rw [push_eval,← MonoidHom.comp_apply,← kPointsPullHom_comp,hi]
    exact ⟨_,(mem_killSubgroup_iff _ _).mpr
      ((cocharFactorsThrough_iff_forall_cocharEval D₀ c).mp
        (cocharFactorsThrough_identityComponentIdeal' c) s),rfl⟩
  have hu := kPointsPullHom_mem_uniSubgroup_cocharPush i c hx
  have hp : pull i x ∈ (pull π).ker := by
    refine MonoidHom.mem_ker.mpr (uni_kernel hT _
      (kPointsPullHom_mem_uniSubgroup_cocharPush π _ hu) (MonoidHom.mem_ker.mpr ?_))
    change ρ (pull (i.comp π) x) = 1 at he
    rwa [kPointsPullHom_comp,MonoidHom.comp_apply] at he
  have h1 := eq_one_of_mem_leviSubgroup_of_mem_uniSubgroup _
    (normaliser_kernel_levi K hK π hk _ hc hp) hu
  apply kPointsPullHom_mk_injective K
  rw [map_one,← hi,kPointsPullHom_comp,MonoidHom.comp_apply,h1,map_one]

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
