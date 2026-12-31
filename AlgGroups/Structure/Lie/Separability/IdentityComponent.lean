import AlgGroups.Structure.FixedPoints.CentraliserE
import AlgGroups.Structure.GIT.OrbitDimension
import AlgGroups.Structure.Levi.LeviTorus
import AlgGroups.Structure.Lie.Separability.Basic
import AlgGroups.Structure.Lie.SubgroupSeparable

/-! # Centralisers and the identity component of the acting group

Definition 2 is unchanged on passing from K to its identity component.
This also identifies the hypothesis and conclusion of Theorem 5.1 with
the corresponding dimensions on the connected actor. -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A]

local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "inc" I:max => kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I)
local notation:max "L" I:max => pointDerivationKill (k := k) I
local notation:max "comp₀" I:max => Ideal.comap (Ideal.Quotient.mk I) (identityComponentIdeal k (A ⧸ I))
local notation:max "C" H:max => centraliserPtsIdeal (k := k) H

variable (K : Ideal A) [K.IsHopfIdeal k] (H : Subgroup (WithConv (A →ₐ[k] k)))

/-- The ordinary centraliser inside K as a reduced closed subgroup of G. -/
theorem relative_centraliser_eq :
    (K ⊔ C H).radical = vanishingIdeal k A (V K ⊓ centralizer H) := by
  apply radical_of_point_equations
  intro x
  rw [CommutingCocharacters.killsIdeal_sup_iff,Subgroup.mem_inf,mem_killSubgroup_iff]
  exact and_congr_right fun _ => forall_ofConv_centraliserPtsIdeal_iff H x

theorem relative_centraliser_hopf : (K ⊔ C H).radical.IsHopfIdeal k := by
  rw [relative_centraliser_eq]
  infer_instance

theorem relative_centraliser_dim :
    algDim ((A ⧸ K) ⧸ vanishingIdeal k (A ⧸ K) ((centralizer H).comap (inc K))) =
      Module.finrank k (L ((K ⊔ C H).radical)) := by
  have e : ((C H).map (Ideal.Quotient.mk K)).radical =
      vanishingIdeal k (A ⧸ K) ((centralizer H).comap (inc K)) := by
    apply radical_of_point_equations
    intro x
    rw [killsIdeal_map_mk_iff,Subgroup.mem_comap]
    exact forall_ofConv_centraliserPtsIdeal_iff _ _
  have := relative_centraliser_hopf K H
  have : _root_.IsReduced (A ⧸ (K ⊔ C H).radical) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  rw [← e, algDim_quotient_radical, algDim_quot_map_mk, ← algDim_quotient_radical (K ⊔ C H),
    ← (pointDerivationQuotEquiv (k := k) (K ⊔ C H).radical).finrank_eq]
  exact (algDim_eq_finrank_pointDerivation (k := k)).symm

omit [IsAlgClosed k] [Algebra.FiniteType k A] [K.IsHopfIdeal k] in
theorem relative_centraliser_lie_le :
    L ((K ⊔ C H).radical) ≤ L K ⊓ lieFixed H := by
  rw [← pointDerivationKill_centraliserPtsIdeal,← pointDerivationKill_sup]
  exact pointDerivationKill_anti Ideal.le_radical

private theorem le_component : K ≤ comp₀ K := by
  intro a ha
  change Ideal.Quotient.mk K a ∈ identityComponentIdeal k (A ⧸ K)
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
  exact Ideal.zero_mem _

variable [_root_.IsReduced (A ⧸ K)]

/-- Passing to the identity component preserves Lie K as an actual
subspace of Lie G. -/
theorem lie_component : L (comp₀ K) = L K := by
  obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) K (identityComponentIdeal k (A ⧸ K))
  have : IsDomain (A ⧸ comp₀ K) := isDomain_of_bialgEquiv e
  apply Submodule.eq_of_le_of_finrank_eq (pointDerivationKill_anti (le_component K))
  rw [← (pointDerivationQuotEquiv (k := k) (comp₀ K)).finrank_eq,
    ← (pointDerivationQuotEquiv (k := k) K).finrank_eq,
    algDim_eq_finrank_pointDerivation,algDim_eq_finrank_pointDerivation,
    algDim_eq_of_ringEquiv e.toAlgEquiv.toRingEquiv,algDim_quotient_identityComponentIdeal]

omit [_root_.IsReduced (A ⧸ K)] in
/-- Centralising H before or after passing to the identity component of K
gives the same Lie algebra for the reduced centraliser. -/
theorem lie_centraliser_component :
    L ((comp₀ K ⊔ C H).radical) = L ((K ⊔ C H).radical) := by
  let J := (K ⊔ C H).radical
  have : J.IsHopfIdeal k := relative_centraliser_hopf K H
  have : _root_.IsReduced (A ⧸ J) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) J (identityComponentIdeal k (A ⧸ J))
  have : IsDomain (A ⧸ comp₀ J) := isDomain_of_bialgEquiv e
  have hp : (comp₀ J).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance
  apply le_antisymm (pointDerivationKill_anti (Ideal.radical_mono (sup_le_sup_right
    (le_component K) _)))
  change L J ≤ _
  rw [← lie_component J]
  apply pointDerivationKill_anti
  apply hp.radical_le_iff.mpr
  · have h : K ⊔ C H ≤ comp₀ J := Ideal.le_radical.trans (le_component J)
    exact sup_le (comap_identityComponentIdeal_le K (comp₀ J) (le_sup_left.trans h)
      (killsIdeal_one _)) (le_sup_right.trans h)

theorem isSeparableFor_component :
    IsSeparableFor (comp₀ K) H ↔ IsSeparableFor K H := by
  rw [IsSeparableFor,IsSeparableFor,lie_component,lie_centraliser_component]

theorem isSemisimpleAd_component :
    IsSemisimpleAd (comp₀ K) H ↔ IsSemisimpleAd K H := by
  unfold IsSemisimpleAd
  rw [lie_component]

theorem isReductivePairFor_component :
    IsReductivePairFor (comp₀ K) H ↔ IsReductivePairFor K H := by
  unfold IsReductivePairFor
  rw [lie_component]

omit [K.IsHopfIdeal k] in
theorem stable_of_normalises (hn : H ≤ normaliserPoints k K) :
    AdStable H (L K) :=
  fun _ hg _ hD _ ha => hD _ (conjAlgEquiv_mem_of_mem_normaliserPoints K (hn hg) ha)

end AlgebraicGeometry.GroupScheme
