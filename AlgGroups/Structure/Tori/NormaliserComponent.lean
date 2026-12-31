import AlgGroups.Structure.Borel.Regular
import AlgGroups.Structure.Radical.UnipotentRadicalParabolic
import AlgGroups.Structure.Subgroups.ReducedNormaliser

/-! # The identity component of a maximal torus normaliser

The reduced normaliser has the torus as its identity component,
so the reduced normaliser is reductive. -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.MaxTorusNormaliser

variable {k B : Type u} [Field k] [IsAlgClosed k] [CommRing B] [HopfAlgebra k B]
  [Algebra.FiniteType k B] [IsDomain B]
variable (hred : IsReductive k (Spec[k] B))
  (I : Ideal B) [I.IsHopfIdeal k] [IsDomain (B ⧸ I)] (hT : IsMaxTorusIdeal k B I)

local notation "N" => normaliserPoints k I
local notation "J" => vanishingIdeal k B N
local notation "E" => closureIdentityIdeal N
local notation "T" => killSubgroup (k := k) I

include hred hT

theorem component_eq_torus : E = I := by
  have : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime I).mp inferInstance
  apply le_antisymm
  · refine closureIdentityIdeal_le N I ?_ (killsIdeal_one I)
    intro a ha
    have hle : T ≤ N := by rw [normaliser_points_eq]; exact le_normalizer
    exact mem_of_forall_killsIdeal (k := k) I (fun _ hx =>
      ha _ (hle ((mem_killSubgroup_iff _ _).mpr hx)))
  · obtain ⟨_,⟨eD⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus (k := k) (B := B ⧸ I) hT.isTorus
    have hn : normaliserIdeal k B I ≤ J := by
      intro a ha x hx
      exact (killsIdeal_normaliserIdeal_kPoints_iff k B I x).mpr
        ((mem_normaliserPoints_iff I x).mp hx) a ha
    exact (centraliserIdeal_maximalTorus_eq_self hred I hT).ge.trans
      ((identityComponent_normaliser_le_centraliser I eD).trans
        (comap_identityComponentIdeal_le _ _ (hn.trans (vanishingIdeal_le_closureIdentityIdeal N))
          (killsIdeal_one E)))

theorem normaliser_reductive : IsReductive k (Spec[k] (B ⧸ J)) := by
  have h : centraliserIdeal k B I = E :=
    (centraliserIdeal_maximalTorus_eq_self hred I hT).trans (component_eq_torus hred I hT).symm
  exact isReductive_quotient_of_forall_isPrime_le (vanishingIdeal_le_closureIdentityIdeal N)
    (fun p _ _ hp => closureIdentityIdeal_le N p hp (killsIdeal_one p))
    (isReductive_quotient_of_eq _ _ h (isReductive_centraliser_of_isTorus hred I hT.isTorus)).2

theorem component_toral :
    IsTorus k (Spec[k] ((B ⧸ J) ⧸ identityComponentIdeal k (B ⧸ J))) := by
  obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) J (identityComponentIdeal k (B ⧸ J))
  apply isTorus_of_bialgEquiv e.symm
  change IsTorus k (Spec[k] (B ⧸ E))
  exact isTorus_quotient_of_eq (component_eq_torus hred I hT).symm hT.isTorus

theorem disconnected {s} (hs : s ∈ N) (hs' : s ∉ T) : ¬ ConnectedSpace (PrimeSpectrum (B ⧸ J)) := by
  intro hc
  have hz := (connectedSpace_spec_iff_identityComponentIdeal_eq_bot k (B ⧸ J)).mp hc
  have he : E = J := by
    unfold closureIdentityIdeal
    rw [hz]
    ext x
    rw [Ideal.mem_comap,Ideal.mem_bot,Ideal.Quotient.eq_zero_iff_mem]
  have he' := (component_eq_torus hred I hT).symm.trans he
  apply hs'
  rw [mem_killSubgroup_iff,he']
  exact fun a ha => ha _ hs

end AlgebraicGeometry.GroupScheme.MaxTorusNormaliser
