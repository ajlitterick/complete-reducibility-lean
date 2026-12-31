import AlgGroups.Structure.SimpleFactors.CentralisingFactors
import AlgGroups.Structure.SimpleFactors.ProjectionReductive
import AlgGroups.Structure.Subgroups.ClosedPoints
import AlgGroups.Structure.Subgroups.ReducedNormaliser

/-! # The connected centraliser within a reductive normaliser -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" J:max => killSubgroup (k := k) J
local notation:max "inc" J:max =>
  kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) J)

theorem component_in_subgroup (P : Ideal A) [P.IsHopfIdeal k] (Y : Subgroup (Pt A))
    (hY : IsZariskiClosedPoints Y) (hP : P ≤ closureIdentityIdeal Y) :
    (V (closureIdentityIdeal (Y.comap (inc P)))).map (inc P) = V (closureIdentityIdeal Y) := by
  let X := Y.comap (inc P)
  have hl : X.map (inc P) ≤ Y := map_comap_le _ _
  have he : closureIdentityIdeal (X.map (inc P)) = closureIdentityIdeal Y := by
    refine le_antisymm (closureIdentityIdeal_le _ _ ?_ (killsIdeal_one _)) (closureIdentityIdeal_anti hl)
    apply le_of_forall_killsIdeal (k := k)
    intro x hx
    have hy := mem_of_mem_killSubgroup_closureIdentityIdeal hY ((mem_killSubgroup_iff _ _).mpr hx)
    obtain ⟨z,rfl⟩ := exists_kPointsPullHom_mk_eq P (fun a ha => hx a (hP ha))
    exact killsIdeal_vanishingIdeal_of_mem (show inc P z ∈ X.map (inc P) from ⟨z,hy,rfl⟩)
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    apply (mem_killSubgroup_iff _ _).mpr
    intro a ha
    rw [← he] at ha
    exact (mem_killSubgroup_iff _ _).mp hx _
      ((closureIdentityIdeal_map_kPointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) P)
        Ideal.Quotient.mk_surjective X a).mp ha)
  · intro x hx
    rw [mem_killSubgroup_iff,← he,← mem_killSubgroup_iff] at hx
    exact exists_mem_killSubgroup_closureIdentityIdeal_map
      (Bialgebra.Quotient.mkBialgHom (R := k) P) X hx

theorem reductive_identity_of_reductive_points (X : Subgroup (Pt A))
    (hr : IsReductive k (Spec[k] (A ⧸ vanishingIdeal k A X))) :
    IsReductive k (Spec[k] (A ⧸ closureIdentityIdeal X)) := by
  obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) (vanishingIdeal k A X)
    (identityComponentIdeal k (A ⧸ vanishingIdeal k A X))
  exact isReductive_of_bialgEquiv e (isReductive_quotient_identityComponentIdeal hr)

variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
local notation "C" => centraliserPoints k I
local notation "N" => normaliserPoints k I

theorem reductive_centraliser_component [_root_.IsReduced A]
    (hN : IsReductive k (Spec[k] (A ⧸ vanishingIdeal k A N))) :
    IsReductive k (Spec[k] (A ⧸ closureIdentityIdeal C)) := by
  have hle : C ≤ N := by rw [normaliser_points_eq,centraliser_points_eq]; exact centralizer_le_normalizer _
  have hn : (Subgroup.subgroupOf C N).Normal := by rw [normaliser_points_eq,centraliser_points_eq]; infer_instance
  apply isReductive_of_forall_conj_mem _ _ (closureIdentityIdeal_anti hle)
    (reductive_identity_of_reductive_points _ hN)
  intro g hg x hx
  have hg' : g ∈ N := (reduced_normaliser I).2.le ((mem_killSubgroup_iff _ _).mpr
    fun a ha => (mem_killSubgroup_iff _ _).mp hg a (vanishingIdeal_le_closureIdentityIdeal _ ha))
  exact conj_mem_killSubgroup_closureIdentityIdeal
    (fun y hy => (normal_subgroupOf_iff hle).mp hn y g hy hg') hx

end AlgebraicGeometry.GroupScheme
