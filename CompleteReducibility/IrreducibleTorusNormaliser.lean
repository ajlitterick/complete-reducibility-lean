import AlgGroups.Structure.Subgroups.ReducedNormaliser
import AlgGroups.Structure.Tori.ParabolicRepresentatives
import AlgGroups.Structure.Weyl.NormaliserCentrality

/-! # Parabolics containing a maximal torus normaliser -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A]

/-- In a connected reductive group no proper R-parabolic contains the
normaliser of a maximal torus. An arbitrary such parabolic has a defining
cocharacter in the torus, and the normaliser forces that cocharacter to
be central. -/
theorem IsRParabolic.eq_top_of_normaliser_maxTorus_le (hG : IsReductive k (Spec[k] A))
    (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hT : IsMaxTorusIdeal k A I)
    {P : Subgroup (Points (Spec[k] A) (baseSpec k))} (hp : IsRParabolic k A P)
    (hn : (normaliserPoints k I).map
      (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom ≤ P) :
    P = ⊤ := by
  have ht : killSubgroup (k := k) I ≤ normaliserPoints k I := by
    rw [normaliser_points_eq]
    exact le_normalizer
  obtain ⟨c, hc, rfl⟩ := hp.exists_cocharacter_of_maxTorus_le hT
    (fun x hx => hn ⟨x, ht ((mem_killSubgroup_iff _ _).mpr hx), rfl⟩)
  have hz := central_of_normaliser_le_parabolic I hG hT c hc fun x hx =>
    (mem_dynamicParabolic_mapMulEquiv_iff k A c x).mp (hn ⟨x, hx, rfl⟩)
  apply top_unique
  intro y _
  obtain ⟨x, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective y
  apply (mem_dynamicParabolic_mapMulEquiv_iff k A c x).mpr
  exact leviSubgroup_le_parSubgroup c k ((mem_leviSubgroup_iff_commute c x).mpr
    fun t => (mem_center_iff.mp (hz t) x).symm)

end AlgebraicGeometry.GroupScheme
