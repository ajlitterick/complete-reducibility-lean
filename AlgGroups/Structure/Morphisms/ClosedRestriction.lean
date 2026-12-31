import AlgGroups.Foundations.Morphisms.ClosureAdjunction
import AlgGroups.Structure.Morphisms.NormaliserPoints
import AlgGroups.Structure.Radical.UnipotentRadicalParabolic
import AlgGroups.Structure.Subgroups.SubgroupClassSurjective

/-! # Restriction to a closed subgroup and the unipotent radical of the source

Restrict the normaliser quotient to a closed subgroup H of G,
using the reduced model that defines the library's R_u(H).
-/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme
variable {k A B : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  [CommRing B] [HopfAlgebra k B]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)
local notation:max "ev" D:max => Spec.mapMulEquiv (R := k) (S := D) (T := k)
variable (R : Ideal A) [R.IsHopfIdeal k] (π : B →ₐc[k] (A ⧸ R))
local notation "ι" => affinePoints (k := k) (A := A) (D := A ⧸ R) (mkH R)
local notation "p" => affinePoints (k := k) (A := B) (D := A ⧸ R) π

set_option maxHeartbeats 500000 in
/-- The restriction has the prescribed image, and kills R_u(H) precisely
when that radical lies in the ambient subgroup C. -/
theorem restrict_to_closed (C : Subgroup (Points (Spec[k] A) (baseSpec k)))
    (hk : (p).ker = C.comap ι) (H : ClosedSubgroupScheme (Spec[k] A))
    (hn : H.pointsSubgroup (baseSpec k) ≤ (ι).range) :
    let S := H.pointsSubgroup (baseSpec k)
    let J := vanishingIdeal k A (S.comap (ev A).toMonoidHom)
    ∃ f : B →ₐc[k] (A ⧸ J),
      (S.comap ι).map p = (pull f).range.map (ev B).toMonoidHom ∧
      (unipotentRadicalOfPoints S ≤ C ↔ unipotentRadicalPoints k (A ⧸ J) ≤ (pull f).ker) := by
  intro S J
  have hJ : R ≤ J := by
    intro a ha
    apply (mem_vanishingIdeal_iff k A _ _).mpr
    intro x hx
    obtain ⟨y,hy⟩ := hn (mem_comap.mp hx)
    obtain ⟨z,rfl⟩ := (ev (A ⧸ R)).surjective y
    rw [affinePoints_apply] at hy
    rw [← (ev A).injective hy]
    exact killsIdeal_kPointsPullHom_mk R z a ha
  let j := quotLiftBialgHom R (mkH J) (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hJ ha))
  have he : (inc R).comp (pull j) = inc J := by
    rw [← kPointsPullHom_comp,show j.comp (mkH R) = mkH J from
      BialgHom.ext (quotLiftBialgHom_mk R (mkH J) (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hJ ha)))]
  have hj (z : Pt (A ⧸ J)) : ι (ev (A ⧸ R) (pull j z)) = ev A (inc J z) := by
    rw [affinePoints_apply,← MonoidHom.comp_apply,he]
  have hr : S.comap ι = (pull j).range.map (ev (A ⧸ R)).toMonoidHom := by
    apply Subgroup.map_injective (f := ι) (affinePoints_injective (mkH R) Ideal.Quotient.mk_surjective)
    rw [Subgroup.map_comap_eq_self hn]
    refine le_antisymm ?_ ?_
    · intro x hx
      obtain ⟨y,rfl⟩ := (ev A).surjective x
      obtain ⟨z,rfl⟩ := exists_kPointsPullHom_mk_eq J
        (killsIdeal_vanishingIdeal_of_mem (show y ∈ S.comap (ev A).toMonoidHom from hx))
      exact ⟨_,⟨_,⟨z,rfl⟩,rfl⟩,hj z⟩
    · rintro _ ⟨_,⟨_,⟨z,rfl⟩,rfl⟩,rfl⟩
      change ι (ev (A ⧸ R) (pull j z)) ∈ S
      rw [hj]
      apply ClosedSubgroupScheme.pointsSubgroup_mono
        (show zariskiClosurePoints k A S ≤ H from zariskiClosurePoints_le_iff.mpr le_rfl)
      exact (mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal J _).mpr (killsIdeal_kPointsPullHom_mk J z)
  refine ⟨j.comp π,?_,?_⟩
  · rw [hr,← transport_image,comap_map_eq_self_of_injective (ev (A ⧸ R)).injective,
      kPointsPullHom_comp,MonoidHom.range_comp]
  · rw [unipotentRadicalOfPoints,unipotentRadicalOf,Subgroup.map_le_iff_le_comap,
      Subgroup.map_le_iff_le_comap]
    have eq : (C.comap (ev A).toMonoidHom).comap (inc J) = (pull (j.comp π)).ker := by
      ext z
      change ev A (inc J z) ∈ C ↔ _
      rw [← hj,← mem_comap,← hk,
        MonoidHom.mem_ker,affinePoints_apply,map_eq_one_iff _ (ev B).injective,
        MonoidHom.mem_ker,kPointsPullHom_comp,MonoidHom.comp_apply]
    exact iff_of_eq (congrArg (fun T => unipotentRadicalPoints k (A ⧸ J) ≤ T) eq)

end AlgebraicGeometry.GroupScheme
