import ReductiveReps.Clifford
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Converse.Average

/-! # Semisimplicity when the Klein average vanishes -/

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.ReverseExample

variable {k G W : Type*} [Field k] [Group G] [AddCommGroup W] [Module k W]
local notation "R" => Module.End k W
variable (ρ : Representation k G W)

theorem semisimple [CharP k 3] {t a : G} (ht : t ^ 3 = 1) (ha : a ^ 2 = 1)
    (hab : a * (t * a * t⁻¹) = t⁻¹ * a * t)
    (hz : 1 + ρ a + ρ (t * a * t⁻¹) + ρ (t⁻¹ * a * t) = 0) :
    (ρ.restrict (Subgroup.closure {t,a})).IsSemisimpleRepresentation := by
  let S := Subgroup.closure ({t,a} : Set G)
  have htS : t ∈ S := Subgroup.subset_closure (.inl rfl)
  have haS : a ∈ S := Subgroup.subset_closure (.inr rfl)
  apply Representation.isSemisimpleRepresentation_of_exists_projection
  intro U hU
  have hu (g : G) (hg : g ∈ S) (x : W) (hx : x ∈ U) : ρ g x ∈ U := hU ⟨g,hg⟩ x hx
  obtain ⟨L,hL⟩ := U.exists_isCompl
  let p := U.projection L hL
  let e := 1 + ρ a
  let q := e * p * e
  have he (x : W) (hx : x ∈ U) : e x ∈ U := U.add_mem hx (hu a haS _ hx)
  have hi (x : W) : q x ∈ U := he (p (e x)) (Submodule.projection_apply_mem hL _)
  have hj (x : W) (hx : x ∈ U) : q x = (e * e) x := by
    change e (p (e x)) = e (e x)
    exact congrArg e (Submodule.projection_apply_left hL ⟨e x,he x hx⟩)
  have hs (g : G) (hg : g ∈ S) (x : W) (hx : x ∈ U) :
      shift ρ g q x = shift ρ g (e * e) x :=
    congrArg (ρ g) (hj _ (hu g⁻¹ (S.inv_mem hg) x hx))
  refine ⟨triple ρ t q,fun x => ?_,fun x hx => ?_,fun g x => ?_⟩
  · exact U.add_mem (U.add_mem (hi x) (hu t htS _ (hi _)))
      (hu t⁻¹ (S.inv_mem htS) _ (hi _))
  · have h : triple ρ t (e * e) = 1 := average_unit ρ ha hz
    rw [triple,LinearMap.add_apply,LinearMap.add_apply,hj x hx,hs t htS x hx,
      hs t⁻¹ (S.inv_mem htS) x hx]
    exact LinearMap.congr_fun h x
  · exact LinearMap.congr_fun (average_commutes ρ ht ha hab hz p g.prop) x

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.ReverseExample
