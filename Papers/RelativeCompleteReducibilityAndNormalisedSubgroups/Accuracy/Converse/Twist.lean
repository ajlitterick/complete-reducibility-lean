import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Converse.Semisimple

/-! # Semisimplicity after twisting the augmentation representation -/

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.ReverseExample

variable {k G W : Type*} [Field k] [Group G] [AddCommGroup W] [Module k W]
local notation "R" => Module.End k W
variable (ρ : Representation k G W)

theorem twist_semisimple [CharP k 3] {t a : G} (ht : t ^ 3 = 1) (ha : a ^ 2 = 1)
    (hab : a * (t * a * t⁻¹) = t⁻¹ * a * t)
    (hz : 1 + ρ a + ρ (t * a * t⁻¹) + ρ (t⁻¹ * a * t) = 0)
    {L : Type*} [AddCommGroup L] [Module k L] (τ : Representation k G L) (hτ : τ a = 1) :
    ((ρ.linHom τ).restrict (Subgroup.closure {t,a})).IsSemisimpleRepresentation := by
  apply semisimple _ ht ha hab
  have hh (g : G) : τ (g * a * g⁻¹) = 1 := by
    rw [map_mul,map_mul,hτ,mul_one,← map_mul,mul_inv_cancel,map_one]
  have hc := sq_conj t⁻¹ ha
  have hc' := hh t⁻¹
  rw [inv_inv] at hc hc'
  ext f x
  simp only [LinearMap.add_apply,Representation.linHom_apply,LinearMap.comp_apply,
    inv_of_sq ha,inv_of_sq (sq_conj t ha),inv_of_sq hc,hτ,hh t,hc',
    one_apply_eq_self,LinearMap.zero_apply]
  simpa only [LinearMap.add_apply,one_apply_eq_self,LinearMap.zero_apply,map_zero,map_add]
    using congrArg f (LinearMap.congr_fun hz x)

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.ReverseExample
