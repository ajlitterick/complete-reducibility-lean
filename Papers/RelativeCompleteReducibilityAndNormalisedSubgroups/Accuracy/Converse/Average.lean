import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Converse.Conjugation

/-! # Averaging using the three nontrivial characters of the Klein group -/

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.ReverseExample

variable {k G W : Type*} [Field k] [Group G] [AddCommGroup W] [Module k W]
local notation "R" => Module.End k W
variable (ρ : Representation k G W)

theorem inv_of_sq {a : G} (ha : a ^ 2 = 1) : a⁻¹ = a :=
  inv_eq_iff_mul_eq_one.mpr ((sq a).symm.trans ha)

theorem sq_conj (t : G) {a : G} (ha : a ^ 2 = 1) :
    (t * a * t⁻¹)^2 = 1 := by
  simp only [sq,mul_assoc,inv_mul_cancel_left]
  rw [← mul_assoc a,← sq,ha,one_mul,mul_inv_cancel]

private theorem shift_plus {a : G} (ha : a ^ 2 = 1) (p : R) :
    shift ρ a ((1 + ρ a) * p * (1 + ρ a)) = (1 + ρ a) * p * (1 + ρ a) := by
  have h₁ : ρ a * (1 + ρ a) = 1 + ρ a := by
    rw [mul_add,mul_one,← map_mul,← sq,ha,map_one,add_comm]
  have h₂ : (1 + ρ a) * ρ a = 1 + ρ a := by
    rw [add_mul,one_mul,← map_mul,← sq,ha,map_one,add_comm]
  rw [shift,inv_of_sq ha,← mul_assoc,← mul_assoc,h₁,mul_assoc _ (1 + ρ a),h₂]

private theorem shift_minus {a b c : G} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1)
    (hc : c ^ 2 = 1) (h : a * b = c) (hz : 1 + ρ a + ρ b + ρ c = 0) (p : R) :
    shift ρ b ((1 + ρ a) * p * (1 + ρ a)) = (1 + ρ a) * p * (1 + ρ a) := by
  have h' : b * a = c := by
    have e := congrArg Inv.inv h
    rwa [mul_inv_rev,inv_of_sq ha,inv_of_sq hb,inv_of_sq hc] at e
  have hs : ρ b + ρ c = -(1 + ρ a) := by
    rw [add_assoc (1 + ρ a)] at hz
    exact eq_neg_of_add_eq_zero_right hz
  have h₁ : ρ b * (1 + ρ a) = -(1 + ρ a) := by
    rw [mul_add,mul_one,← map_mul,h',hs]
  have h₂ : (1 + ρ a) * ρ b = -(1 + ρ a) := by
    rw [add_mul,one_mul,← map_mul,h,hs]
  rw [shift,inv_of_sq hb,← mul_assoc,← mul_assoc,h₁,mul_assoc _ (1 + ρ a),h₂,
    neg_mul,neg_mul_neg]

theorem average_commutes {t a : G} (ht : t ^ 3 = 1) (ha : a ^ 2 = 1)
    (hab : a * (t * a * t⁻¹) = t⁻¹ * a * t)
    (hz : 1 + ρ a + ρ (t * a * t⁻¹) + ρ (t⁻¹ * a * t) = 0)
    (p : R) {g : G} (hg : g ∈ Subgroup.closure {t,a}) :
    triple ρ t ((1 + ρ a) * p * (1 + ρ a)) * ρ g =
      ρ g * triple ρ t ((1 + ρ a) * p * (1 + ρ a)) := by
  have hb := sq_conj t ha
  have hc := sq_conj t⁻¹ ha
  rw [inv_inv] at hc
  have hac : a * (t⁻¹ * a * t) = t * a * t⁻¹ := by
    rw [← hab,← mul_assoc,← sq,ha,one_mul]
  exact triple_commutes ρ ht (shift_plus ρ ha p) (shift_minus ρ ha hb hc hab hz p)
    (shift_minus ρ ha hc hb hac ((add_right_comm _ _ _).trans hz) p) hg

private theorem shift_unit (t a : G) :
    shift ρ t (1 + ρ a) = 1 + ρ (t * a * t⁻¹) := by
  rw [shift_add,shift_map,shift,mul_one,← map_mul,mul_inv_cancel,map_one]

theorem average_unit [CharP k 3] {t a : G} (ha : a ^ 2 = 1)
    (hz : 1 + ρ a + ρ (t * a * t⁻¹) + ρ (t⁻¹ * a * t) = 0) :
    triple ρ t ((1 + ρ a) * (1 + ρ a)) = 1 := by
  have he : (1 + ρ a) * (1 + ρ a) = (1 + ρ a) + (1 + ρ a) := by
    rw [mul_add,mul_one,add_mul,one_mul,← map_mul,← sq,ha,map_one,add_comm (ρ a) 1]
  have h : (1 : k) + 1 + 1 = 0 := by
    simpa only [Nat.cast_succ,Nat.cast_zero,zero_add] using (CharP.cast_eq_zero k 3)
  have h₃ : (1 : R) + 1 + 1 = 0 := by
    ext x
    simpa [add_smul] using congrArg (fun r : k => r • x) h
  rw [he,triple,shift_add,shift_unit,shift_add,shift_unit,inv_inv]
  calc
    _ = (1 + ρ a + ρ (t * a * t⁻¹) + ρ (t⁻¹ * a * t)) +
        (1 + ρ a + ρ (t * a * t⁻¹) + ρ (t⁻¹ * a * t)) + (1 + 1 + 1) + 1 := by abel
    _ = 1 := by rw [hz,h₃,zero_add,zero_add,zero_add]

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.ReverseExample
