import ReductiveReps.Projection

/-! # Projection onto the three translates of a Klein eigenspace -/

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.ReverseExample

variable {k G W : Type*} [Field k] [Group G] [AddCommGroup W] [Module k W]
local notation "R" => Module.End k W
variable (ρ : Representation k G W)

def shift (g : G) (p : R) : R := ρ g * p * ρ g⁻¹

theorem shift_one (p : R) : shift ρ 1 p = p := by
  rw [shift,inv_one,map_one,one_mul,mul_one]

theorem shift_add (g : G) (p q : R) :
    shift ρ g (p + q) = shift ρ g p + shift ρ g q := by
  rw [shift,mul_add,add_mul]
  rfl

theorem shift_map (g a : G) : shift ρ g (ρ a) = ρ (g * a * g⁻¹) := by
  rw [shift,map_mul,map_mul]

theorem shift_mul (g h : G) (p : R) :
    shift ρ g (shift ρ h p) = shift ρ (g * h) p := by
  simp only [shift,mul_inv_rev,map_mul,mul_assoc]

def triple (t : G) (q : R) : R := q + shift ρ t q + shift ρ t⁻¹ q

private theorem triple_cyclic {t : G} (ht : t ^ 3 = 1) (q : R) :
    shift ρ t (triple ρ t q) = triple ρ t q := by
  have h : t * t = t⁻¹ := by
    rw [eq_inv_iff_mul_eq_one,← sq,← pow_succ]
    exact ht
  rw [triple,shift_add,shift_add,shift_mul,shift_mul,h,mul_inv_cancel,shift_one]
  abel

private theorem triple_klein {t a : G} {q : R}
    (ha : shift ρ a q = q) (hb : shift ρ (t * a * t⁻¹) q = q)
    (hc : shift ρ (t⁻¹ * a * t) q = q) :
    shift ρ a (triple ρ t q) = triple ρ t q := by
  rw [triple,shift_add,shift_add,ha,shift_mul,shift_mul]
  have h₁ : a * t = t * (t⁻¹ * a * t) := by rw [mul_assoc _ a,mul_inv_cancel_left]
  have h₂ : a * t⁻¹ = t⁻¹ * (t * a * t⁻¹) := by rw [mul_assoc _ a,inv_mul_cancel_left]
  rw [h₁,h₂,← shift_mul,hc,← shift_mul,hb]

theorem triple_commutes {t a : G} (ht : t ^ 3 = 1) {q : R}
    (ha : shift ρ a q = q) (hb : shift ρ (t * a * t⁻¹) q = q)
    (hc : shift ρ (t⁻¹ * a * t) q = q) {g : G} (hg : g ∈ Subgroup.closure {t,a}) :
    triple ρ t q * ρ g = ρ g * triple ρ t q := by
  let p := triple ρ t q
  suffices h : shift ρ g p = p by
    rw [← show shift ρ g p * ρ g = ρ g * p by
      rw [shift,mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one],h]
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with rfl|hg
    · exact triple_cyclic ρ ht q
    · rw [Set.mem_singleton_iff] at hg
      subst g
      exact triple_klein ρ ha hb hc
  | one => exact shift_one ρ _
  | mul g h _ _ hg hh => rw [← shift_mul,hh,hg]
  | inv g _ hg =>
    calc
      shift ρ g⁻¹ p = shift ρ g⁻¹ (shift ρ g p) := by rw [hg]
      _ = p := by rw [shift_mul,inv_mul_cancel,shift_one]

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.ReverseExample
