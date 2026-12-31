import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.SupplementExample.Centre

/-! # The cyclic group of order four and the kernel of the supplement -/

open AlgebraicGeometry WithConv Subgroup
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Three

variable {k : Type u} [Field k] [IsAlgClosed k] (a : k)
local notation:max "N" => WithConv (Coords a →ₐ[k] k)

/-- The chosen lift of the graph automorphism. -/
noncomputable def lift : N := g a (true,1,0)

theorem lift_action (m : SL k) :
    lift a * embed a m * (lift a)⁻¹ = embed a (m⁻¹).transpose := by
  simpa only [one_mul,inv_one,mul_one] using! g_conj a true 1 m 0

theorem lift_sq : (lift a)^2 = g a (false,1,a) := by
  rw [lift,sq,g_mul]
  simp [op,twist_one]

theorem lift_sq_ne (ha : a ≠ 0) : (lift a)^2 ≠ 1 := by
  intro hx
  rw [lift_sq,← g_one a] at hx
  exact ha (congrArg (fun p : Data k => p.2.2) (g_inj a hx))

theorem lift_sq_mem : (lift a)^2 ∈ U a := by
  rw [lift_sq,g_U]
  exact ⟨rfl,rfl⟩

variable [CharP k 2]

theorem other_square (z : k) : (g a (true,1,z))^2 = (lift a)^2 := by
  rw [lift_sq,sq,g_mul]
  simp [op,twist_one,CharTwo.add_self_eq_zero]

theorem lift_four : ((lift a)^2)^2 = 1 := by
  rw [lift_sq,sq,g_mul,← g_one a]
  simp [op,twist_one,CharTwo.add_self_eq_zero]

theorem lift_order (ha : a ≠ 0) : orderOf (lift a) = 4 :=
  orderOf_eq_prime_pow (p := 2) (n := 1) (lift_sq_ne a ha)
    (by rw [show 2 ^ (1+1) = 2 * 2 by rfl,pow_mul,lift_four])

theorem lift_mem : lift a ∈ H a ⊓ M a :=
  ⟨⟨true,0,rfl⟩,(g_M a true 1 0).mpr (.inl rfl)⟩

theorem lift_all : H a ⊓ M a = zpowers (lift a) := by
  refine le_antisymm ?_ (zpowers_le.mpr (lift_mem a))
  rintro _ ⟨hh,i,m,z,hz,rfl⟩
  obtain rfl := (g_H a i m z).mp hh
  have h := mem_zpowers (lift a)
  rcases hz with heq|heq <;> rw [heq] <;> cases i
  · exact one_mem _
  · exact h
  · rw [← lift_sq]
    exact pow_mem h _
  · have he : g a (true,1,a) = lift a * (lift a)^2 := by
      rw [lift_sq,lift,g_mul]
      simp [op,twist_one]
    rw [he]
    exact mul_mem h (pow_mem h _)

theorem M_inter_U (x : N) : x ∈ M a ⊓ U a ↔ x = 1 ∨ x = (lift a)^2 := by
  constructor
  · rintro ⟨hm,v,rfl⟩
    rcases (g_M a false 1 v.toAdd).mp hm with h|h <;>
      change g a (false,1,v.toAdd) = 1 ∨ g a (false,1,v.toAdd) = _
    · exact .inl (by rw [h,g_one])
    · exact .inr (by rw [h,lift_sq])
  · rintro (rfl|rfl)
    · exact one_mem _
    · exact ⟨pow_mem (lift_mem a).2 _,lift_sq_mem a⟩

theorem kernel_cycle : M a ⊓ U a = zpowers ((lift a)^2) := by
  have h := mem_zpowers ((lift a)^2)
  refine le_antisymm ?_ (zpowers_le.mpr ((M_inter_U a _).mpr (.inr rfl)))
  intro x hx
  rcases (M_inter_U a _).mp hx with rfl|rfl
  · exact one_mem _
  · exact h

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Three
