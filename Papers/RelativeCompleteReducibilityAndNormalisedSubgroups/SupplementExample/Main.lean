import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.SupplementExample.Models

/-! # GLR, Remark 3.2

The extension example concerns the supplement assertion for N. In the
example N itself is nonreductive. Write U for the specified additive
group. The full centraliser C is Z(SL₃) × U, with U = Rᵤ(C).
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Pointwise
universe u

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups
open Three

variable {k : Type u} [Field k] [IsAlgClosed k] [CharP k 2] (a : k)
local notation:max "A" => Three.Coords a
local notation:max "N" => WithConv (Three.Coords a →ₐ[k] k)
local notation:max "I" S:max => vanishingIdeal k (Three.Coords a) S

namespace Three

theorem kernel_card (ha : a ≠ 0) : Nat.card (M a ⊓ U a : Subgroup N) = 2 := by
  rw [kernel_cycle,Nat.card_zpowers]
  exact orderOf_eq_prime (lift_four a) (lift_sq_ne a ha)

theorem H_degree (ha : a ≠ 0) : (U a).relIndex (H a) = 2 := by
  let F := zpowers (lift a)
  have hd : U a ⊓ F = M a ⊓ U a := by
    rw [show F = _ from (lift_all a).symm,← inf_assoc,inf_of_le_left (U_le_H a),inf_comm]
  have he : H a = U a ⊔ F := by
    refine le_antisymm ?_ (sup_le (U_le_H a) (zpowers_le.mpr (lift_mem a).1))
    intro x hx
    obtain ⟨⟨s,t⟩,rfl⟩ := (range_mulToH a).ge hx
    exact mul_mem (mem_sup_right s.property) (mem_sup_left t.property)
  have hh := relIndex_mul_card (U a) F
  rw [hd,kernel_card a ha,Nat.card_zpowers,lift_order a ha] at hh
  rw [he,relIndex_sup_left]
  omega

theorem H_nonsplit (ha : a ≠ 0) (x : N) (hx : x ∈ H a) (hu : x ∉ U a) :
    x^2 ≠ 1 := by
  obtain ⟨i,z,rfl⟩ := hx
  cases i
  · exact (hu ((g_U a _ _ _).mpr ⟨rfl,rfl⟩)).elim
  exact outside_square a ha 1 z

end Three

/-- The corrected supplement calculation of Remark 3.2. The presentation
of H is in `Three.presentation` and `Three.ker_mulToH`. The two reductive
quotients and the failure of an abstract isomorphism with the image
modulo the radical are in `Three.quotient_models`. -/
theorem remark_3_2 (ha : a ≠ 0) :
    ¬ IsReductive k (Spec[k] A) ∧ IsConnectedClosedPoints (K a) ∧
    IsReductive k (Spec[k] (A ⧸ I (K a))) ∧ normaliserPoints k (I (K a)) = ⊤ ∧
    centraliserPoints k (I (K a)) = C a ∧ U a < C a ∧
    closureIdentityIdeal (C a) = I (U a) ∧
    unipotentRadicalIdealOf (k := k) (I (C a)) = I (U a) ∧
    (U a).relIndex (H a) = 2 ∧ closureIdentityIdeal (H a) = I (U a) ∧
    (∀ x ∈ H a, x ∉ U a → x^2 ≠ 1) ∧
    IsZariskiClosedPoints (M a) ∧ IsReductive k (Spec[k] (A ⧸ I (M a))) ∧
    closureIdentityIdeal (M a) = I (⁅K a,K a⁆) ∧
    (M a : Set N) * (C a : Set N) = Set.univ ∧
    M a = K a ⊔ zpowers (Three.lift a) ∧ orderOf (Three.lift a) = 4 ∧
    (K a).relIndex (M a) = 4 ∧ Nat.card (M a ⊓ C a : Subgroup N) = 6 ∧
    Nat.card (M a ⊓ U a : Subgroup N) = 2 ∧
    ∀ J : Subgroup N, K a ≤ J → (J : Set N) * (C a : Set N) = Set.univ →
      4 ∣ (K a).relIndex J ∧ (Three.lift a)^2 ∈ J ∧ (J ≤ M a → J = M a) := by
  refine ⟨N_not_reductive a,K_connected a,K_reductive a,K_normaliser a,K_centraliser a,U_lt_C a,
    C_identity a,C_radical a,H_degree a ha,H_identity a,H_nonsplit a ha,M_closed a,M_reductive a,
    by rw [K_perfect,M_identity],supplement a,M_eq_sup a,lift_order a ha,M_degree a ha,
    M_inter_C_card a ha,kernel_card a ha,?_⟩
  intro J hj hc
  have hd := supplement_degree a ha hj hc
  exact ⟨hd.1,hd.2,M_minimal a hj hc⟩

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
