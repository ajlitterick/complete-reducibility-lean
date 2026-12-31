import AlgGroups.Structure.Subgroups.NormalisedDerived
import AlgGroups.Structure.Subgroups.ReducedNormaliser
import CompleteReducibility.CommutingReductive
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.SupplementExample.Embedding

/-! # Normality of SL₃ and its derived group in Remark 3.2 -/

open AlgebraicGeometry WithConv Subgroup
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Three

variable {k : Type u} [Field k] [IsAlgClosed k] (a : k)
local notation:max "A" => Coords a
local notation:max "N" => WithConv (Coords a →ₐ[k] k)
local notation:max "I" S:max => vanishingIdeal k (Coords a) S
local notation:max "V" J:max => killSubgroup (k := k) J

theorem K_normaliser : normaliserPoints k (I (K a)) = ⊤ := by
  rw [normaliser_points_eq,killSubgroup_vanishingIdeal_eq (K_closed a)]
  exact normalizer_eq_top _

theorem K_centraliser : centraliserPoints k (I (K a)) = C a := by
  rw [centraliser_points_eq,killSubgroup_vanishingIdeal_eq (K_closed a)]

theorem K_identity : closureIdentityIdeal (K a) = I (K a) := by
  have : (I (K a)).IsPrime := (K_connected a).2
  exact le_antisymm (closureIdentityIdeal_le _ _ le_rfl (killsIdeal_one _))
    (vanishingIdeal_le_closureIdentityIdeal _)

theorem U_identity : closureIdentityIdeal (U a) = I (U a) := by
  have : (I (U a)).IsPrime := (U_connected a).2
  exact le_antisymm (closureIdentityIdeal_le _ _ le_rfl (killsIdeal_one _))
    (vanishingIdeal_le_closureIdentityIdeal _)

variable [CharP k 2]

theorem centre_finite : Finite (center (SL k)) := Nat.finite_of_card_ne_zero
  ((centre_card (k := k)).symm ▸ (show (3 : ℕ) ≠ 0 by decide))

theorem K_perfect : ⁅K a,K a⁆ = K a := by
  classical
  let J := I (K a)
  have : J.IsPrime := (K_connected a).2
  have : IsDomain (A ⧸ J) := Ideal.Quotient.isDomain _
  have hK : V J = K a := killSubgroup_vanishingIdeal_eq (K_closed a)
  obtain ⟨L,_,_,hL,_⟩ := derived_model J (K_reductive a)
  rw [hK] at hL
  have : L.IsPrime := (Ideal.Quotient.isDomain_iff_prime L).mp inferInstance
  have : Finite (center (SL k)) := centre_finite
  let F := Set.finite_range (fun z : center (SL k) => embed a z.val)
  have he : closureIdentityIdeal (K a) = closureIdentityIdeal (⁅K a,K a⁆) := by
    refine closureIdentityIdeal_eq_of_finset_cover (commutator_le_self _) F.toFinset ?_
    intro x hx
    have hle : K a ≤ normaliserPoints k J := by rw [K_normaliser]; exact le_top
    have hx' : x ∈ V (closureIdentityIdeal (normaliserPoints k J)) := by
      rw [mem_killSubgroup_iff]
      intro b hb
      have hh := closureIdentityIdeal_anti hle hb
      rw [K_identity] at hh
      exact (mem_vanishingIdeal_iff _ _ _ _).mp hh x hx
    obtain ⟨d,hd,hc⟩ := component_factor J (K_reductive a) hx'
    rw [hK] at hd
    rw [K_centraliser] at hc
    have hd' := commutator_le_self (K a) hd
    obtain ⟨z,hz⟩ := show d⁻¹ * x ∈ K a from mul_mem (inv_mem hd') hx
    rw [← hz] at hc
    have hz' := ((g_C a false z 0).mp hc).2
    refine ⟨_,F.mem_toFinset.mpr ⟨⟨z,hz'⟩,rfl⟩,?_⟩
    change (embed a z)⁻¹ * x ∈ _
    have hh := (mem_centralizer_iff.mp hc d hd')
    have he : (embed a z)⁻¹ * x = d := inv_mul_eq_iff_eq_mul.mpr (by
      rw [← hh,hz,mul_inv_cancel_left])
    rwa [he]
  rw [K_identity,← hL,closureIdentityIdeal_killSubgroup] at he
  subst L
  exact hL.symm.trans hK

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Three
