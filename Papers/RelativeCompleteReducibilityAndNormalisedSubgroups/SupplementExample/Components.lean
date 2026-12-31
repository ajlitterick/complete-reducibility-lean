import CompleteReducibility.NormalCentraliserCR
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.SupplementExample.Perfect

/-! # Connected components in the extension of Remark 3.2 -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Three

variable {k : Type u} [Field k] [IsAlgClosed k] (a : k)
local notation:max "A" => Coords a
local notation:max "N" => WithConv (Coords a →ₐ[k] k)
local notation:max "I" S:max => vanishingIdeal k (Coords a) S

theorem C_closed : IsZariskiClosedPoints (C a) := isZariskiClosedPoints_centraliser_set _

theorem U_le_H : U a ≤ H a := by
  rintro _ ⟨z,rfl⟩
  exact ⟨false,z.toAdd,rfl⟩

theorem H_identity : closureIdentityIdeal (H a) = I (U a) := by
  classical
  let F := Set.finite_range (fun i : Bool => g a (i,1,0))
  refine Eq.trans (closureIdentityIdeal_eq_of_finset_cover (U_le_H a) F.toFinset ?_) (U_identity a)
  rintro _ ⟨i,z,rfl⟩
  refine ⟨_,F.mem_toFinset.mpr ⟨i,rfl⟩,Multiplicative.ofAdd z,?_⟩
  rw [eq_inv_mul_iff_mul_eq]
  change g a (i,1,0) * g a (false,1,z) = g a (i,1,z)
  rw [g_mul]
  simp [op,twist_one]

variable [CharP k 2]

theorem C_identity : closureIdentityIdeal (C a) = I (U a) := by
  classical
  have : Finite (center (SL k)) := centre_finite
  let F := Set.finite_range (fun z : center (SL k) => embed a z.val)
  refine Eq.trans (closureIdentityIdeal_eq_of_finset_cover (U_le_C a) F.toFinset ?_) (U_identity a)
  intro x hx
  obtain ⟨⟨i,m,z⟩,rfl⟩ := g_surj a x
  obtain ⟨rfl,hm⟩ := (g_C a i m z).mp hx
  refine ⟨_,F.mem_toFinset.mpr ⟨⟨m,hm⟩,rfl⟩,Multiplicative.ofAdd z,?_⟩
  rw [eq_inv_mul_iff_mul_eq]
  change g a (false,m,0) * g a (false,1,z) = _
  rw [g_mul]
  simp [op,twist_one]

theorem M_identity : closureIdentityIdeal (M a) = I (K a) := by
  classical
  let F := Set.finite_range (fun t : Bool × Bool => g a (t.1,1,if t.2 then a else 0))
  refine Eq.trans (closureIdentityIdeal_eq_of_finset_cover (K_le_M a) F.toFinset ?_) (K_identity a)
  rintro _ ⟨i,m,z,hz,rfl⟩
  have hf : g a (i,1,z) ∈ F.toFinset := by
    apply F.mem_toFinset.mpr
    rcases hz with rfl|rfl
    · exact ⟨(i,false),rfl⟩
    · exact ⟨(i,true),rfl⟩
  refine ⟨_,hf,twist i m,?_⟩
  rw [eq_inv_mul_iff_mul_eq]
  change g a (i,1,z) * g a (false,twist i m,0) = _
  rw [g_mul]
  simp [op,twist_twist,show ∀ t : SL k, twist false t = t from fun _ => rfl]

theorem M_reductive : IsReductive k (Spec[k] (A ⧸ I (M a))) := by
  apply isReductive_quotient_of_isReductive_identityComponent
  change IsReductive k (Spec[k] (A ⧸ closureIdentityIdeal (M a)))
  suffices ∀ (J : Ideal A) [J.IsHopfIdeal k], J = I (K a) → IsReductive k (Spec[k] (A ⧸ J)) from
    this _ (M_identity a)
  rintro J _ rfl
  exact K_reductive a

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Three
