import AlgGroups.Structure.Lie.Separability.CentralProduct
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Separability.Examples.NormaliserLie

/-! # The one-dimensional Lie algebra in Remark 5.3

Over a field of characteristic two any linear involution on a line is
trivial. Both cosets of the torus normaliser therefore act trivially
on the Lie algebra of the normaliser. -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.PGLTwo

variable {k B : Type u} [Field k] [IsAlgClosed k] [CommRing B] [HopfAlgebra k B]
  [Algebra.FiniteType k B]
variable (I : Ideal B) [I.IsHopfIdeal k] [IsDomain (B ⧸ I)] (hT : IsMaxTorusIdeal k B I)

local notation "Pt" => WithConv (B →ₐ[k] k)
local notation "N" => normaliserPoints k I
local notation "T" => killSubgroup (k := k) I
local notation "L" => pointDerivationKill (k := k) I

include hT in
private theorem torus_fixes : L ≤ lieFixed T := by
  intro x hx g hg
  refine Ad_eq_self_of_forall_commute (Γ := T) (fun y hy =>
    mul_comm_of_killsIdeal_isTorus I hT.isTorus ((mem_killSubgroup_iff _ _).mp hg)
      ((mem_killSubgroup_iff _ _).mp hy)) ?_
  rwa [vanishingIdeal_killSubgroup]

theorem line_dim (hd : algDim (B ⧸ I) = 1) : Module.finrank k L = 1 := by
  rw [← (pointDerivationQuotEquiv (k := k) I).finrank_eq,
    algDim_eq_finrank_pointDerivation,hd]

variable [CharP k 2]

include hT in
private theorem involution_fixes (hd : algDim (B ⧸ I) = 1) {s : Pt}
    (hs : s ∈ N) (hs₂ : s * s = 1) (x : PointDerivation k B) (hx : x ∈ L) : Ad s x = x := by
  by_cases hz : x = 0
  · rw [hz,map_zero]
  have hst := stable_of_normalises I N le_rfl s hs x hx
  obtain ⟨a,ha⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨x,hx⟩ : L)
    (fun h => hz (congrArg Subtype.val h))).mp (line_dim I hd) ⟨_,hst⟩
  have he : Ad s x = a • x := (congrArg Subtype.val ha).symm
  have hone : a * a = 1 := by
    apply smul_left_injective k hz
    change (a * a) • x = (1 : k) • x
    rw [mul_smul,← he,← map_smul,← he,← Ad_mul_apply',hs₂,one_smul]
    exact torus_fixes I hT hx 1 (one_mem _)
  rw [he,char_two_one hone,one_smul]

include hT in
theorem normaliser_fixes (hd : algDim (B ⧸ I) = 1) {s : Pt}
    (hs : s ∈ N) (hs₂ : s * s = 1) (h : ∀ g ∈ N, g ∈ T ∨ g * s ∈ T) :
    L ≤ lieFixed N := by
  intro x hx g hg
  rcases h g hg with ht|ht
  · exact torus_fixes I hT hx g ht
  have hgs := torus_fixes I hT hx _ ht
  rwa [Ad_mul_apply',involution_fixes I hT hd hs hs₂ x hx] at hgs

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.PGLTwo
