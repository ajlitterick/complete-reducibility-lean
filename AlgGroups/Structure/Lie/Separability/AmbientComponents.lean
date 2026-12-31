import AlgGroups.Structure.Disconnected.ComponentIndex
import AlgGroups.Structure.Disconnected.RootDatum
import AlgGroups.Structure.Lie.Separability.FiniteExtension
import AlgGroups.Structure.Lie.Separability.ImageIndices

/-! # Separability in disconnected groups via the action on the identity component -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] [_root_.IsReduced A]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "E" => identityComponentIdeal k A
local notation:max "G₀" => killSubgroup (k := k) E
local notation:max "C" => centraliserPoints k E

/-- The kernel of conjugation on G° is its centraliser. The condition
on the order of the component image ensures separability in G. -/
theorem separable_of_component
    (habs : ∀ X : Subgroup (Pt (A ⧸ E)), IsSeparablePts X)
    (H : Subgroup (Pt A)) (hi : (imageIndex H G₀ C : k) ≠ 0) : IsSeparablePts H := by
  have hn : H ≤ normaliserPoints k E := by
    rw [normaliser_points_eq,normalizer_eq_top_iff.mpr normal_killSubgroup_identityComponentIdeal]
    exact le_top
  have hd : (G₀ ⊔ C : Subgroup (Pt A)).relIndex H ∣ imageIndex H G₀ C :=
    relIndex_dvd_of_le_left _ (sup_le_sup inf_le_right inf_le_right)
  have h := separable_of_absolute E habs H hn (fun he =>
    hi ((ringChar.spec k _).mpr ((ringChar.dvd he).trans hd)))
  rw [IsSeparableFor,pointDerivationKill_identityComponentIdeal,top_inf_eq] at h
  refine le_antisymm (pointDerivationKill_radical_centraliserPtsIdeal_le H) ?_
  rw [← h]
  exact pointDerivationKill_anti (Ideal.radical_mono le_sup_right)

end AlgebraicGeometry.GroupScheme
