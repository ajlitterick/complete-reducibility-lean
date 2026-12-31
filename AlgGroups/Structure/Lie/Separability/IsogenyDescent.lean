import AlgGroups.Structure.Lie.Fixed
import AlgGroups.Structure.Tori.SolvablePullbacks

/-! # Descent of separability along a separable isogeny

Lift a fixed vector uniquely across the differential. The preimage
subgroup fixes the lift, and its reduced centraliser maps into the
reduced centraliser downstairs. -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme

variable {k A B : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)

theorem separable_descent (f : A →ₐc[k] B)
    (hs : Function.Surjective (kPointsPullHom f))
    (hb : Function.Bijective (PointDerivation.map f))
    (h : ∀ X : Subgroup (Pt B), IsSeparablePts X)
    (H : Subgroup (Pt A)) : IsSeparablePts H := by
  let π := kPointsPullHom f
  let X := H.comap π
  refine le_antisymm (pointDerivationKill_radical_centraliserPtsIdeal_le _) ?_
  intro D hD
  obtain ⟨E, rfl⟩ := hb.2 D
  have hE : E ∈ lieFixed X := by
    refine (mem_lieFixed_iff _ _).mpr fun g hg => hb.1 ?_
    rw [PointDerivation.map_Ad]
    exact (mem_lieFixed_iff _ _).mp hD (π g) hg
  rw [← show _ = lieFixed X from h X,radical_centraliserPtsIdeal_eq_vanishingIdeal] at hE
  rw [radical_centraliserPtsIdeal_eq_vanishingIdeal]
  intro a ha
  apply hE (f a)
  intro y hy
  apply ha (π y)
  refine mem_centralizer_iff.mpr fun x hx => ?_
  obtain ⟨g, rfl⟩ := hs x
  change π g * π y = π y * π g
  rw [← map_mul,← map_mul,(mem_centralizer_iff.mp hy) g (show g ∈ X from hx)]

end AlgebraicGeometry.GroupScheme
