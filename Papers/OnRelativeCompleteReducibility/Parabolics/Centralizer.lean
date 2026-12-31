import AlgGroups.Structure.Dynamic.Units.Centraliser
import Papers.OnRelativeCompleteReducibility.Parabolics.Units.UnitLifting
import AlgGroups.Structure.Levi.LeviConjugacy
import AlgGroups.Structure.Levi.LeviTorus

/-!
# Relative irreducibility and centralizers

Separate the relative complete reducibility condition from the obstruction
coming from proper ambient Levis defined by cocharacters in K.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

/-- No proper allowed Levi contains H precisely when the second condition
on the right holds. Both signs are needed to deduce it from irreducibility
over an arbitrary ring. -/
theorem isRelativelyGIrreducible_iff_relativeCR_and_levi
    {R : Type u} [CommRing R] {A : Type u} [CommRing A] [HopfAlgebra R A]
    {K : ClosedSubgroupScheme (Spec[R] A)}
    {H : Subgroup (Points (Spec[R] A) (baseSpec R))} :
    IsRelativelyGIrreducible R A K H ↔
      IsRelativelyGCompletelyReducible R A K H ∧
      ∀ c : Cocharacter R K.carrier, H ≤ dynamicLevi R A (K.cocharacter R c) →
        dynamicLevi R A (K.cocharacter R c) = ⊤ := by
  constructor
  · intro h
    refine ⟨h.isRelativelyGCompletelyReducible, fun c hc => ?_⟩
    obtain ⟨hp, hn⟩ := (le_dynamicLevi_iff _).mp hc
    rw [← dynamicParabolic_inter_neg, h c hp, ← K.cocharacter_neg, h c.neg hn, inf_top_eq]
  · rintro ⟨h, hl⟩ c hc
    obtain ⟨d, he, hd⟩ := h c hc
    exact he.trans (top_unique ((hl d hd).ge.trans (dynamicLevi_le_dynamicParabolic R A _)))

variable {k : Type u} [Field k] [Infinite k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {H : Subgroup (Points (Spec[k] A) (baseSpec k))}

/-- A useful sufficient condition for relative CR to be equivalent to
relative irreducibility. Only the centralizer inside K matters. -/
theorem isRelativelyGIrreducible_iff_relativeCR_of_centralizer_le_center
    (hz : K.pointsSubgroup (baseSpec k) ⊓ Subgroup.centralizer (H : Set _) ≤ Subgroup.center _) :
    IsRelativelyGIrreducible k A K H ↔ IsRelativelyGCompletelyReducible k A K H := by
  have := infinite_units_of_infinite_field (k := k)
  exact isRelativelyGIrreducible_iff_relativeCR_of_centralizer_units hz

end AlgebraicGeometry.GroupScheme
