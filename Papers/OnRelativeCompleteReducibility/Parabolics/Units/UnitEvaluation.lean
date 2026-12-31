import AlgGroups.Structure.Dynamic.Units.Evaluation
import Papers.OnRelativeCompleteReducibility.Parabolics.Units.UnitSeparation

/-!
# Detecting centralizers by evaluating at units

Over an arbitrary commutative ring one may test on the universal
multiplicative-group point against constant points. If units separate powers
one may evaluate first and work entirely in G(R). This includes domains
with infinitely many units.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {R : Type u} [CommRing R] {A : Type u} [CommRing A] [HopfAlgebra R A]
  {K : ClosedSubgroupScheme (Spec[R] A)}
  {H : Subgroup (Points (Spec[R] A) (baseSpec R))}

/-- A universal centralizer criterion. Only commutation with the
constant G(R)-points on the multiplicative group is required. -/
theorem isRelativelyGIrreducible_iff_relativeCR_of_gm_centralizer
    (hz : K.pointsSubgroup (Gm R) ⊓
      Subgroup.centralizer (gmProjPointsHom R A '' (H : Set _)) ≤
        Subgroup.centralizer (Set.range (gmProjPointsHom R A))) :
    IsRelativelyGIrreducible R A K H ↔ IsRelativelyGCompletelyReducible R A K H := by
  refine ⟨fun h => h.isRelativelyGCompletelyReducible, fun h c hc => ?_⟩
  obtain ⟨d, he, hd⟩ := h c hc
  rw [he]
  have hK : (K.cocharacter R d).hom ∈ K.pointsSubgroup (Gm R) := ⟨d.hom, rfl⟩
  have hc' := hz ⟨hK, (le_dynamicLevi_iff_hom_mem_centralizer _).mp hd⟩
  exact dynamicParabolic_eq_top_of_commute _ fun x =>
    (Subgroup.mem_centralizer_iff.mp hc' _ ⟨x, rfl⟩).symm

/-- If units separate powers the criterion can be checked on R-points. -/
theorem UnitsSeparatePowers.isRelativelyGIrreducible_iff_relativeCR (hs : UnitsSeparatePowers R)
    (hz : K.pointsSubgroup (baseSpec R) ⊓ Subgroup.centralizer (H : Set _) ≤ Subgroup.center _) :
    IsRelativelyGIrreducible R A K H ↔ IsRelativelyGCompletelyReducible R A K H := by
  apply isRelativelyGIrreducible_iff_relativeCR_of_gm_centralizer
  rintro y ⟨hy, h⟩
  apply Subgroup.mem_centralizer_iff.mpr
  rintro _ ⟨g, rfl⟩
  apply gmPoints_ext_of_units hs
  intro t
  rw [map_mul, map_mul, mapPoints_unitSection_gmProj]
  refine Subgroup.mem_center_iff.mp (hz ⟨?_, Subgroup.mem_centralizer_iff.mpr ?_⟩) g
  · obtain ⟨z, rfl⟩ := hy
    exact ⟨unitSection t ≫ z, Category.assoc (unitSection t) z K.incl⟩
  · intro x hx
    simpa only [map_mul, mapPoints_unitSection_gmProj] using
      congrArg (mapPoints (Spec[R] A) (unitSection t))
        (Subgroup.mem_centralizer_iff.mp h _ ⟨x, hx, rfl⟩)

theorem isRelativelyGIrreducible_iff_relativeCR_of_centralizer_units
    [IsDomain R] [Infinite Rˣ]
    (hz : K.pointsSubgroup (baseSpec R) ⊓ Subgroup.centralizer (H : Set _) ≤ Subgroup.center _) :
    IsRelativelyGIrreducible R A K H ↔ IsRelativelyGCompletelyReducible R A K H :=
  unitsSeparatePowers_of_infinite_units.isRelativelyGIrreducible_iff_relativeCR hz

theorem UnitsSeparatePowers.relativeCR_of_le_center (hs : UnitsSeparatePowers R)
    (hz : H ≤ Subgroup.center _) : IsRelativelyGCompletelyReducible R A K H :=
  fun c _ => ⟨c, rfl, hz.trans (hs.center_le_dynamicLevi _)⟩

end AlgebraicGeometry.GroupScheme
