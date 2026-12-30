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

noncomputable def unitSection (t : Rˣ) : baseSpec R ⟶ Gm R :=
  Spec.mapMulEquiv (R := R) (S := GmHopf R) (T := R) (toConv (evalUnitAlgHom t))

theorem mapPoints_unitSection_specMap (t : Rˣ) (g : A →ₐ[R] GmHopf R) :
    mapPoints (Spec[R] A) (unitSection t) (Spec.mapMulEquiv (toConv g)) =
      Spec.mapMulEquiv (toConv ((evalUnitAlgHom t).comp g)) :=
  specMapMulEquiv_mapPoints R A (evalUnitAlgHom t) g

theorem mapPoints_unitSection_gmProj (t : Rˣ) (g : Points (Spec[R] A) (baseSpec R)) :
    mapPoints (Spec[R] A) (unitSection t) (gmProjPointsHom R A g) = g := by
  obtain ⟨⟨x⟩, rfl⟩ := (Spec.mapMulEquiv (R := R) (S := A) (T := R)).surjective g
  rw [gmProjPointsHom_specMap, mapPoints_unitSection_specMap]
  apply congrArg (fun h : A →ₐ[R] R => Spec.mapMulEquiv (toConv h))
  exact AlgHom.ext fun a => (evalUnitAlgHom t).commutes (x a)

/-- A point over the multiplicative group is determined by its
evaluations at units, with no finite type condition on G. -/
theorem gmPoints_ext_of_units (hs : UnitsSeparatePowers R)
    {x y : Points (Spec[R] A) (Gm R)}
    (h : ∀ t : Rˣ, mapPoints (Spec[R] A) (unitSection t) x =
      mapPoints (Spec[R] A) (unitSection t) y) : x = y := by
  obtain ⟨⟨f⟩, rfl⟩ := (Spec.mapMulEquiv (R := R) (S := A) (T := GmHopf R)).surjective x
  obtain ⟨⟨g⟩, rfl⟩ := (Spec.mapMulEquiv (R := R) (S := A) (T := GmHopf R)).surjective y
  apply congrArg (fun u : A →ₐ[R] GmHopf R => Spec.mapMulEquiv (toConv u))
  refine AlgHom.ext fun a => unitsSeparatePowers_iff_laurent_ext.mp hs _ _ fun t => ?_
  specialize h t
  rw [mapPoints_unitSection_specMap, mapPoints_unitSection_specMap,
    EmbeddingLike.apply_eq_iff_eq] at h
  exact congrArg (fun z : WithConv (A →ₐ[R] R) => z.ofConv a) h

/-- Test Levi containment by commutation with constant sections. -/
theorem le_dynamicLevi_iff_hom_mem_centralizer (c : Cocharacter R (Spec[R] A)) :
    H ≤ dynamicLevi R A c ↔
      c.hom ∈ Subgroup.centralizer (gmProjPointsHom R A '' (H : Set _)) := by
  rw [Subgroup.mem_centralizer_iff, Set.forall_mem_image]
  constructor
  · intro h x hx
    have he : c.hom * gmProjPointsHom R A x * c.hom⁻¹ = gmProjPointsHom R A x := h hx
    exact (mul_inv_eq_iff_eq_mul.mp he).symm
  · intro h x hx
    change c.hom * gmProjPointsHom R A x * c.hom⁻¹ = gmProjPointsHom R A x
    exact mul_inv_eq_iff_eq_mul.mpr (h hx).symm

/-- The universal Levi condition can be tested in G(R) when a Laurent
polynomial is determined by its unit evaluations. -/
theorem UnitsSeparatePowers.dynamicLevi_eq_centralizer_units (hs : UnitsSeparatePowers R)
    (c : Cocharacter R (Spec[R] A)) :
    dynamicLevi R A c = Subgroup.centralizer (Set.range fun t : Rˣ =>
      mapPoints (Spec[R] A) (unitSection t) c.hom) := by
  ext x
  rw [Subgroup.mem_centralizer_iff, Set.forall_mem_range]
  change c.hom * gmProjPointsHom R A x * c.hom⁻¹ = gmProjPointsHom R A x ↔ _
  rw [mul_inv_eq_iff_eq_mul]
  constructor
  · intro h t
    simpa only [map_mul, mapPoints_unitSection_gmProj] using
      congrArg (mapPoints (Spec[R] A) (unitSection t)) h
  · intro h
    apply gmPoints_ext_of_units hs
    intro t
    rw [map_mul, map_mul, mapPoints_unitSection_gmProj]
    exact h t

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

theorem dynamicLevi_eq_centralizer_units [IsDomain R] [Infinite Rˣ]
    (c : Cocharacter R (Spec[R] A)) :
    dynamicLevi R A c = Subgroup.centralizer (Set.range fun t : Rˣ =>
      mapPoints (Spec[R] A) (unitSection t) c.hom) :=
  unitsSeparatePowers_of_infinite_units.dynamicLevi_eq_centralizer_units c

theorem isRelativelyGIrreducible_iff_relativeCR_of_centralizer_units
    [IsDomain R] [Infinite Rˣ]
    (hz : K.pointsSubgroup (baseSpec R) ⊓ Subgroup.centralizer (H : Set _) ≤ Subgroup.center _) :
    IsRelativelyGIrreducible R A K H ↔ IsRelativelyGCompletelyReducible R A K H :=
  unitsSeparatePowers_of_infinite_units.isRelativelyGIrreducible_iff_relativeCR hz

/-- Under faithful unit evaluation the centre of the point group
lies in every dynamic Levi. -/
theorem UnitsSeparatePowers.center_le_dynamicLevi (hs : UnitsSeparatePowers R)
    (c : Cocharacter R (Spec[R] A)) : Subgroup.center _ ≤ dynamicLevi R A c := by
  rw [hs.dynamicLevi_eq_centralizer_units]
  exact fun _ hx => Subgroup.mem_centralizer_iff.mpr fun x _ => Subgroup.mem_center_iff.mp hx x

theorem UnitsSeparatePowers.relativeCR_of_le_center (hs : UnitsSeparatePowers R)
    (hz : H ≤ Subgroup.center _) : IsRelativelyGCompletelyReducible R A K H :=
  fun c _ => ⟨c, rfl, hz.trans (hs.center_le_dynamicLevi _)⟩

end AlgebraicGeometry.GroupScheme
