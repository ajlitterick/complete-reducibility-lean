/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Dynamic.Units.Separation
import AlgGroups.Structure.Dynamic.Dynamic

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

theorem dynamicLevi_eq_centralizer_units [IsDomain R] [Infinite Rˣ]
    (c : Cocharacter R (Spec[R] A)) :
    dynamicLevi R A c = Subgroup.centralizer (Set.range fun t : Rˣ =>
      mapPoints (Spec[R] A) (unitSection t) c.hom) :=
  unitsSeparatePowers_of_infinite_units.dynamicLevi_eq_centralizer_units c

/-- Under faithful unit evaluation the centre of the point group
lies in every dynamic Levi. -/
theorem UnitsSeparatePowers.center_le_dynamicLevi (hs : UnitsSeparatePowers R)
    (c : Cocharacter R (Spec[R] A)) : Subgroup.center _ ≤ dynamicLevi R A c := by
  rw [hs.dynamicLevi_eq_centralizer_units]
  exact fun _ hx => Subgroup.mem_centralizer_iff.mpr fun x _ => Subgroup.mem_center_iff.mp hx x

end AlgebraicGeometry.GroupScheme
