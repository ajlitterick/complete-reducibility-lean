/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Algebra.Algebra.Hom
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Zariski-closed sets of `k`-points

For a commutative `k`-algebra `B` (the coordinate ring of an affine `k`-scheme `X = Spec B`), the
`k`-points of `X` are the `k`-algebra maps `B →ₐ[k] k`. This file sets up the Zariski topology on
them in elementary terms:

* `zeroLocus J`: the points killing every element of `J ⊆ B`;
* `IsZariskiClosedPts S`: `S = zeroLocus J` for some ideal `J`;
* `ptsVanishingIdeal S`: the ideal of functions vanishing on `S`;
* `ptsClosure S := zeroLocus (ptsVanishingIdeal S)`, the least Zariski-closed superset of `S`
  (`ptsClosure_subset_iff`), from the Galois connection `subset_zeroLocus_iff`;
* for a group `Γ` acting on the points, `IsClosedOrbit Γ y`: the orbit `Γ • y` is Zariski-closed.

These generalise `vanishingIdeal` / `KillsIdeal`, which are stated for subgroups of `G(k)`.
Second module of the GIT infrastructure used in `CompleteReducibility.Tuples`.
-/

universe u v

namespace AlgebraicGeometry

namespace GroupScheme

section ZariskiPoints

variable {k : Type u} [CommRing k] {B : Type v} [CommRing B] [Algebra k B]

/-- The `k`-points of `Spec B` at which every element of `J` vanishes. -/
def zeroLocus (J : Set B) : Set (B →ₐ[k] k) := {y | ∀ b ∈ J, y b = 0}

/-- A set of `k`-points of `Spec B` is Zariski-closed if it is the zero locus of an ideal. -/
def IsZariskiClosedPts (S : Set (B →ₐ[k] k)) : Prop := ∃ J : Ideal B, S = zeroLocus J

/-- The ideal of functions vanishing at every point of `S`. -/
def ptsVanishingIdeal (S : Set (B →ₐ[k] k)) : Ideal B where
  carrier := {b | ∀ y ∈ S, y b = 0}
  add_mem' ha hb y hy := by rw [map_add, ha y hy, hb y hy, add_zero]
  zero_mem' y _ := map_zero y
  smul_mem' c b hb y hy := by rw [smul_eq_mul, map_mul, hb y hy, mul_zero]

/-- The Zariski closure of a set of `k`-points. -/
def ptsClosure (S : Set (B →ₐ[k] k)) : Set (B →ₐ[k] k) := zeroLocus (ptsVanishingIdeal S : Set B)

lemma mem_zeroLocus {J : Set B} {y : B →ₐ[k] k} : y ∈ zeroLocus J ↔ ∀ b ∈ J, y b = 0 := Iff.rfl

lemma mem_ptsVanishingIdeal {S : Set (B →ₐ[k] k)} {b : B} :
    b ∈ ptsVanishingIdeal S ↔ ∀ y ∈ S, y b = 0 := Iff.rfl

lemma zeroLocus_anti {J J' : Set B} (h : J ⊆ J') : zeroLocus (k := k) J' ⊆ zeroLocus J :=
  fun _ hy b hb => hy b (h hb)

lemma zeroLocus_span (J : Set B) : zeroLocus (k := k) (Ideal.span J : Set B) = zeroLocus J := by
  refine Set.Subset.antisymm (zeroLocus_anti Ideal.subset_span) fun y hy b hb => ?_
  have hle : Ideal.span J ≤ ptsVanishingIdeal {y} :=
    Ideal.span_le.2 fun c hc _ hz => hz ▸ hy c hc
  exact hle hb y rfl

/-- Every zero locus is Zariski-closed. -/
lemma isZariskiClosedPts_zeroLocus (J : Set B) : IsZariskiClosedPts (zeroLocus (k := k) J) :=
  ⟨Ideal.span J, (zeroLocus_span J).symm⟩

/-- The Galois connection between sets of points and sets of functions. -/
lemma subset_zeroLocus_iff {S : Set (B →ₐ[k] k)} {J : Set B} :
    S ⊆ zeroLocus J ↔ J ⊆ ptsVanishingIdeal S :=
  ⟨fun h _ hb _ hy => h hy _ hb, fun h _ hy _ hb => h hb _ hy⟩

lemma subset_ptsClosure (S : Set (B →ₐ[k] k)) : S ⊆ ptsClosure S :=
  subset_zeroLocus_iff.2 subset_rfl

lemma isZariskiClosedPts_ptsClosure (S : Set (B →ₐ[k] k)) : IsZariskiClosedPts (ptsClosure S) :=
  ⟨_, rfl⟩

/-- The closure of `S` is the least Zariski-closed set containing `S`. -/
lemma ptsClosure_subset_iff {S T : Set (B →ₐ[k] k)} (hT : IsZariskiClosedPts T) :
    ptsClosure S ⊆ T ↔ S ⊆ T := by
  refine ⟨(subset_ptsClosure S).trans, fun h => ?_⟩
  obtain ⟨J, rfl⟩ := hT
  exact zeroLocus_anti (subset_zeroLocus_iff.1 h)

lemma isZariskiClosedPts_iff_ptsClosure_eq {S : Set (B →ₐ[k] k)} :
    IsZariskiClosedPts S ↔ ptsClosure S = S :=
  ⟨fun h => Set.Subset.antisymm ((ptsClosure_subset_iff h).2 subset_rfl) (subset_ptsClosure S),
    fun h => h ▸ isZariskiClosedPts_ptsClosure S⟩

lemma ptsClosure_mono {S T : Set (B →ₐ[k] k)} (h : S ⊆ T) : ptsClosure S ⊆ ptsClosure T :=
  (ptsClosure_subset_iff (isZariskiClosedPts_ptsClosure T)).2 (h.trans (subset_ptsClosure T))

/-! ### Closed orbits -/

variable (Γ : Type*) [Group Γ] [MulAction Γ (B →ₐ[k] k)]

/-- The orbit of the point `y` under `Γ` is Zariski-closed. -/
def IsClosedOrbit (y : B →ₐ[k] k) : Prop := IsZariskiClosedPts (MulAction.orbit Γ y)

variable {Γ}

/-- Closedness of an orbit does not depend on the chosen point of the orbit. -/
lemma isClosedOrbit_iff_of_mem_orbit {y y' : B →ₐ[k] k} (h : y' ∈ MulAction.orbit Γ y) :
    IsClosedOrbit Γ y' ↔ IsClosedOrbit Γ y := by
  rw [IsClosedOrbit, IsClosedOrbit, MulAction.orbit_eq_iff.2 h]

end ZariskiPoints

end GroupScheme

end AlgebraicGeometry
