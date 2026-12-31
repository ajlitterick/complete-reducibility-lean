/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.Char.Cases
import CompleteReducibility.SerreRankBound.E6Eleven

/-!
# Serre's theorem for subgroups of type `A₁`: type `E₆` in characteristic `7`

* `gcr_E6_seven`: the image of every homomorphism from `SL₂` to a simply connected group of type `E₆` in characteristic `7` is completely reducible.
* `serreA1_E6_seven`: the same as a `SerreBound.SerreA1`.

The bound of `gcr_of_heights` needs `p ≥ 11`. For `p = 7` there are `92` cases for the first five steps and the step of weight `14 q` of a chain of roots (`cfgsE6`; the kernel checks
that there are no others). In most cases there are no values of the simple roots with the sum zero on the first level. In two cases (Levi subgroup of type `A₅`) the values depend on a
parameter, see `par_E6_left` and `par_E6_right`; in the other cases they are determined. They are excluded by the trace on a part of a level or by the next weight in a level.
-/

open CategoryTheory AlgebraicGeometry WithConv

universe u

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1

open IntVector SerreBound

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-- The positive roots of `E₆` as vectors of coefficients. -/
def posE6 : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 1, 1], [0, 0, 0, 1, 1, 0], [0, 0, 1, 1, 0, 0], [0, 1, 0, 1, 0, 0], [1, 0, 1, 0, 0, 0], [0, 0, 0, 1, 1, 1],
   [0, 0, 1, 1, 1, 0], [0, 1, 0, 1, 1, 0], [0, 1, 1, 1, 0, 0], [1, 0, 1, 1, 0, 0], [0, 0, 1, 1, 1, 1], [0, 1, 0, 1, 1, 1],
   [0, 1, 1, 1, 1, 0], [1, 0, 1, 1, 1, 0], [1, 1, 1, 1, 0, 0], [0, 1, 1, 1, 1, 1], [0, 1, 1, 2, 1, 0], [1, 0, 1, 1, 1, 1],
   [1, 1, 1, 1, 1, 0], [0, 1, 1, 2, 1, 1], [1, 1, 1, 1, 1, 1], [1, 1, 1, 2, 1, 0], [0, 1, 1, 2, 2, 1], [1, 1, 1, 2, 1, 1],
   [1, 1, 2, 2, 1, 0], [1, 1, 1, 2, 2, 1], [1, 1, 2, 2, 1, 1], [1, 1, 2, 2, 2, 1], [1, 1, 2, 3, 2, 1], [1, 2, 2, 3, 2, 1]]

/-- The differences of heights. -/
theorem heights_E6 : Heights datE6 6 rootsE6 posE6 10 6 := ⟨by decide +kernel, by decide +kernel⟩

theorem full_E6 : Full datE6 6 rootsE6 posE6 := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The cases. -/
def cfgsE6 : List (Cfg 6) :=
  [⟨0, 1, [1, 1, 1, 1, 0, 0], [1, 1, 2, 2, 2, 1], [1, 2, 2, 3, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0]]⟩,
   ⟨0, 1, [1, 1, 1, 1, 0, 0], [1, 1, 2, 3, 2, 1], [1, 2, 2, 3, 2, 1], [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0]]⟩,
   ⟨0, 1, [1, 1, 1, 1, 1, 0], [1, 1, 2, 3, 2, 1], [1, 2, 2, 3, 2, 1], [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0]]⟩,
   ⟨0, 2, [1, 0, 1, 0, 0, 0], [1, 1, 1, 2, 1, 1], [1, 1, 2, 2, 1, 1], [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0]]⟩,
   ⟨0, 2, [1, 0, 1, 0, 0, 0], [1, 1, 1, 2, 1, 1], [1, 1, 2, 2, 2, 1], [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0]]⟩,
   ⟨0, 2, [1, 0, 1, 0, 0, 0], [1, 1, 1, 2, 1, 1], [1, 1, 2, 3, 2, 1], [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0]]⟩,
   ⟨0, 2, [1, 0, 1, 0, 0, 0], [1, 1, 1, 2, 1, 1], [1, 2, 2, 3, 2, 1], [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0]]⟩,
   ⟨0, 2, [1, 0, 1, 0, 0, 0], [1, 1, 1, 2, 2, 1], [1, 1, 2, 2, 2, 1], [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0]]⟩,
   ⟨0, 2, [1, 0, 1, 0, 0, 0], [1, 1, 1, 2, 2, 1], [1, 1, 2, 3, 2, 1], [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0]]⟩,
   ⟨0, 2, [1, 0, 1, 0, 0, 0], [1, 1, 1, 2, 2, 1], [1, 2, 2, 3, 2, 1], [[0, 0, 0, 1, 0, 0]]⟩,
   ⟨0, 2, [1, 0, 1, 1, 0, 0], [1, 1, 1, 2, 2, 1], [1, 1, 2, 2, 2, 1], [[0, 1, 0, 0, 0, 0]]⟩,
   ⟨0, 2, [1, 0, 1, 1, 0, 0], [1, 1, 1, 2, 2, 1], [1, 1, 2, 3, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0]]⟩,
   ⟨0, 2, [1, 0, 1, 1, 0, 0], [1, 1, 1, 2, 2, 1], [1, 2, 2, 3, 2, 1], [[0, 0, 0, 1, 0, 0]]⟩,
   ⟨0, 5, [1, 0, 0, 0, 0, 0], [1, 1, 1, 2, 1, 0], [1, 1, 1, 2, 1, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0]]⟩,
   ⟨0, 5, [1, 0, 0, 0, 0, 0], [1, 1, 1, 2, 1, 0], [1, 1, 1, 2, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0]]⟩,
   ⟨0, 5, [1, 0, 0, 0, 0, 0], [1, 1, 1, 2, 1, 0], [1, 1, 2, 2, 1, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0]]⟩,
   ⟨0, 5, [1, 0, 0, 0, 0, 0], [1, 1, 1, 2, 1, 0], [1, 1, 2, 2, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0]]⟩,
   ⟨0, 5, [1, 0, 0, 0, 0, 0], [1, 1, 1, 2, 1, 0], [1, 1, 2, 3, 2, 1], [[0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0]]⟩,
   ⟨0, 5, [1, 0, 0, 0, 0, 0], [1, 1, 1, 2, 1, 0], [1, 2, 2, 3, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0]]⟩,
   ⟨0, 5, [1, 0, 0, 0, 0, 0], [1, 1, 2, 2, 1, 0], [1, 1, 2, 2, 1, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0]]⟩,
   ⟨0, 5, [1, 0, 0, 0, 0, 0], [1, 1, 2, 2, 1, 0], [1, 1, 2, 2, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0]]⟩,
   ⟨0, 5, [1, 0, 0, 0, 0, 0], [1, 1, 2, 2, 1, 0], [1, 1, 2, 3, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0]]⟩,
   ⟨0, 5, [1, 0, 0, 0, 0, 0], [1, 1, 2, 2, 1, 0], [1, 2, 2, 3, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0]]⟩,
   ⟨0, 5, [1, 0, 1, 0, 0, 0], [1, 1, 2, 2, 1, 0], [1, 1, 2, 2, 1, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0]]⟩,
   ⟨0, 5, [1, 0, 1, 0, 0, 0], [1, 1, 2, 2, 1, 0], [1, 1, 2, 2, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0]]⟩,
   ⟨0, 5, [1, 0, 1, 0, 0, 0], [1, 1, 2, 2, 1, 0], [1, 1, 2, 3, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0]]⟩,
   ⟨0, 5, [1, 0, 1, 0, 0, 0], [1, 1, 2, 2, 1, 0], [1, 2, 2, 3, 2, 1], [[0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0]]⟩,
   ⟨1, 0, [0, 1, 0, 0, 0, 0], [0, 1, 1, 2, 1, 1], [1, 1, 1, 2, 1, 1], [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0]]⟩,
   ⟨1, 0, [0, 1, 0, 0, 0, 0], [0, 1, 1, 2, 1, 1], [1, 1, 1, 2, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0]]⟩,
   ⟨1, 0, [0, 1, 0, 0, 0, 0], [0, 1, 1, 2, 1, 1], [1, 1, 2, 2, 1, 1], [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0]]⟩,
   ⟨1, 0, [0, 1, 0, 0, 0, 0], [0, 1, 1, 2, 1, 1], [1, 1, 2, 2, 2, 1], [[0, 0, 0, 1, 0, 0]]⟩,
   ⟨1, 0, [0, 1, 0, 0, 0, 0], [0, 1, 1, 2, 1, 1], [1, 1, 2, 3, 2, 1], [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0]]⟩,
   ⟨1, 0, [0, 1, 0, 0, 0, 0], [0, 1, 1, 2, 2, 1], [1, 1, 1, 2, 2, 1], [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0]]⟩,
   ⟨1, 0, [0, 1, 0, 0, 0, 0], [0, 1, 1, 2, 2, 1], [1, 1, 2, 2, 2, 1], [[0, 0, 0, 1, 0, 0]]⟩,
   ⟨1, 0, [0, 1, 0, 0, 0, 0], [0, 1, 1, 2, 2, 1], [1, 1, 2, 3, 2, 1], [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0]]⟩,
   ⟨1, 0, [0, 1, 0, 1, 0, 0], [0, 1, 1, 2, 2, 1], [1, 1, 1, 2, 2, 1], [[0, 0, 1, 0, 0, 0]]⟩,
   ⟨1, 0, [0, 1, 0, 1, 0, 0], [0, 1, 1, 2, 2, 1], [1, 1, 2, 2, 2, 1], [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0]]⟩,
   ⟨1, 0, [0, 1, 0, 1, 0, 0], [0, 1, 1, 2, 2, 1], [1, 1, 2, 3, 2, 1], [[0, 0, 0, 1, 0, 0]]⟩,
   ⟨1, 2, [0, 1, 1, 1, 0, 0], [1, 1, 1, 2, 2, 1], [1, 1, 2, 2, 2, 1], []⟩,
   ⟨1, 2, [0, 1, 1, 1, 0, 0], [1, 1, 1, 2, 2, 1], [1, 1, 2, 3, 2, 1], []⟩,
   ⟨1, 4, [0, 1, 0, 1, 1, 0], [1, 1, 2, 2, 1, 1], [1, 1, 2, 2, 2, 1], []⟩,
   ⟨1, 4, [0, 1, 0, 1, 1, 0], [1, 1, 2, 2, 1, 1], [1, 1, 2, 3, 2, 1], []⟩,
   ⟨1, 5, [0, 1, 0, 0, 0, 0], [1, 1, 1, 2, 1, 0], [1, 1, 1, 2, 1, 1], [[0, 0, 0, 1, 0, 0], [1, 0, 0, 0, 0, 0]]⟩,
   ⟨1, 5, [0, 1, 0, 0, 0, 0], [1, 1, 1, 2, 1, 0], [1, 1, 1, 2, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0]]⟩,
   ⟨1, 5, [0, 1, 0, 0, 0, 0], [1, 1, 1, 2, 1, 0], [1, 1, 2, 2, 1, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [1, 0, 0, 0, 0, 0]]⟩,
   ⟨1, 5, [0, 1, 0, 0, 0, 0], [1, 1, 1, 2, 1, 0], [1, 1, 2, 2, 2, 1], [[0, 0, 0, 1, 0, 0]]⟩,
   ⟨1, 5, [0, 1, 0, 0, 0, 0], [1, 1, 1, 2, 1, 0], [1, 1, 2, 3, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [1, 0, 0, 0, 0, 0]]⟩,
   ⟨1, 5, [0, 1, 0, 0, 0, 0], [1, 1, 2, 2, 1, 0], [1, 1, 2, 2, 1, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0]]⟩,
   ⟨1, 5, [0, 1, 0, 0, 0, 0], [1, 1, 2, 2, 1, 0], [1, 1, 2, 2, 2, 1], [[0, 0, 0, 1, 0, 0]]⟩,
   ⟨1, 5, [0, 1, 0, 0, 0, 0], [1, 1, 2, 2, 1, 0], [1, 1, 2, 3, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0]]⟩,
   ⟨1, 5, [0, 1, 0, 1, 0, 0], [1, 1, 2, 2, 1, 0], [1, 1, 2, 2, 1, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [1, 0, 0, 0, 0, 0]]⟩,
   ⟨1, 5, [0, 1, 0, 1, 0, 0], [1, 1, 2, 2, 1, 0], [1, 1, 2, 2, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [1, 0, 0, 0, 0, 0]]⟩,
   ⟨1, 5, [0, 1, 0, 1, 0, 0], [1, 1, 2, 2, 1, 0], [1, 1, 2, 3, 2, 1], [[0, 0, 0, 1, 0, 0]]⟩,
   ⟨2, 0, [0, 0, 1, 0, 0, 0], [0, 1, 1, 2, 1, 1], [1, 1, 1, 2, 1, 1], [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0]]⟩,
   ⟨2, 0, [0, 0, 1, 0, 0, 0], [0, 1, 1, 2, 1, 1], [1, 1, 1, 2, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0]]⟩,
   ⟨2, 0, [0, 0, 1, 0, 0, 0], [0, 1, 1, 2, 2, 1], [1, 1, 1, 2, 2, 1], [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0]]⟩,
   ⟨2, 0, [0, 0, 1, 1, 0, 0], [0, 1, 1, 2, 2, 1], [1, 1, 1, 2, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0]]⟩,
   ⟨2, 5, [0, 0, 1, 0, 0, 0], [1, 1, 1, 2, 1, 0], [1, 1, 1, 2, 1, 1], [[0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]]⟩,
   ⟨2, 5, [0, 0, 1, 0, 0, 0], [1, 1, 1, 2, 1, 0], [1, 1, 1, 2, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]]⟩,
   ⟨4, 0, [0, 0, 0, 0, 1, 0], [0, 1, 1, 2, 1, 1], [1, 1, 1, 2, 1, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0]]⟩,
   ⟨4, 0, [0, 0, 0, 0, 1, 0], [0, 1, 1, 2, 1, 1], [1, 1, 2, 2, 1, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0]]⟩,
   ⟨4, 5, [0, 0, 0, 0, 1, 0], [1, 1, 1, 2, 1, 0], [1, 1, 1, 2, 1, 1], [[0, 0, 1, 0, 0, 0], [1, 0, 0, 0, 0, 0]]⟩,
   ⟨4, 5, [0, 0, 0, 0, 1, 0], [1, 1, 1, 2, 1, 0], [1, 1, 2, 2, 1, 1], [[0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]]⟩,
   ⟨4, 5, [0, 0, 0, 0, 1, 0], [1, 1, 2, 2, 1, 0], [1, 1, 2, 2, 1, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0]]⟩,
   ⟨4, 5, [0, 0, 0, 1, 1, 0], [1, 1, 2, 2, 1, 0], [1, 1, 2, 2, 1, 1], [[0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]]⟩,
   ⟨5, 0, [0, 0, 0, 0, 0, 1], [0, 1, 1, 2, 1, 1], [1, 1, 1, 2, 1, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0]]⟩,
   ⟨5, 0, [0, 0, 0, 0, 0, 1], [0, 1, 1, 2, 1, 1], [1, 1, 1, 2, 2, 1], [[0, 0, 1, 0, 0, 0]]⟩,
   ⟨5, 0, [0, 0, 0, 0, 0, 1], [0, 1, 1, 2, 1, 1], [1, 1, 2, 2, 1, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0]]⟩,
   ⟨5, 0, [0, 0, 0, 0, 0, 1], [0, 1, 1, 2, 1, 1], [1, 1, 2, 2, 2, 1], [[0, 0, 1, 0, 0, 0]]⟩,
   ⟨5, 0, [0, 0, 0, 0, 0, 1], [0, 1, 1, 2, 1, 1], [1, 1, 2, 3, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0]]⟩,
   ⟨5, 0, [0, 0, 0, 0, 0, 1], [0, 1, 1, 2, 1, 1], [1, 2, 2, 3, 2, 1], [[0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0]]⟩,
   ⟨5, 0, [0, 0, 0, 0, 0, 1], [0, 1, 1, 2, 2, 1], [1, 1, 1, 2, 2, 1], [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0]]⟩,
   ⟨5, 0, [0, 0, 0, 0, 0, 1], [0, 1, 1, 2, 2, 1], [1, 1, 2, 2, 2, 1], [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0]]⟩,
   ⟨5, 0, [0, 0, 0, 0, 0, 1], [0, 1, 1, 2, 2, 1], [1, 1, 2, 3, 2, 1], [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0]]⟩,
   ⟨5, 0, [0, 0, 0, 0, 0, 1], [0, 1, 1, 2, 2, 1], [1, 2, 2, 3, 2, 1], [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0]]⟩,
   ⟨5, 0, [0, 0, 0, 0, 1, 1], [0, 1, 1, 2, 2, 1], [1, 1, 1, 2, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0]]⟩,
   ⟨5, 0, [0, 0, 0, 0, 1, 1], [0, 1, 1, 2, 2, 1], [1, 1, 2, 2, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0]]⟩,
   ⟨5, 0, [0, 0, 0, 0, 1, 1], [0, 1, 1, 2, 2, 1], [1, 1, 2, 3, 2, 1], [[0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0]]⟩,
   ⟨5, 0, [0, 0, 0, 0, 1, 1], [0, 1, 1, 2, 2, 1], [1, 2, 2, 3, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0]]⟩,
   ⟨5, 1, [0, 1, 0, 1, 1, 1], [1, 1, 2, 2, 2, 1], [1, 2, 2, 3, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [1, 0, 0, 0, 0, 0]]⟩,
   ⟨5, 1, [0, 1, 0, 1, 1, 1], [1, 1, 2, 3, 2, 1], [1, 2, 2, 3, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0]]⟩,
   ⟨5, 1, [0, 1, 1, 1, 1, 1], [1, 1, 2, 3, 2, 1], [1, 2, 2, 3, 2, 1], [[0, 0, 1, 0, 0, 0], [1, 0, 0, 0, 0, 0]]⟩,
   ⟨5, 4, [0, 0, 0, 0, 1, 1], [1, 1, 1, 2, 1, 1], [1, 1, 1, 2, 2, 1], [[0, 0, 1, 0, 0, 0], [1, 0, 0, 0, 0, 0]]⟩,
   ⟨5, 4, [0, 0, 0, 0, 1, 1], [1, 1, 1, 2, 1, 1], [1, 1, 2, 2, 2, 1], [[1, 0, 0, 0, 0, 0]]⟩,
   ⟨5, 4, [0, 0, 0, 0, 1, 1], [1, 1, 1, 2, 1, 1], [1, 1, 2, 3, 2, 1], [[0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]]⟩,
   ⟨5, 4, [0, 0, 0, 0, 1, 1], [1, 1, 1, 2, 1, 1], [1, 2, 2, 3, 2, 1], [[0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]]⟩,
   ⟨5, 4, [0, 0, 0, 0, 1, 1], [1, 1, 2, 2, 1, 1], [1, 1, 2, 2, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0]]⟩,
   ⟨5, 4, [0, 0, 0, 0, 1, 1], [1, 1, 2, 2, 1, 1], [1, 1, 2, 3, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0]]⟩,
   ⟨5, 4, [0, 0, 0, 0, 1, 1], [1, 1, 2, 2, 1, 1], [1, 2, 2, 3, 2, 1], [[0, 0, 0, 1, 0, 0]]⟩,
   ⟨5, 4, [0, 0, 0, 1, 1, 1], [1, 1, 2, 2, 1, 1], [1, 1, 2, 2, 2, 1], [[0, 1, 0, 0, 0, 0]]⟩,
   ⟨5, 4, [0, 0, 0, 1, 1, 1], [1, 1, 2, 2, 1, 1], [1, 1, 2, 3, 2, 1], [[0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]]⟩,
   ⟨5, 4, [0, 0, 0, 1, 1, 1], [1, 1, 2, 2, 1, 1], [1, 2, 2, 3, 2, 1], [[0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]]⟩]

/-- The cases without a simple root with a large value. -/
def cfgsE6' : List (Cfg 6) :=
  []

/-- The entries of `l` are at most the entries of `m`. -/
def leV : List ℕ → List ℕ → Bool
  | a :: l, b :: m => Nat.ble a b && leV l m
  | _, _ => true

theorem leV_of_le : ∀ {l m : List ℕ}, l.length = m.length → (∀ s < l.length, l.getD s 0 ≤ m.getD s 0) → leV l m = true
  | [], _, _, _ => by rw [leV]; simp
  | a :: l, b :: m, h, h1 => by
    rw [leV, Bool.and_eq_true]
    exact ⟨Nat.ble_eq ▸ h1 0 (Nat.succ_pos _), leV_of_le (Nat.succ.inj h) fun s hs => h1 (s + 1) (Nat.succ_lt_succ hs)⟩

/-- The function `steps` for vectors in a list `Q`. -/
def stepsV (Q : List (List ℕ)) (f : List ℕ → List (List ℕ) → Bool) : ℕ → List ℕ → List (List ℕ) → Bool
  | 0, l, ds => f l ds
  | s + 1, l, ds => Q.all fun m => !leV l m || decide (m = l) || stepsV Q f s m (List.zipWith (fun a b => b - a) l m :: ds)

theorem dif_eq {r : ℕ} {l m : List ℕ} (hl : l.length = r) (hm : m.length = r) : dif r l m = List.zipWith (fun a b => b - a) l m := by
  subst hl
  refine List.ext_getElem (by simp [dif, hm]) fun i h1 h2 => ?_
  have h3 : i < l.length := by simpa [dif] using h1
  simp [dif, List.getD_eq_getElem, h3, hm]

theorem steps_of_stepsV {r : ℕ} {P Q : List (List ℕ)} (hP : ∀ m ∈ P, m.length = r) {j g : Fin r} {u v : ℕ} (hQ : ∀ m ∈ P, m.getD j 0 = u → m.getD g 0 = v → m ∈ Q)
    {f f' : List ℕ → List (List ℕ) → Bool} (hf : ∀ l ds, l.length = r → l.getD j 0 = u → l.getD g 0 = v → f' l ds = true → f l ds = true) :
    ∀ (s : ℕ) (l : List ℕ) (ds : List (List ℕ)), l.length = r → l.getD j 0 = u → l.getD g 0 = v → stepsV Q f' s l ds = true → steps r P j g f s l ds = true
  | 0, l, ds, h0, h1, h2, h => hf l ds h0 h1 h2 h
  | s + 1, l, ds, h0, h1, h2, h => by
    rw [steps]
    refine List.all_eq_true.2 fun m hm => ?_
    by_cases h3 : isStep r j g l m = true
    · rw [h3, Bool.not_true, Bool.false_or]
      simp only [isStep, Bool.and_eq_true, decide_eq_true_eq] at h3
      obtain ⟨⟨h4, h5⟩, h6, h7⟩ := h3
      have h8 := List.all_eq_true.1 h m (hQ m hm (h4.trans h1) (h5.trans h2))
      rw [leV_of_le (h0.trans (hP m hm).symm) fun s hs => h6 ⟨s, h0 ▸ hs⟩, decide_eq_false h7, Bool.not_true, Bool.false_or, Bool.false_or] at h8
      rw [dif_eq h0 (hP m hm)]
      exact steps_of_stepsV hP hQ hf s m _ (hP m hm) (h4.trans h1) (h5.trans h2) h8
    · rw [Bool.not_eq_true] at h3
      rw [h3, Bool.not_false, Bool.true_or]

/-- The condition `Table.all`, with lists which contain only the vectors and the cases for `j`, `g` and `l₀`. -/
theorem all_of_stepsV {r n : ℕ} {P : List (List ℕ)} (hP : ∀ m ∈ P, m.length = r) {cfgs : List (Cfg r)} {j g : Fin r} {l₀ : List ℕ} (h₀ : l₀ ∈ P)
    (h : stepsV (P.filter fun m => Nat.beq (m.getD j 0) (l₀.getD j 0) && Nat.beq (m.getD g 0) (l₀.getD g 0))
      (fun l₁ ds => (P.filter fun m => Nat.beq (m.getD j 0) (l₀.getD j 0) && Nat.ble (l₀.getD g 0 + 1) (m.getD g 0)).all fun l₂ => !leV l₁ l₂ ||
        (cfgs.filter fun c => decide (c.j = j) && decide (c.g = g) && decide (c.l₀ = l₀)).any fun c => decide (c.l₁ = l₁) && decide (c.l₂ = l₂) && c.us.all fun u => decide (u ∈ ds))
      n l₀ [] = true) :
    steps r P j g (fun l₁ ds => P.all fun l₂ =>
      !(decide (l₂.getD j 0 = l₁.getD j 0) && decide (l₁.getD g 0 < l₂.getD g 0) && decide (∀ s : Fin r, l₁.getD s 0 ≤ l₂.getD s 0)) ||
        cfgs.any fun c => decide (c.j = j) && decide (c.g = g) && decide (c.l₀ = l₀) && decide (c.l₁ = l₁) && decide (c.l₂ = l₂) && c.us.all fun u => decide (u ∈ ds)) n l₀ [] = true := by
  refine steps_of_stepsV hP (fun m hm h1 h2 => List.mem_filter.2 ⟨hm, ?_⟩) (fun l _ h0 h1 h2 h3 => List.all_eq_true.2 fun l₂ hl₂ => ?_) n l₀ [] (hP _ h₀) rfl rfl h
  · rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq]
    exact ⟨h1, h2⟩
  by_cases h4 : l₂.getD j 0 = l.getD j 0 ∧ l.getD g 0 < l₂.getD g 0 ∧ ∀ s : Fin r, l.getD s 0 ≤ l₂.getD s 0
  · obtain ⟨h5, h6, h7⟩ := h4
    have h8 := List.all_eq_true.1 h3 l₂ (List.mem_filter.2 ⟨hl₂, by rw [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq]; exact ⟨h5.trans h1, h2 ▸ h6⟩⟩)
    rw [leV_of_le (h0.trans (hP _ hl₂).symm) fun s hs => h7 ⟨s, h0 ▸ hs⟩, Bool.not_true, Bool.false_or] at h8
    obtain ⟨c, hc, h9⟩ := List.any_eq_true.1 h8
    obtain ⟨h10, h11⟩ := List.mem_filter.1 hc
    refine Bool.or_eq_true_iff.2 (.inr (List.any_eq_true.2 ⟨c, h10, ?_⟩))
    simp only [Bool.and_eq_true] at h9 h11 ⊢
    exact ⟨⟨⟨h11, h9.1.1⟩, h9.1.2⟩, h9.2⟩
  · refine Bool.or_eq_true_iff.2 (.inl ?_)
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
    tauto

theorem steps_of_forall {r : ℕ} {P : List (List ℕ)} {j g : Fin r} {f : List ℕ → List (List ℕ) → Bool} (hf : ∀ l ds, f l ds = true) : ∀ s l ds, steps r P j g f s l ds = true
  | 0, l, ds => hf l ds
  | s + 1, _, _ => List.all_eq_true.2 fun m _ => Bool.or_eq_true_iff.2 (.inr (steps_of_forall hf s m _))

/-- There are no other chains. The steps of a chain without a large value are too long for `E₆`, because the highest root has height `11`. -/
theorem table_E6 : Table 6 7 posE6 cfgsE6 cfgsE6' where
  all j g hj l₀ h₀ h := by
    refine all_of_stepsV (by decide +kernel) h₀ ?_
    -- Check the chains for each simple root in a separate kernel computation.
    revert g l₀
    fin_cases j <;> as_aux_lemma => decide +kernel
  mov := by decide +kernel
  all' j l₀ h₀ _ := by
    have h : ∀ l ∈ posE6, ∀ m ∈ posE6, ¬ 2 * (7 - 1) + l.sum ≤ m.sum := by decide +kernel
    exact steps_of_forall (fun l₁ ds => List.all_eq_true.2 fun l₂ hl₂ => by simp [h l₀ h₀ l₂ hl₂]) _ _ _
  mov' := by decide +kernel

/-- The case `c` does not occur. -/
def BadE6 (c : Cfg 6) : Prop :=
  ∀ (i : ℕ) (x : Fin 6 → ℤ) (q : ℤ), q = (((7 : ℕ) ^ i : ℕ) : ℤ) → 0 < q → q % 2 = 1 → Sys 7 i 6 (signed posE6) c.j x → (∀ s, s ≠ c.j → 0 ≤ x s) →
    (2 * q < x c.g ∧ (∀ s : Fin 6, c.l₀.getD s 0 < c.l₁.getD s 0 → x s ≤ 2 * q) ∨ c.g = c.j ∧ ∀ s : Fin 6, c.l₀.getD s 0 < c.l₂.getD s 0 → x s ≤ 2 * q) → valN x c.l₀ = -(12 * q) → valN x c.l₁ = valN x c.l₀ + 10 * q → valN x c.l₂ = valN x c.l₁ + 14 * q →
    (∀ u ∈ c.us, valN x u = 2 * q) → False

theorem valN_E6 (x : Fin 6 → ℤ) (a b c d e f : ℕ) : valN x [a, b, c, d, e, f] = a * x 0 + b * x 1 + c * x 2 + d * x 3 + e * x 4 + f * x 5 := by
  rw [valN]; simp [Fin.sum_univ_succ]; ring

theorem val_E6 (x : Fin 6 → ℤ) (a b c d e f : ℤ) : val x [a, b, c, d, e, f] = a * x 0 + b * x 1 + c * x 2 + d * x 3 + e * x 4 + f * x 5 := by
  rw [val]; simp [Fin.sum_univ_succ]; ring

theorem sum_E6_0 {i : ℕ} {x : Fin 6 → ℤ} (S : Sys 7 i 6 (signed posE6) 0 x) : 16 * x 0 + 12 * x 1 + 20 * x 2 + 24 * x 3 + 16 * x 4 + 8 * x 5 = 0 := by
  have h := S.sum 1 one_ne_zero
  rwa [sum_map_val, show (List.ofFn fun s : Fin 6 => (((signed posE6).filter fun l => l.getD (((0 : Fin 6) : ℕ)) 0 = 1).map (·.getD s 0)).sum) = [16, 12, 20, 24, 16, 8] from by decide +kernel, val_E6] at h

theorem sum_E6_1 {i : ℕ} {x : Fin 6 → ℤ} (S : Sys 7 i 6 (signed posE6) 1 x) : 10 * x 0 + 20 * x 1 + 20 * x 2 + 30 * x 3 + 20 * x 4 + 10 * x 5 = 0 := by
  have h := S.sum 1 one_ne_zero
  rwa [sum_map_val, show (List.ofFn fun s : Fin 6 => (((signed posE6).filter fun l => l.getD (((1 : Fin 6) : ℕ)) 0 = 1).map (·.getD s 0)).sum) = [10, 20, 20, 30, 20, 10] from by decide +kernel, val_E6] at h

theorem sum_E6_2 {i : ℕ} {x : Fin 6 → ℤ} (S : Sys 7 i 6 (signed posE6) 2 x) : 10 * x 0 + 12 * x 1 + 20 * x 2 + 24 * x 3 + 16 * x 4 + 8 * x 5 = 0 := by
  have h := S.sum 1 one_ne_zero
  rwa [sum_map_val, show (List.ofFn fun s : Fin 6 => (((signed posE6).filter fun l => l.getD (((2 : Fin 6) : ℕ)) 0 = 1).map (·.getD s 0)).sum) = [10, 12, 20, 24, 16, 8] from by decide +kernel, val_E6] at h

theorem sum_E6_4 {i : ℕ} {x : Fin 6 → ℤ} (S : Sys 7 i 6 (signed posE6) 4 x) : 8 * x 0 + 12 * x 1 + 16 * x 2 + 24 * x 3 + 20 * x 4 + 10 * x 5 = 0 := by
  have h := S.sum 1 one_ne_zero
  rwa [sum_map_val, show (List.ofFn fun s : Fin 6 => (((signed posE6).filter fun l => l.getD (((4 : Fin 6) : ℕ)) 0 = 1).map (·.getD s 0)).sum) = [8, 12, 16, 24, 20, 10] from by decide +kernel, val_E6] at h

theorem sum_E6_5 {i : ℕ} {x : Fin 6 → ℤ} (S : Sys 7 i 6 (signed posE6) 5 x) : 8 * x 0 + 12 * x 1 + 16 * x 2 + 24 * x 3 + 20 * x 4 + 16 * x 5 = 0 := by
  have h := S.sum 1 one_ne_zero
  rwa [sum_map_val, show (List.ofFn fun s : Fin 6 => (((signed posE6).filter fun l => l.getD (((5 : Fin 6) : ℕ)) 0 = 1).map (·.getD s 0)).sum) = [8, 12, 16, 24, 20, 16] from by decide +kernel, val_E6] at h

/-- The values increase with the coefficients. -/
theorem val_le_E6 {x : Fin 6 → ℤ} (h : ∀ s, s ≠ 1 → 0 ≤ x s) {l m : List ℤ} (h1 : l.getD 1 0 = m.getD 1 0) (hlm : ∀ s : Fin 6, l.getD s 0 ≤ m.getD s 0) : val x l ≤ val x m := by
  rw [val, val]
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases hs : s = 1
  · rw [hs]; exact le_of_eq (congrArg (· * x 1) h1)
  · exact mul_le_mul_of_nonneg_right (hlm s) (h s hs)

/-- The next weight below the value `16 q + y`, `0 < y < 2 q`, of the highest root `[1, 0, 1, 1, 1, 1]` of the Levi subgroup of type `A₅` does not occur. -/
theorem par_E6 {i : ℕ} {x : Fin 6 → ℤ} {q y : ℤ} (hq : q = (((7 : ℕ) ^ i : ℕ) : ℤ)) (S : Sys 7 i 6 (signed posE6) 1 x) (h0 : 0 < y) (h2 : y < 2 * q)
    (htop : val x [1, 0, 1, 1, 1, 1] = 16 * q + y) (h : ∀ l ∈ signed posE6, l.getD 1 0 = 0 → l = [1, 0, 1, 1, 1, 1] ∨ val x l = 16 * q ∨ val x l ≤ 14 * q) : False := by
  have key : ∀ m s : ℕ, s < 7 ^ i → ¬ 7 ∣ m → 16 * q + y = (m * 7 ^ i + s : ℕ) → False := fun m s hs hm h3 => by
    obtain ⟨l, hl, h4, h5, -⟩ := S.below [1, 0, 1, 1, 1, 1] (by decide +kernel) m s hs hm (htop.trans h3) (by rw [htop, ← hq]; omega) fun l hl h4 n hn hn' h5 => by
      rw [htop] at h5
      rcases h l hl h4 with rfl | h6 | h6
      · rw [htop] at h5; omega
      · omega
      · omega
    rw [htop, ← hq] at h5
    rcases h l hl h4 with rfl | h6 | h6
    · rw [htop] at h5; omega
    · omega
    · omega
  by_cases h3 : y < q
  · exact key 16 y.toNat (by omega) (by norm_num) (by push_cast at hq ⊢; omega)
  · exact key 17 (y - q).toNat (by omega) (by norm_num) (by push_cast at hq ⊢; omega)

/-- The Levi subgroup of type `A₅`, with a large value at `α_1`. -/
theorem par_E6_left {i : ℕ} {x : Fin 6 → ℤ} {q : ℤ} (hq : q = (((7 : ℕ) ^ i : ℕ) : ℤ)) (hq0 : 0 < q) (S : Sys 7 i 6 (signed posE6) 1 x)
    (h : x 1 = -(12 * q) ∧ x 3 = 2 * q ∧ x 4 = 2 * q ∧ x 2 = 2 * q - x 5 ∧ x 0 = 10 * q + x 5) (h2 : 0 ≤ x 2) (h5 : 0 ≤ x 5) : False := by
  obtain ⟨e1, e3, e4, e2, e0⟩ := h
  have hx0 : ∀ s, s ≠ 1 → 0 ≤ x s := fun s hs => by fin_cases s <;> first | exact absurd rfl hs | (simp; omega)
  rcases h5.eq_or_lt with h6 | h6
  · have hx : x = fun s => (![10, -12, 2, 2, 2, 0] : Fin 6 → ℤ) s * ((7 ^ i : ℕ) : ℤ) := by
      rw [← hq]; funext s; fin_cases s <;> simp <;> omega
    rw [hx] at S
    exact S.not_tr (by norm_num) 1 0 0 (by decide +kernel)
  rcases h2.eq_or_lt with h7 | h7
  · have hx : x = fun s => (![12, -12, 0, 2, 2, 2] : Fin 6 → ℤ) s * ((7 ^ i : ℕ) : ℤ) := by
      rw [← hq]; funext s; fin_cases s <;> simp <;> omega
    rw [hx] at S
    exact S.not_tr (by norm_num) 1 0 0 (by decide +kernel)
  refine par_E6 (y := x 5) hq S h6 (by omega) (by rw [val_E6]; omega) fun l hl h8 => ?_
  have h9 : ∀ l ∈ signed posE6, l.getD 1 0 = 0 → l = [1, 0, 1, 1, 1, 1] ∨ l = [1, 0, 1, 1, 1, 0] ∨ (∀ s : Fin 6, l.getD s 0 ≤ ([0, 0, 1, 1, 1, 1] : List ℤ).getD s 0) ∨
      ∀ s : Fin 6, l.getD s 0 ≤ ([1, 0, 1, 1, 0, 0] : List ℤ).getD s 0 := by decide +kernel
  rcases h9 l hl h8 with h9 | rfl | h9 | h9
  · exact .inl h9
  · exact .inr (.inl (by rw [val_E6]; omega))
  · exact .inr (.inr ((val_le_E6 hx0 h8 h9).trans (by rw [val_E6]; omega)))
  · exact .inr (.inr ((val_le_E6 hx0 h8 h9).trans (by rw [val_E6]; omega)))

/-- The Levi subgroup of type `A₅`, with a large value at `α_6`. -/
theorem par_E6_right {i : ℕ} {x : Fin 6 → ℤ} {q : ℤ} (hq : q = (((7 : ℕ) ^ i : ℕ) : ℤ)) (hq0 : 0 < q) (S : Sys 7 i 6 (signed posE6) 1 x)
    (h : x 1 = -(12 * q) ∧ x 2 = 2 * q ∧ x 3 = 2 * q ∧ x 4 = 2 * q - x 0 ∧ x 5 = 10 * q + x 0) (h2 : 0 ≤ x 0) (h5 : 0 ≤ x 4) : False := by
  obtain ⟨e1, e3, e4, e2, e0⟩ := h
  have hx0 : ∀ s, s ≠ 1 → 0 ≤ x s := fun s hs => by fin_cases s <;> first | exact absurd rfl hs | (simp; omega)
  rcases h2.eq_or_lt with h6 | h6
  · have hx : x = fun s => (![0, -12, 2, 2, 2, 10] : Fin 6 → ℤ) s * ((7 ^ i : ℕ) : ℤ) := by
      rw [← hq]; funext s; fin_cases s <;> simp <;> omega
    rw [hx] at S
    exact S.not_tr (by norm_num) 1 5 0 (by decide +kernel)
  rcases h5.eq_or_lt with h7 | h7
  · have hx : x = fun s => (![2, -12, 2, 2, 0, 12] : Fin 6 → ℤ) s * ((7 ^ i : ℕ) : ℤ) := by
      rw [← hq]; funext s; fin_cases s <;> simp <;> omega
    rw [hx] at S
    exact S.not_tr (by norm_num) 1 5 0 (by decide +kernel)
  refine par_E6 (y := x 0) hq S h6 (by omega) (by rw [val_E6]; omega) fun l hl h8 => ?_
  have h9 : ∀ l ∈ signed posE6, l.getD 1 0 = 0 → l = [1, 0, 1, 1, 1, 1] ∨ l = [0, 0, 1, 1, 1, 1] ∨ (∀ s : Fin 6, l.getD s 0 ≤ ([1, 0, 1, 1, 1, 0] : List ℤ).getD s 0) ∨
      ∀ s : Fin 6, l.getD s 0 ≤ ([0, 0, 0, 1, 1, 1] : List ℤ).getD s 0 := by decide +kernel
  rcases h9 l hl h8 with h9 | rfl | h9 | h9
  · exact .inl h9
  · exact .inr (.inl (by rw [val_E6]; omega))
  · exact .inr (.inr ((val_le_E6 hx0 h8 h9).trans (by rw [val_E6]; omega)))
  · exact .inr (.inr ((val_le_E6 hx0 h8 h9).trans (by rw [val_E6]; omega)))

theorem bad_E6_0 : BadE6 ⟨0, 1, [1, 1, 1, 1, 0, 0], [1, 1, 2, 2, 2, 1], [1, 2, 2, 3, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have m5 := h3 5 (by decide)
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  have u1 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 h2
  omega

theorem bad_E6_1 : BadE6 ⟨0, 1, [1, 1, 1, 1, 0, 0], [1, 1, 2, 3, 2, 1], [1, 2, 2, 3, 2, 1], [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have m5 := h3 5 (by decide)
  have u0 := h7 [0, 0, 0, 0, 1, 0] (by decide)
  have u1 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 h2
  omega

theorem bad_E6_2 : BadE6 ⟨0, 1, [1, 1, 1, 1, 1, 0], [1, 1, 2, 3, 2, 1], [1, 2, 2, 3, 2, 1], [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have m5 := h3 5 (by decide)
  have u0 := h7 [0, 0, 0, 0, 1, 0] (by decide)
  have u1 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  have u2 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 u2 h2
  omega

theorem bad_E6_3 : BadE6 ⟨0, 2, [1, 0, 1, 0, 0, 0], [1, 1, 1, 2, 1, 1], [1, 1, 2, 2, 1, 1], [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m1 := h3 1 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have m5 := h3 5 (by decide)
  have u0 := h7 [0, 0, 0, 0, 1, 0] (by decide)
  have u1 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  have u2 := h7 [0, 1, 0, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 u2 h2
  omega

theorem bad_E6_4 : BadE6 ⟨0, 2, [1, 0, 1, 0, 0, 0], [1, 1, 1, 2, 1, 1], [1, 1, 2, 2, 2, 1], [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m1 := h3 1 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have m5 := h3 5 (by decide)
  have u0 := h7 [0, 0, 0, 0, 1, 0] (by decide)
  have u1 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  have u2 := h7 [0, 1, 0, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 u2 h2
  omega

theorem bad_E6_5 : BadE6 ⟨0, 2, [1, 0, 1, 0, 0, 0], [1, 1, 1, 2, 1, 1], [1, 1, 2, 3, 2, 1], [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m1 := h3 1 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have m5 := h3 5 (by decide)
  have u0 := h7 [0, 0, 0, 0, 1, 0] (by decide)
  have u1 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  have u2 := h7 [0, 1, 0, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 u2 h2
  omega

theorem bad_E6_6 : BadE6 ⟨0, 2, [1, 0, 1, 0, 0, 0], [1, 1, 1, 2, 1, 1], [1, 2, 2, 3, 2, 1], [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m1 := h3 1 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have m5 := h3 5 (by decide)
  have u0 := h7 [0, 0, 0, 0, 1, 0] (by decide)
  have u1 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 h2
  omega

theorem bad_E6_7 : BadE6 ⟨0, 2, [1, 0, 1, 0, 0, 0], [1, 1, 1, 2, 2, 1], [1, 1, 2, 2, 2, 1], [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m1 := h3 1 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have m5 := h3 5 (by decide)
  have u0 := h7 [0, 0, 0, 0, 1, 0] (by decide)
  have u1 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 h2
  omega

theorem bad_E6_8 : BadE6 ⟨0, 2, [1, 0, 1, 0, 0, 0], [1, 1, 1, 2, 2, 1], [1, 1, 2, 3, 2, 1], [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m1 := h3 1 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have m5 := h3 5 (by decide)
  have u0 := h7 [0, 0, 0, 0, 1, 0] (by decide)
  have u1 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 h2
  omega

theorem bad_E6_9 : BadE6 ⟨0, 2, [1, 0, 1, 0, 0, 0], [1, 1, 1, 2, 2, 1], [1, 2, 2, 3, 2, 1], [[0, 0, 0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m1 := h3 1 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have m5 := h3 5 (by decide)
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 h2
  omega

theorem bad_E6_10 : BadE6 ⟨0, 2, [1, 0, 1, 1, 0, 0], [1, 1, 1, 2, 2, 1], [1, 1, 2, 2, 2, 1], [[0, 1, 0, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m1 := h3 1 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have m5 := h3 5 (by decide)
  have u0 := h7 [0, 1, 0, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 h2
  omega

theorem bad_E6_11 : BadE6 ⟨0, 2, [1, 0, 1, 1, 0, 0], [1, 1, 1, 2, 2, 1], [1, 1, 2, 3, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m1 := h3 1 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have m5 := h3 5 (by decide)
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  have u1 := h7 [0, 1, 0, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 h2
  omega

theorem bad_E6_12 : BadE6 ⟨0, 2, [1, 0, 1, 1, 0, 0], [1, 1, 1, 2, 2, 1], [1, 2, 2, 3, 2, 1], [[0, 0, 0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m1 := h3 1 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have m5 := h3 5 (by decide)
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 h2
  omega

theorem bad_E6_13 : BadE6 ⟨0, 5, [1, 0, 0, 0, 0, 0], [1, 1, 1, 2, 1, 0], [1, 1, 1, 2, 1, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  have u1 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  have u2 := h7 [0, 1, 0, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 u2 h2
  omega

theorem bad_E6_14 : BadE6 ⟨0, 5, [1, 0, 0, 0, 0, 0], [1, 1, 1, 2, 1, 0], [1, 1, 1, 2, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  have u1 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  have u2 := h7 [0, 1, 0, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 u2 h2
  omega

theorem bad_E6_15 : BadE6 ⟨0, 5, [1, 0, 0, 0, 0, 0], [1, 1, 1, 2, 1, 0], [1, 1, 2, 2, 1, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  have u1 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  have u2 := h7 [0, 1, 0, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 u2 h2
  omega

theorem bad_E6_16 : BadE6 ⟨0, 5, [1, 0, 0, 0, 0, 0], [1, 1, 1, 2, 1, 0], [1, 1, 2, 2, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  have u1 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  have u2 := h7 [0, 1, 0, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 u2 h2
  omega

theorem bad_E6_17 : BadE6 ⟨0, 5, [1, 0, 0, 0, 0, 0], [1, 1, 1, 2, 1, 0], [1, 1, 2, 3, 2, 1], [[0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have u0 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  have u1 := h7 [0, 1, 0, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 h2
  omega

theorem bad_E6_18 : BadE6 ⟨0, 5, [1, 0, 0, 0, 0, 0], [1, 1, 1, 2, 1, 0], [1, 2, 2, 3, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  have u1 := h7 [0, 1, 0, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 h2
  have hx : x = fun s => (![-12, 2, 2, 2, 2, 6] : Fin 6 → ℤ) s * ((7 ^ i : ℕ) : ℤ) := by
    rw [← hq]; funext s; fin_cases s <;> simp <;> omega
  rw [hx] at S
  exact S.not_tr (by norm_num) 1 5 0 (by decide +kernel)

theorem bad_E6_19 : BadE6 ⟨0, 5, [1, 0, 0, 0, 0, 0], [1, 1, 2, 2, 1, 0], [1, 1, 2, 2, 1, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  have u1 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 h2
  omega

theorem bad_E6_20 : BadE6 ⟨0, 5, [1, 0, 0, 0, 0, 0], [1, 1, 2, 2, 1, 0], [1, 1, 2, 2, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  have u1 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 h2
  omega

theorem bad_E6_21 : BadE6 ⟨0, 5, [1, 0, 0, 0, 0, 0], [1, 1, 2, 2, 1, 0], [1, 1, 2, 3, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  have u1 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 h2
  omega

theorem bad_E6_22 : BadE6 ⟨0, 5, [1, 0, 0, 0, 0, 0], [1, 1, 2, 2, 1, 0], [1, 2, 2, 3, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  have u1 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 h2
  have hx : x = fun s => (![-12, 2, 2, 2, 0, 10] : Fin 6 → ℤ) s * ((7 ^ i : ℕ) : ℤ) := by
    rw [← hq]; funext s; fin_cases s <;> simp <;> omega
  rw [hx] at S
  exact S.not_two (by norm_num) [0, 1, 1, 2, 1, 1] [0, 1, 1, 2, 2, 1] (by decide +kernel)

theorem bad_E6_23 : BadE6 ⟨0, 5, [1, 0, 1, 0, 0, 0], [1, 1, 2, 2, 1, 0], [1, 1, 2, 2, 1, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  have u1 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  have u2 := h7 [0, 1, 0, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 u2 h2
  omega

theorem bad_E6_24 : BadE6 ⟨0, 5, [1, 0, 1, 0, 0, 0], [1, 1, 2, 2, 1, 0], [1, 1, 2, 2, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  have u1 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  have u2 := h7 [0, 1, 0, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 u2 h2
  omega

theorem bad_E6_25 : BadE6 ⟨0, 5, [1, 0, 1, 0, 0, 0], [1, 1, 2, 2, 1, 0], [1, 1, 2, 3, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  have u1 := h7 [0, 1, 0, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 h2
  have hx : x = fun s => (![-14, 2, 2, 2, 2, 10] : Fin 6 → ℤ) s * ((7 ^ i : ℕ) : ℤ) := by
    rw [← hq]; funext s; fin_cases s <;> simp <;> omega
  rw [hx] at S
  exact S.not_tr (by norm_num) 1 5 0 (by decide +kernel)

theorem bad_E6_26 : BadE6 ⟨0, 5, [1, 0, 1, 0, 0, 0], [1, 1, 2, 2, 1, 0], [1, 2, 2, 3, 2, 1], [[0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_0 S
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have u0 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  have u1 := h7 [0, 1, 0, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 h2
  omega

theorem bad_E6_27 : BadE6 ⟨1, 0, [0, 1, 0, 0, 0, 0], [0, 1, 1, 2, 1, 1], [1, 1, 1, 2, 1, 1], [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_1 S
  have p0 := h1 0 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have m5 := h3 5 (by decide)
  have u0 := h7 [0, 0, 0, 0, 1, 0] (by decide)
  have u1 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  have u2 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 u2 h2
  omega

theorem bad_E6_28 : BadE6 ⟨1, 0, [0, 1, 0, 0, 0, 0], [0, 1, 1, 2, 1, 1], [1, 1, 1, 2, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_1 S
  have p0 := h1 0 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have m5 := h3 5 (by decide)
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  have u1 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 h2
  omega

theorem bad_E6_29 : BadE6 ⟨1, 0, [0, 1, 0, 0, 0, 0], [0, 1, 1, 2, 1, 1], [1, 1, 2, 2, 1, 1], [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_1 S
  have p0 := h1 0 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have m5 := h3 5 (by decide)
  have u0 := h7 [0, 0, 0, 0, 1, 0] (by decide)
  have u1 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 h2
  omega

theorem bad_E6_30 : BadE6 ⟨1, 0, [0, 1, 0, 0, 0, 0], [0, 1, 1, 2, 1, 1], [1, 1, 2, 2, 2, 1], [[0, 0, 0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_1 S
  have p0 := h1 0 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have m5 := h3 5 (by decide)
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 h2
  omega

theorem bad_E6_31 : BadE6 ⟨1, 0, [0, 1, 0, 0, 0, 0], [0, 1, 1, 2, 1, 1], [1, 1, 2, 3, 2, 1], [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_1 S
  have p0 := h1 0 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have m5 := h3 5 (by decide)
  have u0 := h7 [0, 0, 0, 0, 1, 0] (by decide)
  have u1 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  have u2 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 u2 h2
  have hx : x = fun s => (![8, -12, 2, 2, 2, 2] : Fin 6 → ℤ) s * ((7 ^ i : ℕ) : ℤ) := by
    rw [← hq]; funext s; fin_cases s <;> simp <;> omega
  rw [hx] at S
  exact S.not_tr (by norm_num) 1 0 0 (by decide +kernel)

theorem bad_E6_32 : BadE6 ⟨1, 0, [0, 1, 0, 0, 0, 0], [0, 1, 1, 2, 2, 1], [1, 1, 1, 2, 2, 1], [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_1 S
  have p0 := h1 0 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have m5 := h3 5 (by decide)
  have u0 := h7 [0, 0, 0, 0, 1, 0] (by decide)
  have u1 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 h2
  omega

theorem bad_E6_33 : BadE6 ⟨1, 0, [0, 1, 0, 0, 0, 0], [0, 1, 1, 2, 2, 1], [1, 1, 2, 2, 2, 1], [[0, 0, 0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_1 S
  have p0 := h1 0 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have m5 := h3 5 (by decide)
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 h2
  omega

theorem bad_E6_34 : BadE6 ⟨1, 0, [0, 1, 0, 0, 0, 0], [0, 1, 1, 2, 2, 1], [1, 1, 2, 3, 2, 1], [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_1 S
  have u0 := h7 [0, 0, 0, 0, 1, 0] (by decide)
  have u1 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1
  exact par_E6_left hq hq0 S (by omega) (h1 _ (by decide)) (h1 _ (by decide))

theorem bad_E6_35 : BadE6 ⟨1, 0, [0, 1, 0, 1, 0, 0], [0, 1, 1, 2, 2, 1], [1, 1, 1, 2, 2, 1], [[0, 0, 1, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_1 S
  have p0 := h1 0 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have m5 := h3 5 (by decide)
  have u0 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 h2
  omega

theorem bad_E6_36 : BadE6 ⟨1, 0, [0, 1, 0, 1, 0, 0], [0, 1, 1, 2, 2, 1], [1, 1, 2, 2, 2, 1], [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_1 S
  have p0 := h1 0 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have m5 := h3 5 (by decide)
  have u0 := h7 [0, 0, 0, 0, 1, 0] (by decide)
  have u1 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  have u2 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 u2 h2
  have hx : x = fun s => (![12, -14, 2, 2, 2, 2] : Fin 6 → ℤ) s * ((7 ^ i : ℕ) : ℤ) := by
    rw [← hq]; funext s; fin_cases s <;> simp <;> omega
  rw [hx] at S
  exact S.not_tr (by norm_num) 1 0 0 (by decide +kernel)

theorem bad_E6_37 : BadE6 ⟨1, 0, [0, 1, 0, 1, 0, 0], [0, 1, 1, 2, 2, 1], [1, 1, 2, 3, 2, 1], [[0, 0, 0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_1 S
  have p0 := h1 0 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have m5 := h3 5 (by decide)
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 h2
  omega

theorem bad_E6_38 : BadE6 ⟨1, 2, [0, 1, 1, 1, 0, 0], [1, 1, 1, 2, 2, 1], [1, 1, 2, 2, 2, 1], []⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_1 S
  have p0 := h1 0 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m0 := h3 0 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have m5 := h3 5 (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 h2
  omega

theorem bad_E6_39 : BadE6 ⟨1, 2, [0, 1, 1, 1, 0, 0], [1, 1, 1, 2, 2, 1], [1, 1, 2, 3, 2, 1], []⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_1 S
  have p0 := h1 0 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m0 := h3 0 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have m5 := h3 5 (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 h2
  omega

theorem bad_E6_40 : BadE6 ⟨1, 4, [0, 1, 0, 1, 1, 0], [1, 1, 2, 2, 1, 1], [1, 1, 2, 2, 2, 1], []⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_1 S
  have p0 := h1 0 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m0 := h3 0 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m5 := h3 5 (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 h2
  omega

theorem bad_E6_41 : BadE6 ⟨1, 4, [0, 1, 0, 1, 1, 0], [1, 1, 2, 2, 1, 1], [1, 1, 2, 3, 2, 1], []⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_1 S
  have p0 := h1 0 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m0 := h3 0 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m5 := h3 5 (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 h2
  omega

theorem bad_E6_42 : BadE6 ⟨1, 5, [0, 1, 0, 0, 0, 0], [1, 1, 1, 2, 1, 0], [1, 1, 1, 2, 1, 1], [[0, 0, 0, 1, 0, 0], [1, 0, 0, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_1 S
  have p0 := h1 0 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m0 := h3 0 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  have u1 := h7 [1, 0, 0, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 h2
  omega

theorem bad_E6_43 : BadE6 ⟨1, 5, [0, 1, 0, 0, 0, 0], [1, 1, 1, 2, 1, 0], [1, 1, 1, 2, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_1 S
  have p0 := h1 0 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m0 := h3 0 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  have u1 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 h2
  omega

theorem bad_E6_44 : BadE6 ⟨1, 5, [0, 1, 0, 0, 0, 0], [1, 1, 1, 2, 1, 0], [1, 1, 2, 2, 1, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [1, 0, 0, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_1 S
  have p0 := h1 0 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m0 := h3 0 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  have u1 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  have u2 := h7 [1, 0, 0, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 u2 h2
  omega

theorem bad_E6_45 : BadE6 ⟨1, 5, [0, 1, 0, 0, 0, 0], [1, 1, 1, 2, 1, 0], [1, 1, 2, 2, 2, 1], [[0, 0, 0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_1 S
  have p0 := h1 0 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m0 := h3 0 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 h2
  omega

theorem bad_E6_46 : BadE6 ⟨1, 5, [0, 1, 0, 0, 0, 0], [1, 1, 1, 2, 1, 0], [1, 1, 2, 3, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [1, 0, 0, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_1 S
  have p0 := h1 0 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m0 := h3 0 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  have u1 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  have u2 := h7 [1, 0, 0, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 u2 h2
  have hx : x = fun s => (![2, -12, 2, 2, 2, 8] : Fin 6 → ℤ) s * ((7 ^ i : ℕ) : ℤ) := by
    rw [← hq]; funext s; fin_cases s <;> simp <;> omega
  rw [hx] at S
  exact S.not_tr (by norm_num) 1 5 0 (by decide +kernel)

theorem bad_E6_47 : BadE6 ⟨1, 5, [0, 1, 0, 0, 0, 0], [1, 1, 2, 2, 1, 0], [1, 1, 2, 2, 1, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_1 S
  have p0 := h1 0 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m0 := h3 0 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  have u1 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 h2
  omega

theorem bad_E6_48 : BadE6 ⟨1, 5, [0, 1, 0, 0, 0, 0], [1, 1, 2, 2, 1, 0], [1, 1, 2, 2, 2, 1], [[0, 0, 0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_1 S
  have p0 := h1 0 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m0 := h3 0 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 h2
  omega

theorem bad_E6_49 : BadE6 ⟨1, 5, [0, 1, 0, 0, 0, 0], [1, 1, 2, 2, 1, 0], [1, 1, 2, 3, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_1 S
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  have u1 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1
  exact par_E6_right hq hq0 S (by omega) (h1 _ (by decide)) (h1 _ (by decide))

theorem bad_E6_50 : BadE6 ⟨1, 5, [0, 1, 0, 1, 0, 0], [1, 1, 2, 2, 1, 0], [1, 1, 2, 2, 1, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [1, 0, 0, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_1 S
  have p0 := h1 0 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m0 := h3 0 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  have u1 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  have u2 := h7 [1, 0, 0, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 u2 h2
  omega

theorem bad_E6_51 : BadE6 ⟨1, 5, [0, 1, 0, 1, 0, 0], [1, 1, 2, 2, 1, 0], [1, 1, 2, 2, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [1, 0, 0, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_1 S
  have p0 := h1 0 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m0 := h3 0 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  have u1 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  have u2 := h7 [1, 0, 0, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 u2 h2
  have hx : x = fun s => (![2, -14, 2, 2, 2, 12] : Fin 6 → ℤ) s * ((7 ^ i : ℕ) : ℤ) := by
    rw [← hq]; funext s; fin_cases s <;> simp <;> omega
  rw [hx] at S
  exact S.not_tr (by norm_num) 1 5 0 (by decide +kernel)

theorem bad_E6_52 : BadE6 ⟨1, 5, [0, 1, 0, 1, 0, 0], [1, 1, 2, 2, 1, 0], [1, 1, 2, 3, 2, 1], [[0, 0, 0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_1 S
  have p0 := h1 0 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m0 := h3 0 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 h2
  omega

theorem bad_E6_53 : BadE6 ⟨2, 0, [0, 0, 1, 0, 0, 0], [0, 1, 1, 2, 1, 1], [1, 1, 1, 2, 1, 1], [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_2 S
  have p0 := h1 0 (by decide)
  have p1 := h1 1 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m1 := h3 1 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have m5 := h3 5 (by decide)
  have u0 := h7 [0, 0, 0, 0, 1, 0] (by decide)
  have u1 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  have u2 := h7 [0, 1, 0, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 u2 h2
  omega

theorem bad_E6_54 : BadE6 ⟨2, 0, [0, 0, 1, 0, 0, 0], [0, 1, 1, 2, 1, 1], [1, 1, 1, 2, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_2 S
  have p0 := h1 0 (by decide)
  have p1 := h1 1 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m1 := h3 1 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have m5 := h3 5 (by decide)
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  have u1 := h7 [0, 1, 0, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 h2
  have hx : x = fun s => (![12, 2, -12, 2, 2, 2] : Fin 6 → ℤ) s * ((7 ^ i : ℕ) : ℤ) := by
    rw [← hq]; funext s; fin_cases s <;> simp <;> omega
  rw [hx] at S
  exact S.not_tr (by norm_num) 1 0 0 (by decide +kernel)

theorem bad_E6_55 : BadE6 ⟨2, 0, [0, 0, 1, 0, 0, 0], [0, 1, 1, 2, 2, 1], [1, 1, 1, 2, 2, 1], [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_2 S
  have p0 := h1 0 (by decide)
  have p1 := h1 1 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m1 := h3 1 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have m5 := h3 5 (by decide)
  have u0 := h7 [0, 0, 0, 0, 1, 0] (by decide)
  have u1 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 h2
  have hx : x = fun s => (![14, 1, -12, 2, 2, 1] : Fin 6 → ℤ) s * ((7 ^ i : ℕ) : ℤ) := by
    rw [← hq]; funext s; fin_cases s <;> simp <;> omega
  rw [hx] at S
  exact S.not_below (by norm_num) [1, 2, 2, 3, 2, 1] (by decide +kernel)

theorem bad_E6_56 : BadE6 ⟨2, 0, [0, 0, 1, 1, 0, 0], [0, 1, 1, 2, 2, 1], [1, 1, 1, 2, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_2 S
  have p0 := h1 0 (by decide)
  have p1 := h1 1 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m1 := h3 1 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have m5 := h3 5 (by decide)
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  have u1 := h7 [0, 1, 0, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 h2
  omega

theorem bad_E6_57 : BadE6 ⟨2, 5, [0, 0, 1, 0, 0, 0], [1, 1, 1, 2, 1, 0], [1, 1, 1, 2, 1, 1], [[0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_2 S
  have p0 := h1 0 (by decide)
  have p1 := h1 1 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m0 := h3 0 (by decide)
  have m1 := h3 1 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  have u1 := h7 [0, 1, 0, 0, 0, 0] (by decide)
  have u2 := h7 [1, 0, 0, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 u2 h2
  omega

theorem bad_E6_58 : BadE6 ⟨2, 5, [0, 0, 1, 0, 0, 0], [1, 1, 1, 2, 1, 0], [1, 1, 1, 2, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_2 S
  have p0 := h1 0 (by decide)
  have p1 := h1 1 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have p5 := h1 5 (by decide)
  have m0 := h3 0 (by decide)
  have m1 := h3 1 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  have u1 := h7 [0, 1, 0, 0, 0, 0] (by decide)
  have u2 := h7 [1, 0, 0, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 u2 h2
  omega

theorem bad_E6_59 : BadE6 ⟨4, 0, [0, 0, 0, 0, 1, 0], [0, 1, 1, 2, 1, 1], [1, 1, 1, 2, 1, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_4 S
  have p0 := h1 0 (by decide)
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p5 := h1 5 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m5 := h3 5 (by decide)
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  have u1 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  have u2 := h7 [0, 1, 0, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 u2 h2
  omega

theorem bad_E6_60 : BadE6 ⟨4, 0, [0, 0, 0, 0, 1, 0], [0, 1, 1, 2, 1, 1], [1, 1, 2, 2, 1, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_4 S
  have p0 := h1 0 (by decide)
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p5 := h1 5 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m5 := h3 5 (by decide)
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  have u1 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  have u2 := h7 [0, 1, 0, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 u2 h2
  omega

theorem bad_E6_61 : BadE6 ⟨4, 5, [0, 0, 0, 0, 1, 0], [1, 1, 1, 2, 1, 0], [1, 1, 1, 2, 1, 1], [[0, 0, 1, 0, 0, 0], [1, 0, 0, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_4 S
  have p0 := h1 0 (by decide)
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p5 := h1 5 (by decide)
  have m0 := h3 0 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have u0 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  have u1 := h7 [1, 0, 0, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 h2
  omega

theorem bad_E6_62 : BadE6 ⟨4, 5, [0, 0, 0, 0, 1, 0], [1, 1, 1, 2, 1, 0], [1, 1, 2, 2, 1, 1], [[0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_4 S
  have p0 := h1 0 (by decide)
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p5 := h1 5 (by decide)
  have m0 := h3 0 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have u0 := h7 [0, 1, 0, 0, 0, 0] (by decide)
  have u1 := h7 [1, 0, 0, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 h2
  have hx : x = fun s => (![2, 2, 2, 2, -12, 12] : Fin 6 → ℤ) s * ((7 ^ i : ℕ) : ℤ) := by
    rw [← hq]; funext s; fin_cases s <;> simp <;> omega
  rw [hx] at S
  exact S.not_tr (by norm_num) 1 5 0 (by decide +kernel)

theorem bad_E6_63 : BadE6 ⟨4, 5, [0, 0, 0, 0, 1, 0], [1, 1, 2, 2, 1, 0], [1, 1, 2, 2, 1, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_4 S
  have p0 := h1 0 (by decide)
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p5 := h1 5 (by decide)
  have m0 := h3 0 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  have u1 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 h2
  have hx : x = fun s => (![1, 1, 2, 2, -12, 14] : Fin 6 → ℤ) s * ((7 ^ i : ℕ) : ℤ) := by
    rw [← hq]; funext s; fin_cases s <;> simp <;> omega
  rw [hx] at S
  exact S.not_below (by norm_num) [1, 2, 2, 3, 2, 1] (by decide +kernel)

theorem bad_E6_64 : BadE6 ⟨4, 5, [0, 0, 0, 1, 1, 0], [1, 1, 2, 2, 1, 0], [1, 1, 2, 2, 1, 1], [[0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_4 S
  have p0 := h1 0 (by decide)
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p5 := h1 5 (by decide)
  have m0 := h3 0 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have u0 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  have u1 := h7 [0, 1, 0, 0, 0, 0] (by decide)
  have u2 := h7 [1, 0, 0, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 u2 h2
  omega

theorem bad_E6_65 : BadE6 ⟨5, 0, [0, 0, 0, 0, 0, 1], [0, 1, 1, 2, 1, 1], [1, 1, 1, 2, 1, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_5 S
  have p0 := h1 0 (by decide)
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  have u1 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  have u2 := h7 [0, 1, 0, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 u2 h2
  omega

theorem bad_E6_66 : BadE6 ⟨5, 0, [0, 0, 0, 0, 0, 1], [0, 1, 1, 2, 1, 1], [1, 1, 1, 2, 2, 1], [[0, 0, 1, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_5 S
  have p0 := h1 0 (by decide)
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have u0 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 h2
  omega

theorem bad_E6_67 : BadE6 ⟨5, 0, [0, 0, 0, 0, 0, 1], [0, 1, 1, 2, 1, 1], [1, 1, 2, 2, 1, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_5 S
  have p0 := h1 0 (by decide)
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  have u1 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  have u2 := h7 [0, 1, 0, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 u2 h2
  omega

theorem bad_E6_68 : BadE6 ⟨5, 0, [0, 0, 0, 0, 0, 1], [0, 1, 1, 2, 1, 1], [1, 1, 2, 2, 2, 1], [[0, 0, 1, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_5 S
  have p0 := h1 0 (by decide)
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have u0 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 h2
  omega

theorem bad_E6_69 : BadE6 ⟨5, 0, [0, 0, 0, 0, 0, 1], [0, 1, 1, 2, 1, 1], [1, 1, 2, 3, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_5 S
  have p0 := h1 0 (by decide)
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  have u1 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 h2
  omega

theorem bad_E6_70 : BadE6 ⟨5, 0, [0, 0, 0, 0, 0, 1], [0, 1, 1, 2, 1, 1], [1, 2, 2, 3, 2, 1], [[0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_5 S
  have p0 := h1 0 (by decide)
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have u0 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  have u1 := h7 [0, 1, 0, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 h2
  have hx : x = fun s => (![6, 2, 2, 2, 2, -12] : Fin 6 → ℤ) s * ((7 ^ i : ℕ) : ℤ) := by
    rw [← hq]; funext s; fin_cases s <;> simp <;> omega
  rw [hx] at S
  exact S.not_tr (by norm_num) 1 0 0 (by decide +kernel)

theorem bad_E6_71 : BadE6 ⟨5, 0, [0, 0, 0, 0, 0, 1], [0, 1, 1, 2, 2, 1], [1, 1, 1, 2, 2, 1], [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_5 S
  have p0 := h1 0 (by decide)
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have u0 := h7 [0, 0, 0, 0, 1, 0] (by decide)
  have u1 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 h2
  omega

theorem bad_E6_72 : BadE6 ⟨5, 0, [0, 0, 0, 0, 0, 1], [0, 1, 1, 2, 2, 1], [1, 1, 2, 2, 2, 1], [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_5 S
  have p0 := h1 0 (by decide)
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have u0 := h7 [0, 0, 0, 0, 1, 0] (by decide)
  have u1 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 h2
  omega

theorem bad_E6_73 : BadE6 ⟨5, 0, [0, 0, 0, 0, 0, 1], [0, 1, 1, 2, 2, 1], [1, 1, 2, 3, 2, 1], [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_5 S
  have p0 := h1 0 (by decide)
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have u0 := h7 [0, 0, 0, 0, 1, 0] (by decide)
  have u1 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 h2
  omega

theorem bad_E6_74 : BadE6 ⟨5, 0, [0, 0, 0, 0, 0, 1], [0, 1, 1, 2, 2, 1], [1, 2, 2, 3, 2, 1], [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_5 S
  have p0 := h1 0 (by decide)
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have u0 := h7 [0, 0, 0, 0, 1, 0] (by decide)
  have u1 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 h2
  have hx : x = fun s => (![10, 2, 0, 2, 2, -12] : Fin 6 → ℤ) s * ((7 ^ i : ℕ) : ℤ) := by
    rw [← hq]; funext s; fin_cases s <;> simp <;> omega
  rw [hx] at S
  exact S.not_two (by norm_num) [1, 1, 1, 2, 1, 0] [1, 1, 2, 2, 1, 0] (by decide +kernel)

theorem bad_E6_75 : BadE6 ⟨5, 0, [0, 0, 0, 0, 1, 1], [0, 1, 1, 2, 2, 1], [1, 1, 1, 2, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_5 S
  have p0 := h1 0 (by decide)
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  have u1 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  have u2 := h7 [0, 1, 0, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 u2 h2
  omega

theorem bad_E6_76 : BadE6 ⟨5, 0, [0, 0, 0, 0, 1, 1], [0, 1, 1, 2, 2, 1], [1, 1, 2, 2, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_5 S
  have p0 := h1 0 (by decide)
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  have u1 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  have u2 := h7 [0, 1, 0, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 u2 h2
  omega

theorem bad_E6_77 : BadE6 ⟨5, 0, [0, 0, 0, 0, 1, 1], [0, 1, 1, 2, 2, 1], [1, 1, 2, 3, 2, 1], [[0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_5 S
  have p0 := h1 0 (by decide)
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have u0 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  have u1 := h7 [0, 1, 0, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 h2
  have hx : x = fun s => (![10, 2, 2, 2, 2, -14] : Fin 6 → ℤ) s * ((7 ^ i : ℕ) : ℤ) := by
    rw [← hq]; funext s; fin_cases s <;> simp <;> omega
  rw [hx] at S
  exact S.not_tr (by norm_num) 1 0 0 (by decide +kernel)

theorem bad_E6_78 : BadE6 ⟨5, 0, [0, 0, 0, 0, 1, 1], [0, 1, 1, 2, 2, 1], [1, 2, 2, 3, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_5 S
  have p0 := h1 0 (by decide)
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  have u1 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 h2
  omega

theorem bad_E6_79 : BadE6 ⟨5, 1, [0, 1, 0, 1, 1, 1], [1, 1, 2, 2, 2, 1], [1, 2, 2, 3, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [1, 0, 0, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_5 S
  have p0 := h1 0 (by decide)
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have m0 := h3 0 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  have u1 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  have u2 := h7 [1, 0, 0, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 u2 h2
  omega

theorem bad_E6_80 : BadE6 ⟨5, 1, [0, 1, 0, 1, 1, 1], [1, 1, 2, 3, 2, 1], [1, 2, 2, 3, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_5 S
  have p0 := h1 0 (by decide)
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have m0 := h3 0 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  have u1 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 h2
  omega

theorem bad_E6_81 : BadE6 ⟨5, 1, [0, 1, 1, 1, 1, 1], [1, 1, 2, 3, 2, 1], [1, 2, 2, 3, 2, 1], [[0, 0, 1, 0, 0, 0], [1, 0, 0, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_5 S
  have p0 := h1 0 (by decide)
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have m0 := h3 0 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have m4 := h3 4 (by decide)
  have u0 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  have u1 := h7 [1, 0, 0, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 h2
  omega

theorem bad_E6_82 : BadE6 ⟨5, 4, [0, 0, 0, 0, 1, 1], [1, 1, 1, 2, 1, 1], [1, 1, 1, 2, 2, 1], [[0, 0, 1, 0, 0, 0], [1, 0, 0, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_5 S
  have p0 := h1 0 (by decide)
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have m0 := h3 0 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have u0 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  have u1 := h7 [1, 0, 0, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 h2
  omega

theorem bad_E6_83 : BadE6 ⟨5, 4, [0, 0, 0, 0, 1, 1], [1, 1, 1, 2, 1, 1], [1, 1, 2, 2, 2, 1], [[1, 0, 0, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_5 S
  have p0 := h1 0 (by decide)
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have m0 := h3 0 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have u0 := h7 [1, 0, 0, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 h2
  omega

theorem bad_E6_84 : BadE6 ⟨5, 4, [0, 0, 0, 0, 1, 1], [1, 1, 1, 2, 1, 1], [1, 1, 2, 3, 2, 1], [[0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_5 S
  have p0 := h1 0 (by decide)
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have m0 := h3 0 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have u0 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  have u1 := h7 [0, 1, 0, 0, 0, 0] (by decide)
  have u2 := h7 [1, 0, 0, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 u2 h2
  omega

theorem bad_E6_85 : BadE6 ⟨5, 4, [0, 0, 0, 0, 1, 1], [1, 1, 1, 2, 1, 1], [1, 2, 2, 3, 2, 1], [[0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_5 S
  have p0 := h1 0 (by decide)
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have m0 := h3 0 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have u0 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  have u1 := h7 [0, 1, 0, 0, 0, 0] (by decide)
  have u2 := h7 [1, 0, 0, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 u2 h2
  omega

theorem bad_E6_86 : BadE6 ⟨5, 4, [0, 0, 0, 0, 1, 1], [1, 1, 2, 2, 1, 1], [1, 1, 2, 2, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_5 S
  have p0 := h1 0 (by decide)
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have m0 := h3 0 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  have u1 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 h2
  omega

theorem bad_E6_87 : BadE6 ⟨5, 4, [0, 0, 0, 0, 1, 1], [1, 1, 2, 2, 1, 1], [1, 1, 2, 3, 2, 1], [[0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_5 S
  have p0 := h1 0 (by decide)
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have m0 := h3 0 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  have u1 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 h2
  omega

theorem bad_E6_88 : BadE6 ⟨5, 4, [0, 0, 0, 0, 1, 1], [1, 1, 2, 2, 1, 1], [1, 2, 2, 3, 2, 1], [[0, 0, 0, 1, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_5 S
  have p0 := h1 0 (by decide)
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have m0 := h3 0 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have u0 := h7 [0, 0, 0, 1, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 h2
  omega

theorem bad_E6_89 : BadE6 ⟨5, 4, [0, 0, 0, 1, 1, 1], [1, 1, 2, 2, 1, 1], [1, 1, 2, 2, 2, 1], [[0, 1, 0, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_5 S
  have p0 := h1 0 (by decide)
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have m0 := h3 0 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have u0 := h7 [0, 1, 0, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 h2
  omega

theorem bad_E6_90 : BadE6 ⟨5, 4, [0, 0, 0, 1, 1, 1], [1, 1, 2, 2, 1, 1], [1, 1, 2, 3, 2, 1], [[0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_5 S
  have p0 := h1 0 (by decide)
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have m0 := h3 0 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have u0 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  have u1 := h7 [0, 1, 0, 0, 0, 0] (by decide)
  have u2 := h7 [1, 0, 0, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 u2 h2
  omega

theorem bad_E6_91 : BadE6 ⟨5, 4, [0, 0, 0, 1, 1, 1], [1, 1, 2, 2, 1, 1], [1, 2, 2, 3, 2, 1], [[0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]]⟩ := by
  intro i x q hq hq0 hq2 S h1 h23 h4 h5 h6 h7
  obtain ⟨h2, h3⟩ := h23.resolve_right fun h => absurd h.1 (by decide)
  have s0 := sum_E6_5 S
  have p0 := h1 0 (by decide)
  have p1 := h1 1 (by decide)
  have p2 := h1 2 (by decide)
  have p3 := h1 3 (by decide)
  have p4 := h1 4 (by decide)
  have m0 := h3 0 (by decide)
  have m1 := h3 1 (by decide)
  have m2 := h3 2 (by decide)
  have m3 := h3 3 (by decide)
  have u0 := h7 [0, 0, 1, 0, 0, 0] (by decide)
  have u1 := h7 [0, 1, 0, 0, 0, 0] (by decide)
  have u2 := h7 [1, 0, 0, 0, 0, 0] (by decide)
  simp only [valN_E6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h4 h5 h6 u0 u1 u2 h2
  omega

/-- **Type `E₆`, characteristic `7`**: the image of every homomorphism from `SL₂` to a simply connected group of type `E₆` is completely reducible. -/
theorem gcr_E6_seven {k : Type u} [Field k] [IsAlgClosed k] [CharP k 7] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
    (hred : IsReductive k (Spec[k] A)) (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hT : IsMaxTorusIdeal k A I) (hsc : IsSimplyConnected I hred hT)
    (hty : IsOfDynkinType I hred hT .E6) (φ : A →ₐc[k] SLHopf k (Fin 2)) : GCR (kPointsPullHom (k := k) φ).range := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  by_contra hn
  obtain ⟨i, x, c, hc, S, h1, h4, h5, h6, h7⟩ := exists_sys (p := 7) cartE6 validE6 rootList_E6 rootGen_E6 heights_E6 full_E6 table_E6 hsc.isSemisimpleGroup hty (by decide) φ hn
  have hbad : ∀ c ∈ cfgsE6, BadE6 c := by
    unfold cfgsE6
    simp only [List.forall_mem_cons]
    exact ⟨bad_E6_0, bad_E6_1, bad_E6_2, bad_E6_3, bad_E6_4, bad_E6_5, bad_E6_6, bad_E6_7, bad_E6_8, bad_E6_9, bad_E6_10, bad_E6_11, bad_E6_12, bad_E6_13, bad_E6_14, bad_E6_15, bad_E6_16, bad_E6_17, bad_E6_18, bad_E6_19, bad_E6_20, bad_E6_21, bad_E6_22, bad_E6_23, bad_E6_24, bad_E6_25, bad_E6_26, bad_E6_27, bad_E6_28, bad_E6_29, bad_E6_30, bad_E6_31, bad_E6_32, bad_E6_33, bad_E6_34, bad_E6_35, bad_E6_36, bad_E6_37, bad_E6_38, bad_E6_39, bad_E6_40, bad_E6_41, bad_E6_42, bad_E6_43, bad_E6_44, bad_E6_45, bad_E6_46, bad_E6_47, bad_E6_48, bad_E6_49, bad_E6_50, bad_E6_51, bad_E6_52, bad_E6_53, bad_E6_54, bad_E6_55, bad_E6_56, bad_E6_57, bad_E6_58, bad_E6_59, bad_E6_60, bad_E6_61, bad_E6_62, bad_E6_63, bad_E6_64, bad_E6_65, bad_E6_66, bad_E6_67, bad_E6_68, bad_E6_69, bad_E6_70, bad_E6_71, bad_E6_72, bad_E6_73, bad_E6_74, bad_E6_75, bad_E6_76, bad_E6_77, bad_E6_78, bad_E6_79, bad_E6_80, bad_E6_81, bad_E6_82, bad_E6_83, bad_E6_84, bad_E6_85, bad_E6_86, bad_E6_87, bad_E6_88, bad_E6_89, bad_E6_90, bad_E6_91, fun _ h => absurd h List.not_mem_nil⟩
  have hbad' : ∀ c ∈ cfgsE6', BadE6 c ∧ c.g = c.j := by
    unfold cfgsE6'
    exact fun _ h => absurd h List.not_mem_nil
  have hodd : (((7 : ℕ) ^ i : ℕ) : ℤ) % 2 = 1 := by exact_mod_cast Nat.odd_iff.1 (Odd.pow (by decide : Odd 7))
  have key : BadE6 c → ((2 * (((7 : ℕ) ^ i : ℕ) : ℤ) < x c.g ∧ ∀ s : Fin 6, c.l₀.getD s 0 < c.l₁.getD s 0 → x s ≤ 2 * (((7 : ℕ) ^ i : ℕ) : ℤ)) ∨
      c.g = c.j ∧ ∀ s : Fin 6, c.l₀.getD s 0 < c.l₂.getD s 0 → x s ≤ 2 * (((7 : ℕ) ^ i : ℕ) : ℤ)) → False := fun hb h23 =>
    hb i x _ rfl (by exact_mod_cast pow_pos (by norm_num) i) hodd S h1 h23 (h4.trans (by norm_num)) (h5.trans (congrArg (valN x c.l₀ + ·) (by norm_num)))
      (h6.trans (congrArg (valN x c.l₁ + ·) (by norm_num))) h7
  rcases hc with ⟨hc, h2, h3⟩ | ⟨hc, h3⟩
  · exact key (hbad c hc) (.inl ⟨h2, h3⟩)
  · exact key (hbad' c hc).1 (.inr ⟨(hbad' c hc).2, h3⟩)

/-- The same as a statement about all simply connected groups of this type. -/
theorem serreA1_E6_seven (k : Type u) [Field k] [IsAlgClosed k] [CharP k 7] : SerreBound.SerreA1 k .E6 :=
  fun _ _ _ _ _ hred I _ _ hT hsc hty φ => gcr_E6_seven hred I hT hsc hty φ

end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
