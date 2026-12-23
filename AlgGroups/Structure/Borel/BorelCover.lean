/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Cited.CitedMalleTesterman
import AlgGroups.Structure.FixedPoints.SemisimpleAut

/-!
# Every element of a connected group lies in a Borel subgroup

* `malleTestermanBorelCover`: the named statement `MalleTestermanBorelCover k A` (Malle–Testerman, Theorem 6.10) holds for every connected
  linear algebraic group `G = Spec A` over `k = k̄`. It is the covering theorem `exists_conj_mem_borel`, with `x = h⁻¹`.
* `exists_isBorelIdeal_killsIdeal`: every `g ∈ G(k)` lies in some Borel subgroup.
-/

open CategoryTheory AlgebraicGeometry WithConv

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable (k A : Type u) [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

/-- **The conjugates of a Borel subgroup cover a connected group** (Malle–Testerman, Theorem 6.10), proved. -/
theorem malleTestermanBorelCover : MalleTestermanBorelCover k A := fun I_B hB g => by
  obtain ⟨h, hh⟩ := exists_conj_mem_borel I_B hB g
  exact ⟨h⁻¹, by rwa [inv_inv]⟩

variable {k A} in
/-- Every element of `G(k)`, `G` connected, lies in a Borel subgroup. -/
theorem exists_isBorelIdeal_killsIdeal (g : WithConv (A →ₐ[k] k)) : ∃ I_B : Ideal A, IsBorelIdeal k A I_B ∧ KillsIdeal k A I_B g := by
  obtain ⟨I_B, hB, -⟩ := exists_borelIdeal_and_conjugate_le (k := k) (A := A)
  obtain ⟨h, hh⟩ := exists_conj_mem_borel I_B hB g
  have := hB.1
  have := hB.2.1
  exact ⟨_, hB.comap_bialgEquiv (conjBialgEquiv h), ((conj_hopfIdeal_properties h I_B).choose_spec.2.2.1 g).2 hh⟩

end GroupScheme
end AlgebraicGeometry
