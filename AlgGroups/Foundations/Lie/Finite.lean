/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Foundations.LieAlgebra
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Adjoin.Basic

/-!
# Finite-dimensionality of the space of point derivations

If `A` is a finitely generated `k`-algebra, a point derivation is determined by its values on a
finite generating set, so `PointDerivation k A` is finite-dimensional.
-/

universe u

namespace AlgebraicGeometry.GroupScheme

namespace PointDerivation

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- A point derivation vanishing on a set of algebra generators vanishes. -/
lemma eq_zero_of_adjoin_eq_top (D : PointDerivation k A) (s : Set A)
    (hs : Algebra.adjoin k s = ⊤) (hD : ∀ x ∈ s, D x = 0) : D = 0 := by
  ext a
  have ha : a ∈ Algebra.adjoin k s := by rw [hs]; trivial
  show D a = 0
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact hD x hx
  | algebraMap r => exact D.apply_algebraMap r
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | mul x y _ _ hx hy => rw [D.apply_mul, hx, hy]; ring

instance [Algebra.FiniteType k A] : Module.Finite k (PointDerivation k A) := by
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k A).FG)
  let f : PointDerivation k A →ₗ[k] (s → k) :=
    LinearMap.pi fun i => 
      { toFun := fun D => D i.1
        map_add' := fun D E => add_apply D E i.1
        map_smul' := fun r D => smul_apply r D i.1 }
  refine Module.Finite.of_injective f (injective_iff_map_eq_zero f |>.2 fun D hD => ?_)
  refine D.eq_zero_of_adjoin_eq_top (s : Set A) hs fun x hx => ?_
  exact congrFun hD ⟨x, hx⟩

end PointDerivation

end AlgebraicGeometry.GroupScheme
