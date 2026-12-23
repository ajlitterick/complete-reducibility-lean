/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Dynamic.SchemeContainment
import AlgGroups.Structure.Dynamic.DynamicSmooth

/-!
# The dynamic parabolic subgroup schemes are reduced

For a reduced affine algebraic group `G` over an algebraically closed field, the subgroup schemes
`P_G(c)` are reduced (`isReduced_dynamicParabolic`). Here this is recorded as an instance of
`ClosedSubgroupScheme.DynamicParabolicsReduced`, the hypothesis of the comparison theorems of
`CompleteReducibility.SchemeCR`.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry
namespace GroupScheme

/-- The schemes `P_G(c)` are reduced, for `G = Spec A` reduced of finite type over an
algebraically closed field (Conrad–Gabber–Prasad, *Pseudo-reductive groups*, 2.1.8). -/
instance dynamicParabolicsReduced_of_isReduced {k A : Type u} [Field k] [IsAlgClosed k]
    [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [_root_.IsReduced A] :
    ClosedSubgroupScheme.DynamicParabolicsReduced k A where
  isReduced c := by
    have := isReduced_dynamicParabolic (k := k) (A := A) c
    change IsReduced (Spec (CommRingCat.of (A ⧸ dynamicParabolicIdeal k A c)))
    infer_instance

end GroupScheme
end AlgebraicGeometry
