/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.E8Eleven.CaseII
import CompleteReducibility.SerreRankBound.E8Eleven.Reduce

/-!
# Images of `SL₂` in `E₈`, characteristic `11`

* `gcr_E8_eleven`, `serreA1_E8_eleven`: the image of every homomorphism from `SL₂` to a simply connected group of type `E₈` over an algebraically closed field of characteristic `11` is
  completely reducible.

If the image is not completely reducible, then `exists_case` gives values of the simple roots as in `CaseI` or `CaseII`. The files `Check`, …, `CaseII` exclude them by
a finite computation.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped TensorProduct

universe u

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1

open IntVector SerreBound

/-- **Type `E₈`, characteristic `11`**: the image of every homomorphism from `SL₂` to a simply connected group of type `E₈` is completely reducible. -/
theorem gcr_E8_eleven {k : Type u} [Field k] [IsAlgClosed k] [CharP k 11] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
    (hred : IsReductive k (Spec[k] A)) (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hT : IsMaxTorusIdeal k A I) (hsc : IsSimplyConnected I hred hT)
    (hty : IsOfDynkinType I hred hT .E8) (φ : A →ₐc[k] SLHopf k (Fin 2)) : GCR (kPointsPullHom (k := k) φ).range := by
  by_contra hn
  rcases Eleven.exists_case hred hT hsc.isSemisimpleGroup hty φ hn with ⟨X, e, H⟩ | ⟨X, e, S, H⟩
  · exact Eleven.caseI_false H
  · exact Eleven.caseII_false H

/-- The same as a statement about all simply connected groups of this type. -/
theorem serreA1_E8_eleven (k : Type u) [Field k] [IsAlgClosed k] [CharP k 11] : SerreBound.SerreA1 k .E8 :=
  fun _ _ _ _ _ hred I _ _ hT hsc hty φ => gcr_E8_eleven hred I hT hsc hty φ

end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
