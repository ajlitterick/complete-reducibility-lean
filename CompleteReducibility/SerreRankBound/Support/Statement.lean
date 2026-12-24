/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.Support.Parabolic

/-!
# Images of `SL₂` in simply connected groups: the statement

* `SerreBound.SerreA1 k t`: in every simply connected group of type `t` over `k`, the image of every homomorphism from `SL₂` is completely reducible. This is a proposition which depends
  on `t` and on the characteristic of `k`. It is proved for the exceptional types in characteristic larger than the rank in `CompleteReducibility.SerreRankBound.Main`.
-/

universe u

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreBound

variable (k : Type u) [Field k] [IsAlgClosed k]

/-- **Images of `SL₂`.** In every simply connected group of type `t` over `k`, the image of every homomorphism from `SL₂` is completely reducible. The homomorphism may be trivial
or inseparable. -/
def SerreA1 (t : SimpleDynkinType) : Prop :=
  ∀ (A : Type u) [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A] (hred : IsReductive k (Spec[k] A))
    (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hT : IsMaxTorusIdeal k A I), IsSimplyConnected I hred hT → IsOfDynkinType I hred hT t →
    ∀ φ : A →ₐc[k] SLHopf k (Fin 2), GCR (kPointsPullHom (k := k) φ).range

end SerreBound
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
