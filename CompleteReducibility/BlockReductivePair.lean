/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.ReductivePairClosedSubsystem
import AlgGroups.Structure.Classical.BlockSubgroupsReductive

/-!
# `(Sp_{2(a+b)}°, (Sp_{2a} × Sp_{2b})°)` is a reductive pair

`H = (Sp(V_1) × Sp(V_2))°` is reductive (`isReductive_blockIdealA`), contains the diagonal maximal
torus `T` of `G = Sp°` (`blockIdealA_le_spTMap`), and its root set `Φ(V_1) ⊔ Φ(V_2)` is closed in
`Φ_C(a+b)` (`blockRootSet_closed`). So `reductivePairOfClosedSubsystem` (Bate, Martin,
Röhrle, Tange, Trans. AMS 362 (2010), Lemma 3.9) gives `isReductivePair_blockIdealA`; the case
`a = 2`, `b = 1` is `C₂A₁ ⊆ C₃` (`isReductivePair_C2A1_C3`).
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

open ClassicalForms

variable (a b : ℕ) (k : Type u) [Field k] [IsAlgClosed k]

/-- **`(Sp_{2(a+b)}°, (Sp_{2a} × Sp_{2b})°)` is a reductive pair**, by Lemma 3.9 of
Bate-Martin-Röhrle-Tange for `G = Sp°`. -/
theorem isReductivePair_blockIdealA :
    IsReductivePair (k := k) (blockIdealA a b k) :=
  reductivePairOfClosedSubsystem _ _ (isReductive_spConn (k := k) (n := a + b)) _ (isMaxTorusIdeal_map_spTorusIdeal k (a + b))
    (blockIdealA a b k) (blockIdealA_le_spTMap a b) (isReductive_blockIdealA a b k)
    (fun _ hα _ hβ hs => blockRootSet_closed a b hα hβ hs)

/-- **`C₂A₁ ⊆ C₃`**: `(Sp₄ × Sp₂)° ⊆ Sp₆°` is a reductive pair. -/
theorem isReductivePair_C2A1_C3 :
    IsReductivePair (k := k) (blockIdealA 2 1 k) :=
  isReductivePair_blockIdealA 2 1 k

end GroupScheme
end AlgebraicGeometry
