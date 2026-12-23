/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.ReductivePairClosedSubsystem
import AlgGroups.Structure.Classical.OrthogonalType
import AlgGroups.Structure.Classical.BlockSubgroupsSOReductive

/-!
# `(SO_{2(a+b)}, (SO_{2a} × SO_{2b})°)` is a reductive pair

For `2 ≤ a`, `2 ≤ b`: `H = (SO(V_1) × SO(V_2))°` is reductive (`isReductive_blockIdealDA`),
contains the diagonal maximal torus `T` of `G = SO_{2(a+b)}` (`blockIdealDA_le_torusIdealD`), and
its root set `Φ(V_1) ⊔ Φ(V_2)` is closed in `Φ_D(a+b)` (`blockRootSetD_closed`). So
`reductivePairOfClosedSubsystem` (Bate, Martin, Röhrle, Tange, Trans. AMS 362 (2010), Lemma 3.9)
gives `isReductivePair_blockIdealDA`; the case `a = 4`, `b = 2` is `D₄A₁A₁ ⊆ D₆`
(`isReductivePair_D4A1A1_D6`).
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme
namespace Orth

open ClassicalForms

variable (a b : ℕ) (k : Type u) [Field k] [IsAlgClosed k]

instance isHopfIdeal_torusIdealD :
    (torusIdealD k (a + b)).IsHopfIdeal k :=
  (isTorusIdeal_map_orthTorusD k (a + b)).isHopfIdeal

-- `IsDomain` of `k[SO]/torusIdealD` is the instance `isDomain_quotient_torusIdealD` in `OrthogonalType`.

/-- **`(SO_{2(a+b)}, (SO_{2a} × SO_{2b})°)` is a reductive pair** (`a, b ≥ 2`), by
Lemma 3.9 of Bate-Martin-Röhrle-Tange for `G = SO_{2(a+b)}`. -/
theorem isReductivePair_blockIdealDA (ha : 2 ≤ a) (hb : 2 ≤ b) :
    IsReductivePair (k := k) (blockIdealDA a b k) :=
  reductivePairOfClosedSubsystem _ _ (isReductive_soD' (k := k) (a + b) (by omega)) _ (isMaxTorusIdeal_torusIdealD k (a + b))
    (blockIdealDA a b k) (blockIdealDA_le_torusIdealD a b) (isReductive_blockIdealDA a b k ha hb)
    (fun _ hα _ hβ hs => blockRootSetD_closed a b hα hβ hs)

/-- **`D₄A₁A₁ ⊆ D₆`**: `(SO₈ × SO₄)° ⊆ SO₁₂` is a reductive pair. -/
theorem isReductivePair_D4A1A1_D6 :
    IsReductivePair (k := k) (blockIdealDA 4 2 k) :=
  isReductivePair_blockIdealDA 4 2 k (by norm_num) (by norm_num)

end Orth
end GroupScheme
end AlgebraicGeometry
