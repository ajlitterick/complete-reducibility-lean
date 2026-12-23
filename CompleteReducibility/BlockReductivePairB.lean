/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.ReductivePairClosedSubsystem
import AlgGroups.Structure.Classical.OrthogonalType
import AlgGroups.Structure.Classical.BlockSubgroupsBReductive

/-!
# `(SO_{2(a+b)+1}, (SO_{2a} × SO_{2b+1})°)` is a reductive pair

For `2 ≤ a`, `2 ≤ b`: `H = (SO(V_1) × SO(V_2))°` is reductive (`isReductive_blockIdealBA`, every
characteristic, including `p = 2`, where `V_2 ∋ e_none` carries the polar radical), contains the
diagonal maximal torus `T` of `G = SO_{2(a+b)+1}` (`blockIdealBA_le_torusIdealB`), and its root set
`Φ_D(V_1) ⊔ Φ_B(V_2)` is closed in `Φ_B(a+b)` (`blockRootSetB_closed`). So
`reductivePairOfClosedSubsystem` (Bate, Martin, Röhrle, Tange, Trans. AMS 362 (2010), Lemma 3.9)
gives `isReductivePair_blockIdealBA`; the case `a = 4`, `b = 2` is `D₄B₂ ⊆ B₆`
(`isReductivePair_D4B2_B6`).
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme
namespace Orth

open ClassicalForms

variable (a b : ℕ) (k : Type u) [Field k] [IsAlgClosed k]

instance isHopfIdeal_torusIdealB :
    (torusIdealB k (a + b)).IsHopfIdeal k :=
  (isTorusIdeal_map_orthTorusB k (a + b)).isHopfIdeal

-- `IsDomain` of `k[SO]/torusIdealB` is the instance `isDomain_quotient_torusIdealB` in `OrthogonalType`.

/-- **`(SO_{2(a+b)+1}, (SO_{2a} × SO_{2b+1})°)` is a reductive pair** (`a, b ≥ 2`, every
characteristic), by Lemma 3.9 of Bate-Martin-Röhrle-Tange for `G = SO_{2(a+b)+1}`. -/
theorem isReductivePair_blockIdealBA (ha : 2 ≤ a) (hb : 2 ≤ b) :
    IsReductivePair (k := k) (blockIdealBA a b k) :=
  reductivePairOfClosedSubsystem _ _ (isReductive_soB_all (k := k) (a + b)) _ (isMaxTorusIdeal_torusIdealB k (a + b))
    (blockIdealBA a b k) (blockIdealBA_le_torusIdealB a b) (isReductive_blockIdealBA a b k ha hb)
    (fun _ hα _ hβ hs => blockRootSetB_closed a b hα hβ hs)

/-- **`D₄B₂ ⊆ B₆`**: `(SO₈ × SO₅)° ⊆ SO₁₃` is a reductive pair, in every characteristic. -/
theorem isReductivePair_D4B2_B6 :
    IsReductivePair (k := k) (blockIdealBA 4 2 k) :=
  isReductivePair_blockIdealBA 4 2 k (by norm_num) (by norm_num)

end Orth
end GroupScheme
end AlgebraicGeometry
