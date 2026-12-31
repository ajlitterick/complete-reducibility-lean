/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.Char.Tables

/-! # Verification of chain tables in blocks -/

set_option maxRecDepth 1000000
set_option linter.style.longLine false

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1

/-- Check consecutive blocks of a layer separately, so the kernel can discard
the evaluation cache for one block before starting the next. -/
theorem chkS_split {S : List (List ℕ)} {rem M : ℕ} {L L' : Layer} (n : ℕ)
    (h₁ : chkS S rem M (L.take n) L' = true)
    (h₂ : chkS S rem M (L.drop n) L' = true) : chkS S rem M L L' = true := by
  unfold chkS at *
  rw [← List.take_append_drop n L, List.all_append, h₁, h₂]
  rfl

end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
