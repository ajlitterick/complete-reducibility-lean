/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.RootData.PrimeTables

/-!
# A finite group acting on a root datum

Let `W` be a finite group acting on a root datum `P` on `X`, containing the reflections. In the application
`X = X(T)` for a maximal torus `T` of a reductive group `G`, possibly disconnected, and `W = N_G(T)/C_G(T)`, which is
larger than the Weyl group of `P` in general. Let `res : X → X(S)` be a restriction map.

* `IsWDatum W P`: `W` permutes the roots and coroots and contains the reflections.
* `IsInvForm W B`: `B` is a `W`-invariant inner product on `Y ⊗ ℚ` (`toQ : Y → Y ⊗ ℚ`).
* `fixer W res`: the elements of `W` acting trivially on `X(S)`; `FixedFactors W res`: its fixed points on `Y`
  are the elements of `Y(S)`.
-/

open RootPairing

namespace AlgebraicGeometry
namespace GroupScheme

section Abstract

variable {ι X XS : Type*} (W : Type*) [Group W] [AddCommGroup X] [DistribMulAction W X] [AddCommGroup XS]

/-- `Y → Y ⊗ ℚ`. -/
def toQ (y : X →+ ℤ) : X →+ ℚ := (Int.castAddHom ℚ).comp y

/-- `W` acts on the root datum `P` (with the evaluation pairing) and contains the reflections. -/
structure IsWDatum (P : RootDatum ι X (X →+ ℤ)) : Prop where
  std : ∀ i j, P.pairing i j = P.coroot j (P.root i)
  perm : ∀ (w : W) (i : ι), ∃ j, P.root j = w • P.root i ∧ ∀ x, P.coroot j (w • x) = P.coroot i x
  refl : ∀ i, ∃ w : W, ∀ x, w • x = x - P.coroot i x • P.root i

/-- `B` is a `W`-invariant inner product on `Y ⊗ ℚ`. -/
structure IsInvForm (B : LinearMap.BilinForm ℚ (X →+ ℚ)) : Prop where
  symm : ∀ u v, B u v = B v u
  pos : ∀ u, u ≠ 0 → 0 < B u u
  inv : ∀ (w : W) u v, B (u.comp (DistribSMul.toAddMonoidHom X w)) (v.comp (DistribSMul.toAddMonoidHom X w)) = B u v

/-- `Γ = {w ∈ W | w acts trivially on X(S)}`, the image of `N_{C_G(S)}(T)`. -/
def fixer (res : X →+ XS) : Set W := {w | ∀ x, res (w • x) = res x}

/-- `Y(T)^Γ = Y(S)`. -/
def FixedFactors (res : X →+ XS) : Prop :=
  ∀ y : X →+ ℤ, (∀ w ∈ fixer W res, ∀ x, y (w • x) = y x) → ∃ z : XS →+ ℤ, y = z.comp res

end Abstract

end GroupScheme
end AlgebraicGeometry
