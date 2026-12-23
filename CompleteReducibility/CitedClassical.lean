/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.ClassicalGCR

/-!
# Complete reducibility in `Sp(V)` and `SO(V)`: named propositions

Bate, Martin, Röhrle, *A geometric approach to complete reducibility*, Invent. Math. 161 (2005),
no. 1, 177-218, Example 3.23 (deduced there from Corollary 3.21: `Sp(V)` and `SO(V)` are fixed
point subgroups of an involution of `GL(V)` when `p ≠ 2`). Stated as named propositions; both are
proved in `CompleteReducibility.ClassicalFormsCR`.

The example concludes "`K` is `H`-completely reducible iff it is `GL(V)`-completely reducible,
that is, iff `V` is a semisimple `K`-module". We state the first equivalence; the second is
Serre's theorem for `GL(V)` (`isCRInGL_iff_isSemisimpleRepresentation`).
-/

universe u

namespace AlgebraicGeometry

namespace GroupScheme

/-- **`Sp(V)`.** Let `k = k̄` with `char k ≠ 2`, `V = k^n`, `ω` a nondegenerate
alternating form, and `K` a closed subgroup of `Sp(V, ω)`. Then `K` is `Sp(V, ω)`-completely
reducible iff it is `GL(V)`-completely reducible.

Source: M. Bate, B. Martin, G. Röhrle, *A geometric approach to complete reducibility*, Invent.
Math. 161 (2005), Example 3.23, p. 194.

Proved: `FormsCR.spGCRIffGLGCR` in `CompleteReducibility.ClassicalFormsCR`. -/
def SpGCRIffGLGCR (k : Type u) [Field k] [IsAlgClosed k] : Prop :=
  ringChar k ≠ 2 →
    ∀ (n : Type) [Fintype n] [DecidableEq n] (ω : LinearMap.BilinForm k (n → k)),
      ω.IsAlt → ω.Nondegenerate →
        ∀ (K' : Ideal (GLHopf k n ⧸ spIdeal k n ω)) [K'.IsHopfIdeal k],
          IsCRInClosed k n (spIdeal k n ω) K' ↔ IsCRInGL k n (spIdeal k n ω) K'

/-- **`SO(V)`.** Let `k = k̄` with `char k ≠ 2`, `V = k^n`, `q` a quadratic form with
nondegenerate polar form, and `K` a closed subgroup of `SO(V, q)`. Then `K` is
`SO(V, q)`-completely reducible iff it is `GL(V)`-completely reducible.

Source: M. Bate, B. Martin, G. Röhrle, *A geometric approach to complete reducibility*, Invent.
Math. 161 (2005), Example 3.23, p. 194.

Proved: `FormsCR.soGCRIffGLGCR` in `CompleteReducibility.ClassicalFormsCR`. -/
def SOGCRIffGLGCR (k : Type u) [Field k] [IsAlgClosed k] : Prop :=
  ringChar k ≠ 2 →
    ∀ (n : Type) [Fintype n] [DecidableEq n] (q : QuadraticForm k (n → k)),
      q.polarBilin.Nondegenerate →
        ∀ (K' : Ideal (GLHopf k n ⧸ soIdeal k n q)) [K'.IsHopfIdeal k],
          IsCRInClosed k n (soIdeal k n q) K' ↔ IsCRInGL k n (soIdeal k n q) K'

end GroupScheme

end AlgebraicGeometry
