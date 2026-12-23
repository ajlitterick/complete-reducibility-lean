/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Foundations.Lie.Bracket
import AlgGroups.Structure.Lie.Weights

/-!
# The restricted nullcone lies in the weight-`≥ 2` part of a cocharacter

For an affine group scheme `G = Spec A` over a field `k` of characteristic `p`, a cocharacter `τ` of `G`,
`RestrictedNullconeInWeightGeTwo k A τ p`, for `p = char k`, says that every `x ∈ Lie G` with `x^[p] = 0` is
`G(k)`-conjugate into `Lie(G)_{≥ 2}(τ) = ⨁_{n ≥ 2} Lie(G)_n(τ)`: there is `g ∈ G(k)` with
`Ad(g⁻¹) x ∈ ⨁_{n ≥ 2} 𝔤(τ, n)`.

This is a statement only (a `Prop`), to be used as a hypothesis.  For simply connected simple
groups in bad characteristic it is known for suitable `τ`:
the nilpotent (`p`-nilpotent) elements of the Lie algebra lie in the closure of the orbit of
`Lie(G)_{≥ 2}(τ)`.  Sources: UGA VIGRE Algebra Group, *Varieties of nilpotent elements for simple
Lie algebras II: Bad primes*, J. Algebra 292 (2005), §4.2, Theorem (B); Premet–Thomas, *Hesselink
strata and closure orders in exceptional groups and Lie algebras*, (4.1.1) and Proposition 4.1.3.
-/

universe u

open CategoryTheory AlgebraicGeometry WithConv

namespace AlgebraicGeometry
namespace GroupScheme

variable (k : Type u) [Field k]

/-- **Restricted nullcone in weight `≥ 2`.** For `G = Spec A`, a cocharacter `τ` and `p = char k`:
every `x ∈ Lie G` with `x^[p] = 0` is `G(k)`-conjugate into `⨁_{n ≥ 2} Lie(G)_n(τ)`. This is a condition on `τ`, not a theorem: it
fails for `τ` trivial as soon as some `x ≠ 0` has `x^[p] = 0`. -/
def RestrictedNullconeInWeightGeTwo (A : Type u) [CommRing A] [HopfAlgebra k A]
    (τ : Cocharacter k (Spec[k] A)) (p : ℕ) [Fact p.Prime] [CharP k p] : Prop :=
  ∀ x : PointDerivation k A, PointDerivation.pPow p x = 0 →
    ∃ g : WithConv (A →ₐ[k] k), Ad g⁻¹ x ∈ ⨆ (n : ℤ) (_ : 2 ≤ n), dynWeightSpace τ n

end GroupScheme
end AlgebraicGeometry
