/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.SmallModules.TypeA
import ReductiveReps.SmallModules.TypeB2
import ReductiveReps.SmallModules.TypeBCD
import ReductiveReps.SmallModules.TypeE
import ReductiveReps.SmallModules.TypeF4
import ReductiveReps.SmallModules.TypeG2

/-!
# Modules of dimension less than `2 p` are semisimple

Let `G = Spec A` be a simply connected group of simple type and rank at least two over an algebraically closed field of odd characteristic `p`.

* `exists_hwTwoMul`: for some base `b` of the root system, a highest weight module with exactly two composition factors, with different restricted highest weights, has
  dimension at least `2 p` (`HwTwoMul b p`).
* `allSS_two_mul`: every rational module of `G` of dimension less than `2 p` is semisimple.

The theorem is known. It is weaker than a theorem of G. J. McNinch, *Dimensional criteria for semisimplicity of representations*, Proc. London Math. Soc. (3) 76 (1998),
95-149: by Corollary 1.1.1 there, modules of dimension at most `r p` are semisimple, where `r` is the rank. For modules of dimension at most `p`, and all connected
reductive groups, see J. C. Jantzen, *Low dimensional representations of reductive groups are semisimple*, in: Algebraic Groups and Lie Groups, Austral. Math. Soc. Lect.
Ser. 9, Cambridge University Press 1997, 255-266, Proposition 3.2. The condition on the rank is necessary: `SL₂` has a module of dimension `p + 1` which is not semisimple,
by Remark (2) after Proposition 1.9 there.

## The proof

A module of minimal dimension which is not semisimple is a nonsplit extension of a simple module `L(lam)` by a simple module `L(mu)`.

1. *Restricted highest weights* (`ReductiveReps.SmallModules.Reduction`). Let `θ` be the highest short root. If `lam` is restricted and `dim L(lam) < 2 p`, then all
  `⟨ν, β^∨⟩` for weights `ν` of `L(lam)` and roots `β` are at most `x = ⟨lam, θ^∨⟩ < p`, the set of weights is saturated, and `dim L(lam) ≥ 2 x + 1`
  (`ReductiveReps.SmallModules.SaturatedWeights`, `ReductiveReps.SmallModules.LargeWeights`). With Steinberg's tensor product theorem one reduces to the case that
  `lam` and `mu` are both restricted.
2. *Linked weights.* If `lam` and `mu` are restricted then `lam ≠ mu`, and after passing to the dual module one has a highest weight module. If the trace form of a
  suitable small module is nondegenerate, then its Casimir operator has the same eigenvalue for `lam` and `mu`. For the classical types and `G₂` this and a
  translation argument give a lower bound for `⟨lam, θ^∨⟩` in terms of `p` (`ReductiveReps.SmallModules.Linkage`). For the types `E` and `F₄` the prime `p` is
  bounded by the difference of the two Casimir values.
3. *Counting.* Lower bounds for the number of weights of `L(lam)` and `L(mu)` show that `dim L(lam) + dim L(mu) ≥ 2 p`. This is done for each type, in the files
  `TypeA`, `TypeB2`, `TypeBCD`, `TypeG2`, `TypeE` and `TypeF4`.
-/

universe u v

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}

/-- **Linked restricted weights.** Let `G` be simply connected of simple type and rank at least two, in odd characteristic `p`. For some base, a highest weight module with
exactly two composition factors, with different restricted highest weights, has dimension at least `2 p`. -/
theorem exists_hwTwoMul (p : ℕ) [Fact p.Prime] [CharP k p] (hp2 : p ≠ 2) (hsc : IsSimplyConnected I hred hT) {t : SimpleDynkinType}
    (ht : IsOfDynkinType I hred hT t) (hc : t.IsCanonical) (h2 : 2 ≤ t.rank) : ∃ b : (reductiveRootDatum I hred hT).Base, HwTwoMul b p := by
  cases t with
  | A r => exact exists_hwTwoMul_A p hp2 h2 hsc ht
  | B r =>
    rcases (show 2 ≤ r from h2).eq_or_lt with rfl | h3
    · exact exists_hwTwoMul_B2 p hp2 hsc ht
    · exact exists_hwTwoMul_B p hp2 h3 hsc ht
  | C r => exact exists_hwTwoMul_C p hp2 hc hsc ht
  | D r => exact exists_hwTwoMul_D p hp2 hc hsc ht
  | G2 => exact exists_hwTwoMul_G2 p hp2 hsc ht
  | F4 => exact exists_hwTwoMul_F4 p hsc ht hp2
  | E6 => exact exists_hwTwoMul_E6 p hsc ht hp2
  | E7 => exact exists_hwTwoMul_E7 p hsc ht hp2
  | E8 => exact exists_hwTwoMul_E8 p hsc ht hp2

/-- **Every rational module of dimension less than `2 p` is semisimple**, for a simply connected group of simple type and rank at least two in odd characteristic `p`. -/
theorem allSS_two_mul (p : ℕ) [Fact p.Prime] [CharP k p] (hp2 : p ≠ 2) (hsc : IsSimplyConnected I hred hT) {t : SimpleDynkinType}
    (ht : IsOfDynkinType I hred hT t) (hc : t.IsCanonical) (h2 : 2 ≤ t.rank) : AllSS.{u, v} k A (2 * p) :=
  allSS_of_hwTwoMul p hp2 hsc ht hc h2 (exists_hwTwoMul p hp2 hsc ht hc h2)

end GroupScheme
end AlgebraicGeometry
