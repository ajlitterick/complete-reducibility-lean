/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.CitedSubgroupStructure

/-!
# Existence of simply connected groups, and `F₄` by folding `E₆` (statements)

* `SimplyConnectedGroupExists k`: for every irreducible Dynkin type `t` there is a simply connected
  simple algebraic group of type `t` over the algebraically closed field `k`.
* `F4FoldingOfE6 k`: some connected reductive group `G` of type `E₆` over `k` has an automorphism
  `σ` with `σ² = 1` such that `(G^σ)°` is connected reductive of type `F₄`.

Both are from T. A. Springer, *Linear Algebraic Groups*, 2nd ed., Birkhäuser 1998 (Progress in
Math. 9), Chapter 10, and hold in every characteristic. They are proved in
`CompleteReducibility.FoldedTypes` (`simplyConnectedGroupExists`, `f4FoldingOfE6`).
-/

open CategoryTheory AlgebraicGeometry WithConv

universe u

namespace AlgebraicGeometry
namespace GroupScheme

/-- **Existence theorem, simply connected simple case (Springer 10.1.1).** For every
irreducible Dynkin type `t` there is a simply connected simple algebraic group `G = Spec E` of type
`t` over `k = k̄`. No restriction on the characteristic.

Source: T. A. Springer, *Linear Algebraic Groups*, 2nd ed., Birkhäuser 1998 (Progress in Math. 9),
Theorem 10.1.1, p. 175: "Let `Ψ = (X, R, X^∨, R^∨)` be a root datum. There exists a connected
reductive linear algebraic group `G` over `k` with a maximal torus `T`, such that the root datum
`Ψ(G, T)` is isomorphic to `Ψ`." (p. 175: "`k` is an algebraically closed field.")

Encoding. The theorem is applied to the root datum with `R` of type `t`, `X^∨ = ℤR^∨` and `X` the
weight lattice. The types are those with `t.IsCanonical`: `A_n` (`n ≥ 1`), `B_n` (`n ≥ 2`), `C_n`
(`n ≥ 3`), `D_n` (`n ≥ 4`) and the five exceptional types, i.e. each irreducible reduced root system
once; the degenerate symbols (`A 0`, `D 2`, …) are left out. `IsSimplyConnectedOfType` asks that the
type is `t` and the coroots span `Y(T)` for *every* maximal torus `T`, whereas the source gives this
for one; the rest is the conjugacy of maximal tori. The existence theorem for other root data
is not encoded. -/
def SimplyConnectedGroupExists (k : Type u) [Field k] [IsAlgClosed k] : Prop :=
  ∀ t : SimpleDynkinType, t.IsCanonical →
    ∃ (E : Type u) (_ : CommRing E) (_ : HopfAlgebra k E) (_ : Algebra.FiniteType k E),
      IsSimplyConnectedOfType k E t

/-- **`F₄` by folding `E₆` (cited, Springer 10.3.1, 10.3.5, 10.3.6).** There are a connected
reductive group `G = Spec A` of type `E₆` over `k = k̄` and an automorphism `σ` of `G` with `σ² = 1`
such that `(G^σ)°` is connected reductive of type `F₄`. No restriction on the characteristic.

Source: T. A. Springer, *Linear Algebraic Groups*, 2nd ed., Birkhäuser 1998 (Progress in Math. 9).
* 10.3.1, p. 181, for a non-trivial automorphism `s` of the Dynkin diagram `𝒟` such that "two
  distinct roots in an `s`-orbit in `D` are orthogonal": "if `R` is irreducible `s` has order 2 or 3.
  In the first case `R` is of one of the types `A_{2n+1}` (`n ≥ 1`), `D_n` (`n ≥ 4`), `E₆`"; "`s`
  defines an automorphism `σ` of the Lie algebra `𝔤` of 10.2.5, with `σ.(e_α) = e_{sα}` and
  `σ(1 ⊗ α^∨) = 1 ⊗ s.α^∨` (`α ∈ R`). The automorphism `σ` of `𝔤` normalises the group `G` of
  10.2.7. It induces an automorphism of `G`, also denoted by `σ`, which stabilises `T`."
* Proposition 10.3.5, p. 183: "`(G^σ)⁰` is a connected, reductive group with maximal torus `T^σ`.
  The root datum `Ψ((G^σ)⁰, T^σ)` is isomorphic to `Ψ^s`."
* Proof of Lemma 10.3.6, p. 183: "The Dynkin diagrams of irreducible root systems that are not simply
  laced are of the types `B_n` (`n ≥ 2`) `C_n` (`n ≥ 3`) `F₄`, `G₂`. They can be obtained by folding
  from the Dynkin diagrams of simply laced root systems, of respective types `D_{n+1}`, `A_{2n+1}`,
  `E₆`, `D₄`."

Encoding. `σ` is given by its comorphism, a bialgebra endomorphism of `A`; `σ ∘ σ = id` holds since
`s² = 1` for type `E₆` and `G` acts faithfully on `𝔤`. The ideal `fixedIdentityIdeal σ` is that of the
identity component of the group `G^σ` of fixed `k`-points with its reduced structure. In the source
`G` is the adjoint group of type `E₆`; this, that `σ` stabilises `T`, and the description of the
maximal torus and root datum of `(G^σ)⁰` beyond its type, are not encoded. The statement is
about *some* `G` and `σ`, not every group of type `E₆` or every involution. -/
def F4FoldingOfE6 (k : Type u) [Field k] [IsAlgClosed k] : Prop :=
  ∃ (A : Type u) (_ : CommRing A) (_ : HopfAlgebra k A) (_ : Algebra.FiniteType k A)
    (σ : A →ₐc[k] A), IsConnectedReductiveOfType k A .E6 ∧ (∀ a, σ (σ a) = a) ∧
      IsConnectedReductiveOfType k (A ⧸ fixedIdentityIdeal σ) .F4

end GroupScheme
end AlgebraicGeometry
