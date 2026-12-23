/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Weyl.WeylForm
import AlgGroups.Structure.Lie.Cochar

/-!
# Cited result: the invariant bilinear form on `Lie G` (Garibaldi)

A named proposition (never an axiom), used as a hypothesis.

* `RootsIrreducible I hred hT`: the roots of `(G, T)` are non-empty and `Y(T) ⊗ ℚ` has no proper
  non-zero subspace stable under all the coreflections `u ↦ u - ⟨α, u⟩ α^∨` (so `G` is semisimple
  with irreducible root system).
* `GaribaldiInvariantForm I hred hT`: let `G` be connected reductive with irreducible root system and
  maximal torus `T`, let `B = weylInvariantForm hT` be the Weyl-invariant form on `Y(T) ⊗ ℚ`, and let
  `s ∈ ℚ` be a scalar such that `s B(α^∨, α^∨) = 2` for every root `α` (so all coroots have the
  same length) and `s B(γ, γ)` is an even integer for every `γ ∈ Y(T)`.  Then there is a symmetric
  bilinear form `b` on `Lie G`, invariant under `Ad (G(k))`, such that
  `b (dγ(1), dδ(1))` is the image in `k` of `s B(γ, δ)` whenever the latter is an integer.

Source: S. Garibaldi, *Vanishing of trace forms in low characteristics* (with an appendix by
A. Premet), Algebra & Number Theory 3 (2009), no. 5, 543–566: Definition 3.1 with (3.2), §3.3
(the form on the coroot lattice, with short coroots of squared length 2), and §10 (descent to a
`G`-invariant form on `Lie G` for absolutely almost simple `G`). For `G` of type
`E₈` all coroots have the same length, and `s` is the normalising factor of the form `(·,·)` with `(α^∨, α^∨) = 2`.

This is weaker than the source: simple, simply laced (all coroots of one length) and the
integrality/evenness of the form on all of `Y(T)` are assumed.
-/

open CategoryTheory AlgebraicGeometry WithConv

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)

/-- The root system of `(G, T)` is irreducible: there is a root, and every non-zero subspace of
`Y(T) ⊗ ℚ` stable under the coreflections `u ↦ u - ⟨α, u⟩ α^∨` is everything. -/
def RootsIrreducible : Prop :=
  (rootSet I hT.isTorus).Nonempty ∧
    ∀ V : Submodule ℚ (CharLattice k I →+ ℚ),
      (∀ α ∈ rootSet I hT.isTorus, ∀ v ∈ V,
        v - v α • cocharToRat ((weylRootDatum I hred hT).coroot α) ∈ V) → V ≠ ⊥ → V = ⊤

/-- **Garibaldi's invariant form** (Algebra & Number Theory 3 (2009) 543–566, Def. 3.1, §3.3,
§10), see the module docstring. -/
def GaribaldiInvariantForm : Prop :=
  RootsIrreducible I hred hT →
  ∀ s : ℚ,
    (∀ α ∈ rootSet I hT.isTorus,
      s * weylInvariantForm hT (cocharToRat ((weylRootDatum I hred hT).coroot α))
        (cocharToRat ((weylRootDatum I hred hT).coroot α)) = 2) →
    (∀ y : CocharLattice k I, ∃ m : ℤ,
      s * weylInvariantForm hT (cocharToRat y) (cocharToRat y) = 2 * m) →
    ∃ b : LinearMap.BilinForm k (PointDerivation k A),
      (∀ x y, b x y = b y x) ∧
      (∀ (g : WithConv (A →ₐ[k] k)) (x y : PointDerivation k A), b (Ad g x) (Ad g y) = b x y) ∧
      ∀ (γ δ : Cocharacter k (Spec[k] A))
        (hγ : CocharFactorsThrough I γ) (hδ : CocharFactorsThrough I δ) (n : ℤ),
        s * weylInvariantForm hT (cocharToRat (cocharLatticeOf I γ hγ))
          (cocharToRat (cocharLatticeOf I δ hδ)) = n →
        b (cocharDer k γ) (cocharDer k δ) = (n : k)

end GroupScheme
end AlgebraicGeometry
