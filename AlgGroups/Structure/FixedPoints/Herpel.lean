/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.RootData.HerpelLemma
import AlgGroups.Structure.RootDatum.RootDatumBridge

/-!
# Herpel's lemma for a reductive group

Herpel 2013, Lemma 2.5: let `G` be connected reductive with maximal torus `T`, and let `p` be a very good prime for
`(G, T)`. Then `X(T) ⧸ ℤΨ` and `Y(T) ⧸ ℤΨ^∨` have no `p`-torsion for every closed subsystem `Ψ` of the roots. The
statement for root data is in `AlgGroups.RootData.HerpelLemma`.
-/

open Matrix Function Relation

namespace AlgebraicGeometry

namespace GroupScheme

universe u

/-! ### Group-Level Statements of Herpel's Lemma for Connected Reductive Groups `(G, T)` -/

section ReductiveGroupHerpel

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)

/-- **Herpel's Lemma for a connected reductive group `(G, T)`**:
If `p` is a very good prime for `(G, T)`, then for every closed subsystem `Ψ ⊆ Φ(G, T)`,
the character-lattice quotient `X(T) ⧸ ℤΨ` has no `p`-torsion. -/
theorem herpel_lemma {p : ℕ} (hp : p.Prime)
    (hvg : IsVeryGoodCharGroup I hred hT p)
    {Ψ : Set (rootSet I hT.isTorus)}
    (hΨ : IsClosedSubsystem (reductiveRootDatum I hred hT) Ψ)
    (q : CharLattice k I ⧸ subsystemRootSpan (reductiveRootDatum I hred hT) Ψ)
    (hq : p • q = 0) : q = 0 := by
  let := finite_rootSet_subtype I hT
  let := isReduced_reductiveRootDatum I hred hT
  let := moduleFinite_charLattice I hT.isTorus
  exact herpel_lemma_rootDatum (reductiveRootDatum I hred hT) hp hvg hΨ q hq

/-- **Herpel's Lemma (cocharacter lattice) for a connected reductive group `(G, T)`**:
If `p` is a very good prime for `(G, T)`, then for every closed subsystem `Ψ ⊆ Φ(G, T)`,
the cocharacter-lattice quotient `Y(T) ⧸ ℤΨ^∨` has no `p`-torsion. -/
theorem herpel_lemma_coroot {p : ℕ} (hp : p.Prime)
    (hvg : IsVeryGoodCharGroup I hred hT p)
    {Ψ : Set (rootSet I hT.isTorus)}
    (hΨ : IsClosedSubsystem (reductiveRootDatum I hred hT) Ψ)
    (q : CocharLattice k I ⧸ subsystemCorootSpan (reductiveRootDatum I hred hT) Ψ)
    (hq : p • q = 0) : q = 0 := by
  let := finite_rootSet_subtype I hT
  let := isReduced_reductiveRootDatum I hred hT
  let := moduleFinite_charLattice I hT.isTorus
  exact herpel_lemma_coroot_rootDatum (reductiveRootDatum I hred hT) hp hvg hΨ q hq

end ReductiveGroupHerpel

end GroupScheme
end AlgebraicGeometry
