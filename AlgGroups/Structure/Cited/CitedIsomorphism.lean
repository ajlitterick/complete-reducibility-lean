/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.RootDatum.SimplyConnected

/-!
# The isomorphism theorem for simply connected groups (cited)

* `IsomorphismTheoremSC k`: two simply connected groups `G₁ = Spec A₁`, `G₂ = Spec A₂` over the
  algebraically closed field `k`, with maximal tori `T₁`, `T₂` at which both have Dynkin type `t`,
  are isomorphic by an isomorphism carrying `T₁` onto `T₂`.

A cited statement (a `Prop`, never an axiom): theorems that use it take it as a hypothesis.
-/

open CategoryTheory AlgebraicGeometry WithConv

universe u

namespace AlgebraicGeometry
namespace GroupScheme

/-- **Isomorphism theorem, simply connected case (cited, Springer 9.6.2).** Let `Gᵢ = Spec Aᵢ`
(`i = 1, 2`) be connected reductive groups over `k = k̄` with maximal tori `Tᵢ = Spec (Aᵢ ⧸ Iᵢ)`,
both simply connected (the coroots span `Y(Tᵢ)`) and both of Dynkin type `t`. Then there is an
isomorphism of Hopf algebras `e : A₁ ≃ₐc[k] A₂` with `e(I₁) = I₂`, i.e. an isomorphism of algebraic
groups `G₂ ≅ G₁` mapping `T₂` onto `T₁`. No restriction on the characteristic.

Source: T. A. Springer, *Linear Algebraic Groups*, 2nd ed., Birkhauser 1998 (Progress in Math. 9),
Theorem 9.6.2, p. 171: "[Isomorphism theorem] Let `f` be an isomorphism of `Ψ₁` onto `Ψ`. There
exists an isomorphism of algebraic groups `φ : G → G₁` with `φT = T₁` and `f = f(φ)`." Here (9.6.1,
p. 170) `G` and `G₁` are connected reductive groups over `k` with maximal tori `T`, `T₁` and
corresponding root data `Ψ`, `Ψ₁`. (The uniqueness of `φ` up to conjugation by `T`, and `f = f(φ)`,
are not encoded.)

The hypotheses here give the isomorphism of root data: for a simply connected group the simple
coroots are a `ℤ`-basis of `Y(T)`. The bijection of the simple coroots given by the two indexings
by `Fin t.rank` extends to `Y(T₁) ≅ Y(T₂)`; as the Cartan matrices agree, the dual isomorphism
`X(T₂) ≅ X(T₁)` matches the simple roots, hence the simple reflections, the Weyl groups, and all
roots and coroots. -/
def IsomorphismTheoremSC (k : Type u) [Field k] [IsAlgClosed k] : Prop :=
  ∀ (A₁ : Type u) [CommRing A₁] [HopfAlgebra k A₁] [Algebra.FiniteType k A₁] [IsDomain A₁]
    (A₂ : Type u) [CommRing A₂] [HopfAlgebra k A₂] [Algebra.FiniteType k A₂] [IsDomain A₂]
    (hred₁ : IsReductive k (Spec[k] A₁))
    (hred₂ : IsReductive k (Spec[k] A₂))
    (I₁ : Ideal A₁) [I₁.IsHopfIdeal k] [IsDomain (A₁ ⧸ I₁)]
    (I₂ : Ideal A₂) [I₂.IsHopfIdeal k] [IsDomain (A₂ ⧸ I₂)]
    (hT₁ : IsMaxTorusIdeal k A₁ I₁) (hT₂ : IsMaxTorusIdeal k A₂ I₂) (t : SimpleDynkinType),
    IsSimplyConnected I₁ hred₁ hT₁ → IsOfDynkinType I₁ hred₁ hT₁ t →
    IsSimplyConnected I₂ hred₂ hT₂ → IsOfDynkinType I₂ hred₂ hT₂ t →
    ∃ e : A₁ ≃ₐc[k] A₂, ∀ a, a ∈ I₁ ↔ e a ∈ I₂

end GroupScheme
end AlgebraicGeometry
