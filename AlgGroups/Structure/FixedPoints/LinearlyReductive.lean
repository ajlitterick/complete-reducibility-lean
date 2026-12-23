/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.FixedPoints.CentraliserE

/-!
# Linearly reductive groups and actions by automorphisms

For an affine group `S = Spec B` over a field `k` (`B` a commutative Hopf algebra):

* `RationalModule.IsCoaction ρ`: a linear map `ρ : V → V ⊗ B` is a (right) comodule structure,
  i.e. makes `V` a rational `S`-module (coassociativity and counit axioms);
* `RationalModule.IsSubcomodule ρ W`: `ρ W ⊆ W ⊗ B`, i.e. `W` is an `S`-submodule;
* `IsLinearlyReductive k B`: every finite-dimensional rational `S`-module is semisimple, i.e. every
  submodule has a complementary submodule.

For an affine group `G = Spec A` over `k = k̄`, an action of `S` on `G` is given by an algebra map
`α : A → B ⊗ A` (the comorphism of `S × G → G`). Its effect on `k`-points is
`actPt α s g = (s ⊗ g) ∘ α`, and `IsActionByAutomorphisms α` says that this is an action of `S(k)`
on `G(k)` by group automorphisms. When `B` and `A` are reduced and of finite type (the setting of
the cited results), the `k`-points are dense, so these identities on points are equivalent to the
identities of morphisms `S × S × G → G` and `S × G × G → G`.

* `fixedPtsAction hα`: the subgroup `C_{G(k)}(S) = G(k)^{S(k)}` of `k`-points fixed by `S(k)`;
* `centraliserActionIdentityIdeal hα`: the Hopf ideal of `C_G(S)°`, the identity component of
  (the Zariski closure of) `C_{G(k)}(S)`; `A ⧸ centraliserActionIdentityIdeal hα` is a domain.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped TensorProduct

universe u

namespace AlgebraicGeometry
namespace GroupScheme

section LinearlyReductive

variable (k : Type u) [Field k] (B : Type u) [CommRing B] [HopfAlgebra k B]

namespace RationalModule

variable {k B} {V : Type u} [AddCommGroup V] [Module k V]

/-- `ρ : V → V ⊗ B` is a right `B`-comodule structure on `V`, i.e. a rational action of
`S = Spec B` on `V`: `(ρ ⊗ id) ∘ ρ = (id ⊗ Δ) ∘ ρ` (up to associativity) and
`(id ⊗ ε) ∘ ρ = id`. -/
structure IsCoaction (ρ : V →ₗ[k] V ⊗[k] B) : Prop where
  coassoc : (TensorProduct.assoc k V B B).toLinearMap ∘ₗ ρ.rTensor B ∘ₗ ρ =
    (Coalgebra.comul (R := k) (A := B)).lTensor V ∘ₗ ρ
  counit : (TensorProduct.rid k V).toLinearMap ∘ₗ
    (Coalgebra.counit (R := k) (A := B)).lTensor V ∘ₗ ρ = LinearMap.id

/-- `W ≤ V` is a subcomodule (an `S`-submodule): `ρ W ⊆ W ⊗ B`. -/
def IsSubcomodule (ρ : V →ₗ[k] V ⊗[k] B) (W : Submodule k V) : Prop :=
  ∀ v ∈ W, ρ v ∈ LinearMap.range (W.subtype.rTensor B)

end RationalModule

open RationalModule in
/-- **Linearly reductive groups.** The affine group `S = Spec B` over `k` is *linearly reductive*
if each of its finite-dimensional rational modules is semisimple: for every finite-dimensional
`k`-vector space `V` with a comodule structure `ρ : V → V ⊗ B`, every subcomodule `W` has a
complementary subcomodule `W'` (`V = W ⊕ W'`). -/
def IsLinearlyReductive : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : V →ₗ[k] V ⊗[k] B), IsCoaction ρ →
    ∀ W : Submodule k V, IsSubcomodule ρ W →
      ∃ W' : Submodule k V, IsSubcomodule ρ W' ∧ IsCompl W W'

end LinearlyReductive

section Action

variable {k : Type u} [Field k] {B A : Type u} [CommRing B] [HopfAlgebra k B]
  [CommRing A] [HopfAlgebra k A]

/-- The action on `k`-points of `α : A → B ⊗ A` (comorphism of `S × G → G`):
`s · g = (s ⊗ g) ∘ α`. -/
noncomputable def actPt (α : A →ₐ[k] B ⊗[k] A) (s : WithConv (B →ₐ[k] k))
    (g : WithConv (A →ₐ[k] k)) : WithConv (A →ₐ[k] k) :=
  toConv ((Algebra.TensorProduct.lift s.ofConv g.ofConv fun _ _ => Commute.all _ _).comp α)

/-- `α : A → B ⊗ A` defines an **action of `S = Spec B` on `G = Spec A` by automorphisms**: on
`k`-points, `1 · g = g`, `(s t) · g = s · (t · g)` and `s · (g h) = (s · g) (s · h)`. -/
structure IsActionByAutomorphisms (α : A →ₐ[k] B ⊗[k] A) : Prop where
  one_act : ∀ g, actPt α 1 g = g
  mul_act : ∀ s t g, actPt α (s * t) g = actPt α s (actPt α t g)
  act_mul : ∀ s g h, actPt α s (g * h) = actPt α s g * actPt α s h

variable {α : A →ₐ[k] B ⊗[k] A}

/-- The automorphism `g ↦ s · g` of `G(k)`, as a monoid endomorphism. -/
noncomputable def IsActionByAutomorphisms.actHom (hα : IsActionByAutomorphisms α)
    (s : WithConv (B →ₐ[k] k)) : WithConv (A →ₐ[k] k) →* WithConv (A →ₐ[k] k) :=
  MonoidHom.mk' (actPt α s) (hα.act_mul s)

/-- The subgroup `C_{G(k)}(S) = G(k)^{S(k)}` of `k`-points fixed by every `s ∈ S(k)`. -/
noncomputable def fixedPtsAction (hα : IsActionByAutomorphisms α) :
    Subgroup (WithConv (A →ₐ[k] k)) :=
  ⨅ s, MonoidHom.eqLocus (hα.actHom s) (MonoidHom.id _)

lemma mem_fixedPtsAction_iff (hα : IsActionByAutomorphisms α) (g : WithConv (A →ₐ[k] k)) :
    g ∈ fixedPtsAction hα ↔ ∀ s, actPt α s g = g := by
  simp only [fixedPtsAction, Subgroup.mem_iInf]
  rfl

variable [IsAlgClosed k] [Algebra.FiniteType k A]

/-- The Hopf ideal of `C_G(S)°`: the identity component of the Zariski closure of
`C_{G(k)}(S)`. -/
noncomputable def centraliserActionIdentityIdeal (hα : IsActionByAutomorphisms α) : Ideal A :=
  closureIdentityIdeal (fixedPtsAction hα)

instance isHopfIdeal_centraliserActionIdentityIdeal (hα : IsActionByAutomorphisms α) :
    (centraliserActionIdentityIdeal hα).IsHopfIdeal k :=
  isHopfIdeal_closureIdentityIdeal _

instance isDomain_centraliserActionIdentityIdeal (hα : IsActionByAutomorphisms α) :
    IsDomain (A ⧸ centraliserActionIdentityIdeal hα) :=
  isDomain_closureIdentityIdeal _

end Action

end GroupScheme
end AlgebraicGeometry
