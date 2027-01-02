/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Foundations.Linear

/-!
# Unipotent and reductive group schemes over a field

This file defines unipotent and reductive group schemes, phrased with Mathlib's
`AlgebraicGeometry.Smooth`, `AlgebraicGeometry.GeometricallyConnected`,
`AlgebraicGeometry.IsAffine` and `AlgebraicGeometry.IsClosedImmersion`.

* `IsUnipotent K G`: `G` admits a closed embedding, as a group scheme, into the group `U_m` of
  upper unitriangular matrices for some `m`.
* `IsReductive K G`: `G` is smooth and affine over the field `K`, and every smooth connected
  normal unipotent closed subgroup scheme of the geometric fibre `G_{K̄}` is trivial. As in
  Bate–Martin–Röhrle, `G` is **not** required to be connected.
* `ClosedSubgroupScheme.IsReductive`: a closed subgroup scheme whose underlying group scheme is
  reductive.

`GL_n` over a field is reductive (`isReductive_GLScheme` in `AlgGroups.Foundations.GLReductive.Main`); so are `SL_n`, `Sp(V)` and
`SO(V)` over an algebraically closed field (`AlgGroups.Structure.Classical`).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry

namespace GroupScheme

variable (K : Type u) [Field K]

/-- A group scheme `G` over a field `K` is *unipotent* if it is isomorphic to a closed subgroup
scheme of the group `U_m` of upper unitriangular `m × m` matrices for some `m`. -/
def IsUnipotent (G : Over (Spec ↧K)) [GrpObj G] : Prop :=
  ∃ (m : ℕ) (φ : G ⟶ (upperUnipotentSubgroup K m).carrier),
    IsMonHom φ ∧ IsClosedImmersion φ.left

/-- The unitriangular group `U_m` is unipotent. -/
lemma isUnipotent_upperUnipotentSubgroup (m : ℕ) :
    IsUnipotent K (upperUnipotentSubgroup K m).carrier :=
  ⟨m, 𝟙 _, inferInstance, inferInstanceAs (IsClosedImmersion (𝟙 _))⟩

/-- A (possibly non-connected) **reductive group** over a field `K`: a smooth affine group scheme
over `K` whose geometric fibre has no non-trivial smooth connected normal unipotent closed
subgroup scheme, i.e. whose geometric unipotent radical is trivial. -/
class IsReductive (G : Over (Spec ↧K)) [GrpObj G] : Prop where
  /-- `G` is affine. -/
  isAffine : IsAffine G.left
  /-- `G` is smooth over `K`. -/
  smooth : Smooth G.hom
  /-- The unipotent radical of the geometric fibre is trivial. -/
  unipotentRadical_trivial :
    ∀ U : ClosedSubgroupScheme (geom K G), U.IsNormal → Smooth U.carrier.hom →
      GeometricallyConnected U.carrier.hom → IsUnipotent (AlgebraicClosure K) U.carrier →
      IsIso U.carrier.hom

attribute [instance] IsReductive.isAffine IsReductive.smooth

/-- A closed subgroup scheme `H ≤ G` over a field is *reductive* if the group scheme `H` is. -/
abbrev ClosedSubgroupScheme.IsReductive {G : Over (Spec ↧K)} [GrpObj G]
    (H : ClosedSubgroupScheme G) : Prop :=
  GroupScheme.IsReductive K H.carrier

/-- A reductive group is a linear algebraic group. Use
`have := h.isLinearAlgebraicGroup` to apply results with that instance argument. -/
theorem IsReductive.isLinearAlgebraicGroup {K : Type u} [Field K]
    {G : Over (Spec ↧K)} [GrpObj G] (h : IsReductive K G) : IsLinearAlgebraicGroup G where
  isAffine := h.isAffine
  locallyOfFiniteType := by
    have := h.smooth
    infer_instance

end GroupScheme

end AlgebraicGeometry
