/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import Mathlib.RepresentationTheory.Semisimple
import CompleteReducibility.RelativeCR
import AlgGroups.Structure.FixedPoints.Frobenius

/-!
# Bridges from library-local notions to Mathlib

Several notions in `CompleteReducibility` were defined from scratch although Mathlib has them. This
file proves that they agree, so that results can be stated and used in Mathlib's vocabulary.

| Library notion | Mathlib notion | Bridge |
|---|---|---|
| `IsLinearlyCompletelyReducible ρ` | `Representation.IsSemisimpleRepresentation` | `isLinearlyCompletelyReducible_iff_isSemisimpleRepresentation` |
| `GL.IsLinearlyCompletelyReducible H` | `IsSemisimpleModule K[H] _` | `GL.isLinearlyCompletelyReducible_iff_isSemisimpleModule` |
| `conjSubgroup g H` | `MulAut.conj g • H` | `conjSubgroup_eq_smul` (in `RelativeCR`) |
| `fixedSubgroup σ` | `MonoidHom.eqLocus σ (MonoidHom.id G)` | `fixedSubgroup_eq_eqLocus` |

Consequences, stated purely in Mathlib terms on the representation-theoretic side:

* `GL.isGCompletelyReducible_iff_isSemisimpleRepresentation`: Serre's theorem for `GL_n` over any
  field.
* `GL.isRelativelyGCompletelyReducible_top_iff_isSemisimpleRepresentation`: the case
  `K = G = GL(V)` of relative complete reducibility.

Notions with no Mathlib counterpart at Mathlib `v4.37.1`: comodules over a Hopf algebra
(`Comodule`), unipotent and reductive group schemes, the dynamic subgroups `P_λ`, `L_λ`, `U_λ`,
and non-abelian `H¹` (`TwistedH1`).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonoidalCategory MonObj Pointwise

universe u

namespace AlgebraicGeometry

namespace GroupScheme

/-! ### Linear complete reducibility is Mathlib's semisimplicity -/

section Semisimple

variable {K H V : Type*} [Field K] [Group H] [AddCommGroup V] [Module K V]

/-- The Mathlib `Representation` attached to a homomorphism `ρ : H →* (V ≃ₗ[K] V)`. -/
def toRepresentation (ρ : H →* (V ≃ₗ[K] V)) : Representation K H V :=
  (LinearEquiv.automorphismGroup.toLinearMapMonoidHom (R := K) (M := V)).comp ρ

@[simp]
lemma toRepresentation_apply (ρ : H →* (V ≃ₗ[K] V)) (h : H) (v : V) :
    toRepresentation ρ h v = ρ h v :=
  rfl

/-- Two subrepresentations are complementary iff their underlying subspaces are. -/
lemma isCompl_toSubmodule_iff {σ : Representation K H V} (a b : Subrepresentation σ) :
    IsCompl a.toSubmodule b.toSubmodule ↔ IsCompl a b := by
  rw [isCompl_iff, isCompl_iff, disjoint_iff, disjoint_iff, codisjoint_iff, codisjoint_iff,
    ← Subrepresentation.toSubmodule_inf, ← Subrepresentation.toSubmodule_sup]
  exact Iff.and (Subrepresentation.toSubmodule_injective.eq_iff' rfl)
    (Subrepresentation.toSubmodule_injective.eq_iff' rfl)

/-- `IsLinearlyCompletelyReducible` is Mathlib's `IsSemisimpleRepresentation`. -/
theorem isLinearlyCompletelyReducible_iff_isSemisimpleRepresentation (ρ : H →* (V ≃ₗ[K] V)) :
    IsLinearlyCompletelyReducible ρ ↔ (toRepresentation ρ).IsSemisimpleRepresentation := by
  constructor
  · intro h
    refine ⟨fun W => ?_⟩
    obtain ⟨W', hW', hc⟩ := h W.toSubmodule (fun g w hw => W.apply_mem_toSubmodule g hw)
    exact ⟨⟨W', fun g v hv => hW' g v hv⟩, (isCompl_toSubmodule_iff W ⟨W', _⟩).mp hc⟩
  · intro h W hW
    obtain ⟨W', hc⟩ := h.exists_isCompl
      (⟨W, fun g v hv => hW g v hv⟩ : Subrepresentation (toRepresentation ρ))
    exact ⟨W'.toSubmodule, fun g w hw => W'.apply_mem_toSubmodule g hw,
      (isCompl_toSubmodule_iff _ W').mpr hc⟩

end Semisimple

/-! ### `GL_n`: Serre's theorem and the case `K = G = GL(V)` in Mathlib's vocabulary -/

section GLn

variable (K : Type u) [Field K] {n : Type} [Fintype n] [DecidableEq n]

/-- The natural representation of a subgroup `H ≤ GL(n, K)` on `K^n`, as a Mathlib
`Representation`. -/
def GL.representation (H : Subgroup (Matrix.GeneralLinearGroup n K)) :
    Representation K H (n → K) :=
  toRepresentation ((GL.toLinearEquivHom K n).comp H.subtype)

@[simp]
lemma GL.representation_apply (H : Subgroup (Matrix.GeneralLinearGroup n K)) (h : H)
    (v : n → K) : GL.representation K H h v = ((h : Matrix.GeneralLinearGroup n K) : Matrix n n K).mulVec v :=
  rfl

variable {K}

/-- `GL.IsLinearlyCompletelyReducible` is semisimplicity of the natural representation. -/
theorem GL.isLinearlyCompletelyReducible_iff_isSemisimpleRepresentation
    (H : Subgroup (Matrix.GeneralLinearGroup n K)) :
    GL.IsLinearlyCompletelyReducible H ↔ (GL.representation K H).IsSemisimpleRepresentation :=
  GroupScheme.isLinearlyCompletelyReducible_iff_isSemisimpleRepresentation _

/-- `GL.IsLinearlyCompletelyReducible` is semisimplicity of `K^n` as a module over the group
algebra `K[H]`. -/
theorem GL.isLinearlyCompletelyReducible_iff_isSemisimpleModule
    (H : Subgroup (Matrix.GeneralLinearGroup n K)) :
    GL.IsLinearlyCompletelyReducible H ↔
      IsSemisimpleModule (MonoidAlgebra K H) (GL.representation K H).asModule :=
  (GL.isLinearlyCompletelyReducible_iff_isSemisimpleRepresentation H).trans
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _)

/-- **Serre's theorem for `GL_n`, in Mathlib's vocabulary**: over any field `K`, a subgroup
`H ≤ GL(n, K)` is `GL_n`-completely reducible iff its natural representation on `K^n` is
semisimple. -/
theorem GL.isGCompletelyReducible_iff_isSemisimpleRepresentation
    (H : Subgroup (Matrix.GeneralLinearGroup n K)) :
    IsGCompletelyReducible K (GLHopf K n) (H.map (GL.ofMatrix K).toMonoidHom) ↔
      (GL.representation K H).IsSemisimpleRepresentation :=
  (GL.isGCompletelyReducible_iff_isLinearlyCompletelyReducible K H).trans
    (GL.isLinearlyCompletelyReducible_iff_isSemisimpleRepresentation H)

/-- **The case `K = G = GL(V)` of relative complete reducibility** (the paper's Introduction):
`H` is relatively `GL_n`-completely reducible with respect to `GL_n` iff `K^n` is a semisimple
`H`-representation. -/
theorem GL.isRelativelyGCompletelyReducible_top_iff_isSemisimpleRepresentation
    (H : Subgroup (Matrix.GeneralLinearGroup n K)) :
    IsRelativelyGCompletelyReducible K (GLHopf K n) (ClosedSubgroupScheme.top _)
        (H.map (GL.ofMatrix K).toMonoidHom) ↔
      (GL.representation K H).IsSemisimpleRepresentation :=
  GroupScheme.isRelativelyGCompletelyReducible_top_iff.trans
    (GL.isGCompletelyReducible_iff_isSemisimpleRepresentation H)

end GLn

/-! ### Fixed points of an endomorphism -/

/-- `fixedSubgroup σ` is Mathlib's equaliser subgroup of `σ` and the identity. -/
lemma fixedSubgroup_eq_eqLocus {G : Type*} [Group G] (σ : G →* G) :
    fixedSubgroup σ = σ.eqLocus (MonoidHom.id G) :=
  rfl

end GroupScheme

end AlgebraicGeometry
