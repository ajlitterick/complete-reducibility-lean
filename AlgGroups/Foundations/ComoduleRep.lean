/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Foundations.Representations
import Mathlib.RepresentationTheory.Basic

/-! # The representation of the group of points on a comodule -/

open AlgebraicGeometry


universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {V : Type*} [AddCommGroup V] [Module k V]

/-- The representation of the group of `k`-points on a comodule. -/
noncomputable def Comodule.rep (ρ : Comodule k A V) : Representation k (WithConv (A →ₐ[k] k)) V :=
  (LinearEquiv.automorphismGroup.toLinearMapMonoidHom (R := k) (M := V)).comp ρ.toAutHom

lemma Comodule.rep_apply (ρ : Comodule k A V) (g : WithConv (A →ₐ[k] k)) (v : V) :
    ρ.rep g v = ρ.toAutHom g v := rfl

end AlgebraicGeometry.GroupScheme
