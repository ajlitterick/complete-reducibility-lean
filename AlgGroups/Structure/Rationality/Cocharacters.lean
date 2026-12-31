/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Dynamic.Units.Lifting
import AlgGroups.Structure.Dynamic.DefinedOver

/-! # Cocharacters defined over the ground field -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]


section Definitions

variable (F) (K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀)))

/-- A geometric cocharacter descending to F. -/
def RationalCochar (c : Cocharacter k (Spec[k] (k ⊗[F] A₀))) : Prop :=
  ∃ d : Cocharacter F (Spec[F] A₀), cocharExt k d = c

/-- A cocharacter over F with geometric image in K. -/
def RationalIn (c : Cocharacter k (Spec[k] (k ⊗[F] A₀))) : Prop :=
  RationalCochar F c ∧ c.hom ∈ K.pointsSubgroup (Gm k)

end Definitions

variable {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))} {c : Cocharacter k (Spec[k] (k ⊗[F] A₀))}
  {P Q H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

theorem RationalIn.lift (h : RationalIn F K c) :
    ∃ d : Cocharacter k K.carrier, K.cocharacter k d = c :=
  (K.exists_cocharacter_iff_hom_mem c).mpr h.2

variable [IsAlgClosed k] [Algebra.FiniteType F A₀] [_root_.IsReduced (k ⊗[F] A₀)]

theorem RationalCochar.parabolic (h : RationalCochar F c) :
    IsDefinedOver F (dynamicParabolic k (k ⊗[F] A₀) c) := by
  obtain ⟨d, rfl⟩ := h
  exact isDefinedOver_dynamicParabolic_cocharExt k d

theorem RationalCochar.levi (h : RationalCochar F c) :
    IsDefinedOver F (dynamicLevi k (k ⊗[F] A₀) c) := by
  obtain ⟨d, rfl⟩ := h
  exact isDefinedOver_dynamicLevi_cocharExt k d

end AlgebraicGeometry.GroupScheme
