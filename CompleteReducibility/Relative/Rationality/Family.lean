/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Rationality.Cocharacters
import AlgGroups.Structure.Rationality.Points
import CompleteReducibility.Relative.Parabolics.LeviWitness

/-!
# Rational relative complete reducibility

F is a ground field and k a geometric extension. K is a closed subgroup
of the geometric fibre. The definition and cocharacter test are kept separate.
Only the testing parabolics and the Levi witnesses have rationality
conditions. H can be any subgroup of geometric points.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

variable {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))} {c : Cocharacter k (Spec[k] (k ⊗[F] A₀))} {g : (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

section Definitions

variable (F) (K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀)))

/-- Relative complete reducibility with rationality expressed by vanishing ideals. -/
def IsRelativelyGCompletelyReducibleOver (H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))) : Prop :=
  ∀ P, IsRelativeRParabolic k (k ⊗[F] A₀) K P → IsDefinedOver F P → H ≤ P →
    ∃ c : Cocharacter k K.carrier, P = dynamicParabolic k (k ⊗[F] A₀) (K.cocharacter k c) ∧
      IsDefinedOver F (dynamicLevi k (k ⊗[F] A₀) (K.cocharacter k c)) ∧
      H ≤ dynamicLevi k (k ⊗[F] A₀) (K.cocharacter k c)

/-- Irreducibility excludes proper parabolics only. -/
def IsRelativelyGIrreducibleOver (H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))) : Prop :=
  ∀ P, IsRelativeRParabolic k (k ⊗[F] A₀) K P → IsDefinedOver F P → H ≤ P → P = ⊤

/-- The family of parabolics given by cocharacters over F, including G. -/
def IsRationalParabolic (P : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))) : Prop :=
  ∃ c : Cocharacter k (Spec[k] (k ⊗[F] A₀)), RationalIn F K c ∧ P = dynamicParabolic k (k ⊗[F] A₀) c

/-- A rational cocharacter witness at P. -/
def RationalWitness (P H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))) : Prop :=
  ∃ c : Cocharacter k (Spec[k] (k ⊗[F] A₀)), RationalIn F K c ∧ P = dynamicParabolic k (k ⊗[F] A₀) c ∧ H ≤ dynamicLevi k (k ⊗[F] A₀) c

/-- The rational cocharacter test. -/
def RelativeCocharacterCriterionOver (H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))) : Prop :=
  ∀ P, IsRationalParabolic F K P → H ≤ P → RationalWitness F K P H

/-- The corresponding rational irreducibility test. -/
def RelativeIrreducibleCriterionOver (H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))) : Prop :=
  ∀ P, IsRationalParabolic F K P → H ≤ P → P = ⊤

/-- Two signs of the same rational cocharacter of K. -/
def RationalPartner (P Q : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))) : Prop :=
  ∃ c : Cocharacter k (Spec[k] (k ⊗[F] A₀)), RationalIn F K c ∧ P = dynamicParabolic k (k ⊗[F] A₀) c ∧ Q = dynamicParabolic k (k ⊗[F] A₀) c.neg

end Definitions

variable {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))} {c : Cocharacter k (Spec[k] (k ⊗[F] A₀))}
  {P Q H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

theorem IsRationalParabolic.geometric (h : IsRationalParabolic F K P) :
    IsRelativeRParabolic k (k ⊗[F] A₀) K P := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨d, rfl⟩ := hc.lift
  exact ⟨d, rfl⟩

theorem RationalPartner.geometric (h : RationalPartner F K P Q) :
    IsRelativeParabolicPartner k (k ⊗[F] A₀) K P Q := by
  obtain ⟨c, hc, rfl, rfl⟩ := h
  obtain ⟨d, rfl⟩ := hc.lift
  exact ⟨d, rfl, rfl⟩

theorem RationalWitness.parabolic (h : RationalWitness F K P H) :
    IsRationalParabolic F K P := by
  obtain ⟨c, hc, he, -⟩ := h
  exact ⟨c, hc, he⟩

theorem RationalWitness.geometric (h : RationalWitness F K P H) :
    HasRelativeLeviContaining k (k ⊗[F] A₀) K P H := by
  obtain ⟨c, hc, he, hl⟩ := h
  obtain ⟨d, rfl⟩ := hc.lift
  exact ⟨d, he, hl⟩

theorem RationalWitness.le (h : RationalWitness F K P H) : H ≤ P := h.geometric.le

theorem rationalWitness_iff_exists_partner (hp : H ≤ P) :
    RationalWitness F K P H ↔ ∃ Q, RationalPartner F K P Q ∧ H ≤ Q := by
  constructor
  · rintro ⟨c, hc, he, hl⟩
    exact ⟨_, ⟨c, hc, he, rfl⟩, ((le_dynamicLevi_iff c).mp hl).2⟩
  · rintro ⟨_, ⟨c, hc, rfl, rfl⟩, hq⟩
    exact ⟨c, hc, rfl, (le_dynamicLevi_iff c).mpr ⟨hp, hq⟩⟩

variable [IsAlgClosed k] [Algebra.FiniteType F A₀] [_root_.IsReduced (k ⊗[F] A₀)]

theorem IsRationalParabolic.defined (h : IsRationalParabolic F K P) : IsDefinedOver F P := by
  obtain ⟨c, hc, rfl⟩ := h
  exact hc.1.parabolic

theorem IsRelativelyGIrreducibleOver.criterion (h : IsRelativelyGIrreducibleOver F K H) :
    RelativeIrreducibleCriterionOver F K H :=
  fun P hp => h P hp.geometric hp.defined

end AlgebraicGeometry.GroupScheme
