import CompleteReducibility.ParabolicOverSubfield
import Papers.OnRelativeCompleteReducibility.Parabolics.InsideSubgroup
import Papers.OnRelativeCompleteReducibility.Parabolics.Reconstruction

/-!
# Rational relative complete reducibility

F is a ground field and k a geometric extension. K is a closed subgroup
of the geometric fibre. The two formulations of §5 are kept separate.
Only the testing parabolics and the Levi witnesses have rationality
conditions. H can be any subgroup of geometric points.
-/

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

/-- Definition 5.1, with rationality expressed by vanishing ideals. -/
def IsRelativelyGCompletelyReducibleOver (H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))) : Prop :=
  ∀ P, IsRelativeRParabolic k (k ⊗[F] A₀) K P → IsDefinedOver F P → H ≤ P →
    ∃ c : Cocharacter k K.carrier, P = dynamicParabolic k (k ⊗[F] A₀) (K.cocharacter k c) ∧
      IsDefinedOver F (dynamicLevi k (k ⊗[F] A₀) (K.cocharacter k c)) ∧
      H ≤ dynamicLevi k (k ⊗[F] A₀) (K.cocharacter k c)

/-- Irreducibility excludes proper parabolics only. -/
def IsRelativelyGIrreducibleOver (H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))) : Prop :=
  ∀ P, IsRelativeRParabolic k (k ⊗[F] A₀) K P → IsDefinedOver F P → H ≤ P → P = ⊤

/-- The family of §5 given by cocharacters over F, including G. -/
def IsRationalParabolic (P : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))) : Prop :=
  ∃ c : Cocharacter k (Spec[k] (k ⊗[F] A₀)), RationalIn F K c ∧ P = dynamicParabolic k (k ⊗[F] A₀) c

/-- A rational cocharacter witness at P. -/
def RationalWitness (P H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))) : Prop :=
  ∃ c : Cocharacter k (Spec[k] (k ⊗[F] A₀)), RationalIn F K c ∧ P = dynamicParabolic k (k ⊗[F] A₀) c ∧ H ≤ dynamicLevi k (k ⊗[F] A₀) c

/-- The cocharacter test in Remark 5.2. -/
def RelativeCocharacterCriterionOver (H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))) : Prop :=
  ∀ P, IsRationalParabolic F K P → H ≤ P → RationalWitness F K P H

/-- The analogous irreducibility test in Remark 5.2. -/
def RelativeIrreducibleCriterionOver (H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))) : Prop :=
  ∀ P, IsRationalParabolic F K P → H ≤ P → P = ⊤

/-- Two signs of the same rational cocharacter of K. -/
def RationalPartner (P Q : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))) : Prop :=
  ∃ c : Cocharacter k (Spec[k] (k ⊗[F] A₀)), RationalIn F K c ∧ P = dynamicParabolic k (k ⊗[F] A₀) c ∧ Q = dynamicParabolic k (k ⊗[F] A₀) c.neg

end Definitions

variable {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))} {c : Cocharacter k (Spec[k] (k ⊗[F] A₀))}
  {P Q H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

theorem RationalIn.lift (h : RationalIn F K c) :
    ∃ d : Cocharacter k K.carrier, K.cocharacter k d = c :=
  (K.exists_cocharacter_iff_hom_mem c).mpr h.2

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

theorem RationalCochar.parabolic (h : RationalCochar F c) :
    IsDefinedOver F (dynamicParabolic k (k ⊗[F] A₀) c) := by
  obtain ⟨d, rfl⟩ := h
  exact isDefinedOver_dynamicParabolic_cocharExt k d

theorem RationalCochar.levi (h : RationalCochar F c) :
    IsDefinedOver F (dynamicLevi k (k ⊗[F] A₀) c) := by
  obtain ⟨d, rfl⟩ := h
  exact isDefinedOver_dynamicLevi_cocharExt k d

theorem IsRationalParabolic.defined (h : IsRationalParabolic F K P) : IsDefinedOver F P := by
  obtain ⟨c, hc, rfl⟩ := h
  exact hc.1.parabolic

theorem IsRelativelyGIrreducibleOver.criterion (h : IsRelativelyGIrreducibleOver F K H) :
    RelativeIrreducibleCriterionOver F K H :=
  fun P hp => h P hp.geometric hp.defined

end AlgebraicGeometry.GroupScheme
