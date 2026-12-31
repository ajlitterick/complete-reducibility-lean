/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.Relative.Parabolics.Family
import AlgGroups.Structure.Dynamic.LimitSubgroups

/-! # Relative Levi witnesses and their conjugators -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

section General

variable {R : Type u} [CommRing R] {A : Type u} [CommRing A] [HopfAlgebra R A]
  {K : ClosedSubgroupScheme (Spec[R] A)}
  {P H : Subgroup (Points (Spec[R] A) (baseSpec R))}

/-- A Levi of P, obtained from a cocharacter of K, contains H. -/
def HasRelativeLeviContaining (R : Type u) [CommRing R] (A : Type u) [CommRing A] [HopfAlgebra R A]
    (K : ClosedSubgroupScheme (Spec[R] A)) (P H : Subgroup (Points (Spec[R] A) (baseSpec R))) :
    Prop :=
  ∃ c : Cocharacter R K.carrier, P = dynamicParabolic R A (K.cocharacter R c) ∧
    H ≤ dynamicLevi R A (K.cocharacter R c)

theorem HasRelativeLeviContaining.isRelativeRParabolic
    (h : HasRelativeLeviContaining R A K P H) : IsRelativeRParabolic R A K P := by
  obtain ⟨c, he, -⟩ := h
  exact ⟨c, he⟩

theorem HasRelativeLeviContaining.le (h : HasRelativeLeviContaining R A K P H) : H ≤ P := by
  obtain ⟨c, rfl, hl⟩ := h
  exact hl.trans (dynamicLevi_le_dynamicParabolic R A _)

theorem top_hasRelativeLeviContaining : HasRelativeLeviContaining R A K ⊤ H := by
  refine ⟨trivialCocharacter R K.carrier, ?_, ?_⟩
  · rw [K.cocharacter_trivial, dynamicParabolic_trivial]
  · rw [K.cocharacter_trivial, dynamicLevi_trivial]
    exact le_top

theorem hasRelativeLeviContaining_iff_exists_partner (hp : H ≤ P) :
    HasRelativeLeviContaining R A K P H ↔
      ∃ Q, IsRelativeParabolicPartner R A K P Q ∧ H ≤ Q := by
  constructor
  · rintro ⟨c, he, hl⟩
    exact ⟨_, ⟨c, he, rfl⟩, ((le_dynamicLevi_iff _).mp hl).2⟩
  · rintro ⟨Q, ⟨c, rfl, rfl⟩, hq⟩
    exact ⟨c, rfl, (le_dynamicLevi_iff _).mpr ⟨hp, hq⟩⟩

/-- The conjugator can be any point of P in K. -/
theorem hasRelativeLeviContaining_of_conj (c : Cocharacter R K.carrier)
    {g : Points (Spec[R] A) (baseSpec R)} (hg : g ∈ K.pointsSubgroup (baseSpec R))
    (hp : g ∈ dynamicParabolic R A (K.cocharacter R c))
    (hl : ∀ x ∈ H, g⁻¹ * x * g ∈ dynamicLevi R A (K.cocharacter R c)) :
    HasRelativeLeviContaining R A K (dynamicParabolic R A (K.cocharacter R c)) H := by
  obtain ⟨y, rfl⟩ := hg
  refine ⟨Cocharacter.conj R ((baseSpecIsoUnit R).inv ≫ y) c, ?_, ?_⟩
  · rw [cocharacter_conj_point]
    exact (dynamicParabolic_conj_of_mem R A _ hp).symm
  · rw [cocharacter_conj_point]
    exact fun x hx => (mem_dynamicLevi_conj_iff R A _ _ x).mpr (hl x hx)

end General

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {H P Q S : Subgroup (Points (Spec[k] A) (baseSpec k))}

/-- On H, an allowed Levi witness realises the limit along any other
representative of its parabolic by one conjugation inside K. -/
theorem HasRelativeLeviContaining.exists_conjugator (hG : IsReductive k (Spec[k] A))
    {c : Cocharacter k K.carrier}
    (h : HasRelativeLeviContaining k A K (dynamicParabolic k A (K.cocharacter k c)) H) :
    ∃ u ∈ K.pointsSubgroup (baseSpec k), u ∈ dynamicUnipotent k A (K.cocharacter k c) ∧
      ∀ x ∈ H, u⁻¹ * x * u ∈ dynamicLevi k A (K.cocharacter k c) := by
  obtain ⟨d, he, hl⟩ := h
  obtain ⟨u, hu, hL⟩ := leviConjugacy_of_isReductive hG K c d he
  refine ⟨u ≫ K.incl, ⟨u, rfl⟩, hu, fun x hx => ?_⟩
  rw [← mem_dynamicLevi_conj_iff, hL]
  exact hl hx

end AlgebraicGeometry.GroupScheme
