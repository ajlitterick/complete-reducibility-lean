/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Dynamic.Units.Evaluation
import AlgGroups.Structure.Dynamic.RParabolic
import AlgGroups.Foundations.SubgroupOrder

/-!
# Lifting cocharacters by closed immersion

For any group scheme G over a ring whose units separate powers,
membership in a closed subgroup can be tested on unit evaluations of
a cocharacter. No affine or finite type hypothesis on G is needed.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {R : Type u} [CommRing R] {G : Over (Spec ↧R)} [GrpObj G]

/-- Lifting a cocharacter is equivalent to lifting its underlying point.
The group law is automatic after composition with a monomorphism. -/
theorem ClosedSubgroupScheme.exists_cocharacter_iff_hom_mem
    (K : ClosedSubgroupScheme G) (c : Cocharacter R G) :
    (∃ d : Cocharacter R K.carrier, K.cocharacter R d = c) ↔ c.hom ∈ K.pointsSubgroup (Gm R) := by
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨d.hom, rfl⟩
  · rw [K.mem_pointsSubgroup_iff]
    rintro ⟨f, hf⟩
    have : IsMonHom f := {
      one_hom := by
        rw [← cancel_mono K.incl, Category.assoc, hf, IsMonHom.one_hom c.hom,
          IsMonHom.one_hom K.incl]
      mul_hom := by
        rw [← cancel_mono K.incl, Category.assoc, Category.assoc, hf,
          IsMonHom.mul_hom c.hom, IsMonHom.mul_hom K.incl,
          MonoidalCategory.tensorHom_comp_tensorHom_assoc, hf] }
    exact ⟨⟨f⟩, Cocharacter.ext R hf⟩

/-- Unit sections are schematically dense in the multiplicative group. -/
theorem eq_bot_of_unitSections (hs : UnitsSeparatePowers R) (I : (Gm R).left.IdealSheafData)
    (h : ∀ t : Rˣ, I ≤ (unitSection t).left.ker) : I = ⊥ := by
  have : IsAffine (Gm R).left := inferInstanceAs (IsAffine (Spec ↧(GmHopf R)))
  apply bot_unique
  apply Scheme.IdealSheafData.le_of_isAffine
  intro a ha
  change a = 0
  let e := Scheme.ΓSpecIso ↧(GmHopf R)
  apply e.commRingCatIsoToRingEquiv.injective
  change e.hom.hom a = e.hom.hom 0
  rw [map_zero]
  apply unitsSeparatePowers_iff_laurent_ext.mp hs
  intro t
  rw [map_zero]
  let f := CommRingCat.ofHom (evalUnitAlgHom t).toRingHom
  have ht := (unitSection t).left.ideal_ker_le _ (h t _ ha)
  change (Spec.map f).appTop.hom a = 0 at ht
  change (e.hom ≫ f).hom a = 0
  rw [← Scheme.ΓSpecIso_naturality]
  exact (congrArg (Scheme.ΓSpecIso ↧R).hom.hom ht).trans (map_zero _)

/-- A map from Gₘ into any scheme factors through a closed immersion
if every unit section factors through it. -/
theorem exists_lift_of_unitSections (hs : UnitsSeparatePowers R) {X Y : Scheme.{u}} (i : Y ⟶ X) [IsClosedImmersion i]
    (g : (Gm R).left ⟶ X)
    (h : ∀ t : Rˣ, ∃ y, y ≫ i = (unitSection t).left ≫ g) : ∃ z, z ≫ i = g := by
  have he : (pullback.fst g i).ker = ⊥ := by
    apply eq_bot_of_unitSections hs
    intro t
    obtain ⟨y, hy⟩ := h t
    have hh := Scheme.Hom.le_ker_comp (pullback.lift _ _ hy.symm) (pullback.fst g i)
    rwa [pullback.lift_fst] at hh
  have hi : (pullback.fst g i).ker ≤ Scheme.Hom.ker (𝟙 (Gm R).left) := he.le.trans bot_le
  refine ⟨IsClosedImmersion.lift _ _ hi ≫ pullback.snd g i, ?_⟩
  rw [Category.assoc, ← pullback.condition, ← Category.assoc, IsClosedImmersion.lift_fac,
    Category.id_comp]

/-- Pointwise membership in K on the units detects a lift to K.
G may be nonaffine. -/
theorem UnitsSeparatePowers.exists_cocharacter_iff_unitSections (hs : UnitsSeparatePowers R)
    (K : ClosedSubgroupScheme G) (c : Cocharacter R G) :
    (∃ d : Cocharacter R K.carrier, K.cocharacter R d = c) ↔
      ∀ t : Rˣ, mapPoints G (unitSection t) c.hom ∈ K.pointsSubgroup (baseSpec R) := by
  rw [K.exists_cocharacter_iff_hom_mem, K.mem_pointsSubgroup_iff]
  constructor
  · rintro ⟨f, hf⟩ t
    refine ⟨unitSection t ≫ f, ?_⟩
    exact (Category.assoc _ _ _).trans (congrArg (unitSection t ≫ ·) hf)
  · intro h
    obtain ⟨z, hz⟩ := exists_lift_of_unitSections hs K.incl.left c.hom.left fun t => by
      obtain ⟨y, hy⟩ := (K.mem_pointsSubgroup_iff _ _).mp (h t)
      exact ⟨y.left, congrArg CommaMorphism.left hy⟩
    let f : Gm R ⟶ K.carrier := Over.homMk z (by
      rw [← Over.w K.incl, ← Category.assoc, hz, Over.w])
    exact ⟨f, Over.OverMorphism.ext hz⟩

/-- In particular this works for every infinite field. -/
theorem ClosedSubgroupScheme.exists_cocharacter_iff_unitSections [IsDomain R] [Infinite Rˣ]
    (K : ClosedSubgroupScheme G) (c : Cocharacter R G) :
    (∃ d : Cocharacter R K.carrier, K.cocharacter R d = c) ↔
      ∀ t : Rˣ, mapPoints G (unitSection t) c.hom ∈ K.pointsSubgroup (baseSpec R) :=
  unitsSeparatePowers_of_infinite_units.exists_cocharacter_iff_unitSections K c

end AlgebraicGeometry.GroupScheme
