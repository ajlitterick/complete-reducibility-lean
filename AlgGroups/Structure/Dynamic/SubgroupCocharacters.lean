/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.RootDatum.Roots
import AlgGroups.Foundations.HopfPoints

/-! # Cocharacters of a closed affine subgroup -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  (J : Ideal A) [J.IsHopfIdeal k]

/-- The inclusion on cocharacters is composition with the closed immersion. -/
theorem cocharOfQuotient_hom (d : Cocharacter k (Spec[k] (A ⧸ J))) :
    (cocharOfQuotient J d).hom = d.hom ≫ (ClosedSubgroupScheme.ofHopfIdeal k A J).incl := by
  apply Over.OverMorphism.ext
  have hm {B : Type u} [CommRing B] [HopfAlgebra k B] (e : Cocharacter k (Spec[k] B)) :
      e.hom.left = Spec.map (CommRingCat.ofHom (cocharAlg k e).toRingHom) :=
    congrArg CommaMorphism.left (mapMulEquiv_cocharAlg k e).symm
  change (cocharOfQuotient J d).hom.left = d.hom.left ≫
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))
  rw [hm, hm]
  have he : CommRingCat.ofHom (cocharAlg k (cocharOfQuotient J d)).toRingHom =
      CommRingCat.ofHom (Ideal.Quotient.mk J) ≫
        CommRingCat.ofHom (cocharAlg k d).toRingHom := by
    apply ConcreteCategory.hom_ext
    intro a
    exact cocharAlg_cocharOfQuotient J d a
  exact (congrArg Spec.map he).trans (Spec.map_comp _ _)

theorem cocharOfQuotient_cocharRestrict (c : Cocharacter k (Spec[k] A))
    (hc : CocharFactorsThrough J c) : cocharOfQuotient J (cocharRestrict J c hc) = c := by
  have he : cocharAlg k (cocharOfQuotient J (cocharRestrict J c hc)) = cocharAlg k c := by
    ext a
    rw [cocharAlg_cocharOfQuotient, cocharAlg_cocharRestrict]
  apply Cocharacter.ext
  rw [← mapMulEquiv_cocharAlg, he, mapMulEquiv_cocharAlg]

/-- A cocharacter of G comes from the subgroup defined by J exactly
when its comorphism kills J. This tests the entire morphism over k. -/
theorem ClosedSubgroupScheme.exists_cocharacter_ofHopfIdeal_iff (c : Cocharacter k (Spec[k] A)) :
    (∃ d : Cocharacter k (ofHopfIdeal k A J).carrier, (ofHopfIdeal k A J).cocharacter k d = c) ↔
      CocharFactorsThrough J c := by
  have he (d : Cocharacter k (Spec[k] (A ⧸ J))) :
      (ofHopfIdeal k A J).cocharacter k d = cocharOfQuotient J d :=
    Cocharacter.ext k (cocharOfQuotient_hom J d).symm
  constructor
  · rintro ⟨d, rfl⟩
    exact (he d).symm ▸ cocharFactorsThrough_cocharOfQuotient_self J d
  · intro h
    exact ⟨_, (he _).trans (cocharOfQuotient_cocharRestrict J c h)⟩

end AlgebraicGeometry.GroupScheme
