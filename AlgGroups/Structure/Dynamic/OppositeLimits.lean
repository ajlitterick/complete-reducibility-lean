/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Dynamic.RParabolic

/-! # Opposite cocharacters and the Levi retraction -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {R : Type u} [CommRing R] {A : Type u} [CommRing A] [HopfAlgebra R A]
  {K : ClosedSubgroupScheme (Spec[R] A)}
  {H P Q : Subgroup (Points (Spec[R] A) (baseSpec R))}

/-- Containment in a dynamic Levi is equivalent to the two parabolic tests. -/
theorem le_dynamicLevi_iff (c : Cocharacter R (Spec[R] A)) :
    H ≤ dynamicLevi R A c ↔
      H ≤ dynamicParabolic R A c ∧ H ≤ dynamicParabolic R A c.neg := by
  rw [← dynamicParabolic_inter_neg, le_inf_iff]

/-- Negation is precomposition on the source, so it commutes with any pushforward. -/
theorem Cocharacter.map_neg (R : Type u) [CommRing R]
    {G G' : Over (Spec ↧R)} [GrpObj G] [GrpObj G']
    (φ : G ⟶ G') [IsMonHom φ] (c : Cocharacter R G) :
    Cocharacter.map R φ c.neg = (Cocharacter.map R φ c).neg := rfl

@[simp]
theorem ClosedSubgroupScheme.cocharacter_neg (R : Type u) [CommRing R]
    {G : Over (Spec ↧R)} [GrpObj G] (K : ClosedSubgroupScheme G) (c : Cocharacter R K.carrier) :
    K.cocharacter R c.neg = (K.cocharacter R c).neg :=
  Cocharacter.map_neg R K.incl c

/-- Inversion on the multiplicative group is involutive over any commutative ring. -/
theorem gmInv_comp_gmInv (R : Type u) [CommRing R] :
    gmInv R ≫ gmInv R = 𝟙 (Gm R) := by
  have he : (GmHopf.powAlgHom R (-1)).comp (GmHopf.powAlgHom R (-1)) =
      AlgHom.id R (GmHopf R) := by
    apply GmHopf.algHom_ext R
    rw [AlgHom.comp_apply, GmHopf.powAlgHom_T_one]
    exact powAlgHom_neg_one_single R (-1) 1
  ext1
  change Spec.map (CommRingCat.ofHom (GmHopf.powAlgHom R (-1)).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (GmHopf.powAlgHom R (-1)).toRingHom) = 𝟙 _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact (congrArg (fun f : GmHopf R →ₐ[R] GmHopf R =>
    Spec.map (CommRingCat.ofHom f.toRingHom)) he).trans (Spec.map_id _)

/-- The double negative identity for cocharacters of any group scheme over R. -/
theorem Cocharacter.neg_involutive (R : Type u) [CommRing R]
    {G : Over (Spec ↧R)} [GrpObj G] : Function.Involutive (Cocharacter.neg R (G := G)) := by
  intro c
  apply Cocharacter.ext
  change gmInv R ≫ gmInv R ≫ c.hom = c.hom
  rw [← Category.assoc, gmInv_comp_gmInv, Category.id_comp]

/-- On the Levi the limit is the original point. -/
theorem limitMap_eq_self_of_mem_dynamicLevi (c : Cocharacter R (Spec[R] A))
    (x : dynamicParabolic R A c) (hl : x.val ∈ dynamicLevi R A c) :
    limitMap R A c x = x.val :=
  congrArg Subtype.val (limitRetract_of_mem_levi R A c ⟨x.val, hl⟩)

/-- The unipotent factor of x obtained from the limit retraction. -/
theorem inv_limitMap_mul_mem_dynamicUnipotent (c : Cocharacter R (Spec[R] A))
    (x : dynamicParabolic R A c) :
    (limitMap R A c x)⁻¹ * x.val ∈ dynamicUnipotent R A c := by
  have hl := limitMap_mem_dynamicLevi R A c x
  let y : dynamicParabolic R A c :=
    ⟨limitMap R A c x, dynamicLevi_le_dynamicParabolic R A c hl⟩
  refine (mem_dynamicUnipotent_iff R A c _).mpr ⟨(y⁻¹ * x).property, ?_⟩
  change limitMap R A c (y⁻¹ * x) = 1
  rw [map_mul, map_inv, limitMap_eq_self_of_mem_dynamicLevi c y hl]
  exact inv_mul_cancel _

/-- A criterion for fitting an intersection into a particular Levi. For arbitrary
Q it is enough that the limit stays in Q and the kernel meets Q trivially.
This splits the geometric step into two separate obligations. -/
theorem dynamicParabolic_inf_le_dynamicLevi_iff (c : Cocharacter R (Spec[R] A)) :
    dynamicParabolic R A c ⊓ Q ≤ dynamicLevi R A c ↔
      dynamicUnipotent R A c ⊓ Q = ⊥ ∧
      ∀ x : dynamicParabolic R A c, x.val ∈ Q → limitMap R A c x ∈ Q := by
  constructor
  · intro h
    constructor
    · apply bot_unique
      rintro g ⟨hu, hq⟩
      have hl := h (show g ∈ dynamicParabolic R A c ⊓ Q from
        ⟨dynamicUnipotent_le_dynamicParabolic R A c hu, hq⟩)
      rw [← dynamicLevi_inf_dynamicUnipotent R A c]
      exact ⟨hl, hu⟩
    · intro x hq
      have hl : x.val ∈ dynamicLevi R A c := h ⟨x.property, hq⟩
      rwa [limitMap_eq_self_of_mem_dynamicLevi c x hl]
  · rintro ⟨hu, hs⟩ g ⟨hp, hq⟩
    let x : dynamicParabolic R A c := ⟨g, hp⟩
    have h1 : (limitMap R A c x)⁻¹ * g ∈ dynamicUnipotent R A c ⊓ Q :=
      ⟨inv_limitMap_mul_mem_dynamicUnipotent c x, Q.mul_mem (Q.inv_mem (hs x hq)) hq⟩
    rw [hu, Subgroup.mem_bot, inv_mul_eq_one] at h1
    exact h1 ▸ limitMap_mem_dynamicLevi R A c x

/-- The Levi does not depend on the sign of the cocharacter. -/
theorem dynamicLevi_neg (c : Cocharacter R (Spec[R] A)) :
    dynamicLevi R A c.neg = dynamicLevi R A c := by
  rw [← dynamicParabolic_inter_neg, Cocharacter.neg_involutive R _, inf_comm,
    dynamicParabolic_inter_neg]

end AlgebraicGeometry.GroupScheme
