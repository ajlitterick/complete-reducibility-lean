/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Levi.Image
import AlgGroups.Structure.Dynamic.LimitPoints

/-! # The subgroup interval of a Levi projection -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

section Ring

variable {R A : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A]
  {c d : Cocharacter R (Spec[R] A)}
  {H Q : Subgroup (Points (Spec[R] A) (baseSpec R))}

theorem sup_unipotent_inf_levi_sup_eq (hu : dynamicUnipotent R A c ≤ Q)
    (hp : Q ≤ dynamicParabolic R A c) :
    (Q ⊓ dynamicLevi R A c) ⊔ dynamicUnipotent R A c = Q := by
  have he := le_leviImage_sup_unipotent hp
  rw [leviImage_eq_inf hp, sup_eq_left.mpr hu] at he
  exact le_antisymm (sup_le inf_le_left hu) he

/-- Subgroup correspondence for the retraction of P(c) onto L(c).
This is independent of reductivity and of normality in L(c). -/
noncomputable def leviSubgroupInterval (c : Cocharacter R (Spec[R] A)) :
    Set.Iic (dynamicLevi R A c) ≃o Set.Icc (dynamicUnipotent R A c) (dynamicParabolic R A c) where
  toFun M := ⟨M.val ⊔ dynamicUnipotent R A c, le_sup_right,
    sup_le (M.property.trans (dynamicLevi_le_dynamicParabolic _ _ _))
      (dynamicUnipotent_le_dynamicParabolic _ _ _)⟩
  invFun S := ⟨S.val ⊓ dynamicLevi R A c, Set.mem_Iic.mpr inf_le_right⟩
  left_inv M := Subtype.ext (sup_dynamicUnipotent_inf_dynamicLevi c M.property)
  right_inv S := Subtype.ext (sup_unipotent_inf_levi_sup_eq S.property.1 S.property.2)
  map_rel_iff' {M N} := by
    change M.val ⊔ dynamicUnipotent R A c ≤ N.val ⊔ dynamicUnipotent R A c ↔ M.val ≤ N.val
    refine ⟨fun h => ?_, fun h => sup_le_sup_right h _⟩
    exact (le_inf (le_sup_left.trans h) M.property).trans
      (sup_dynamicUnipotent_inf_dynamicLevi c N.property).le

end Ring

section Field

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

/-- Compatibility with the public library's convolution-point image. -/
theorem leviImage_mapMulEquiv (c : Cocharacter k (Spec[k] A))
    (H : Subgroup (WithConv (A →ₐ[k] k))) :
    leviImage c (H.map Spec.mapMulEquiv.toMonoidHom) =
      (limitImage c H).map Spec.mapMulEquiv.toMonoidHom := by
  ext z
  constructor
  · rintro ⟨⟨_, hp⟩, ⟨x, hx, rfl⟩, rfl⟩
    let p : parSubgroup k k c := ⟨x, (mem_dynamicParabolic_mapMulEquiv_iff _ _ _ _).mp hp⟩
    exact ⟨_, ⟨p, hx, rfl⟩, mapMulEquiv_limitMapPoints c p⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨parToDynamicParabolic c x, ⟨x.val, hx, rfl⟩, (mapMulEquiv_limitMapPoints c x).symm⟩

end Field

end AlgebraicGeometry.GroupScheme
