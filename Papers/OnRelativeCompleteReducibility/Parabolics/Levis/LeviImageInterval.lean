import Papers.OnRelativeCompleteReducibility.Parabolics.Levis.LeviImage
import CompleteReducibility.UnipotentConjugacy

/-! # The interval of subgroups between U(c) and P(c) -/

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

variable [IsAlgClosed k] {c : Cocharacter k (Spec[k] A)}
  {H : Subgroup (Points (Spec[k] A) (baseSpec k))}

/-- Minimality is unchanged on passing to the image, for *any*
subfamily of parabolics. Only the unipotent order is used. -/
theorem minimal_overgroup_iff_leviImage (hG : IsReductive k (Spec[k] A))
    {p : Subgroup (Points (Spec[k] A) (baseSpec k)) → Prop}
    (hp : ∀ P, p P → IsRParabolic k A P) (hh : H ≤ dynamicParabolic k A c) :
    Minimal (fun Q => p Q ∧ H ≤ Q) (dynamicParabolic k A c) ↔
    Minimal (fun Q => p Q ∧ leviImage c H ≤ Q) (dynamicParabolic k A c) := by
  have he {Q} (hq : p Q) (hl : Q ≤ dynamicParabolic k A c) :
      leviImage c H ≤ Q ↔ H ≤ Q := by
    obtain ⟨d, rfl⟩ := hp Q hq
    exact leviImage_le_iff_of_unipotent_le hh (BMR.dynamicUnipotent_le_of_dynamicParabolic_le hG _ _ hl)
  constructor
  · intro h
    exact ⟨⟨h.prop.1, (leviImage_le c H).trans (dynamicLevi_le_dynamicParabolic _ _ _)⟩,
      fun _ hq hl => h.2 ⟨hq.1, (he hq.1 hl).mp hq.2⟩ hl⟩
  · intro h
    exact ⟨⟨h.prop.1, hh⟩, fun _ hq hl => h.2 ⟨hq.1, (he hq.1 hl).mpr hq.2⟩ hl⟩

end Field

end AlgebraicGeometry.GroupScheme
