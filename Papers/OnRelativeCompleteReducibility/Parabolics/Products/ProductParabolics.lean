import Papers.OnRelativeCompleteReducibility.Parabolics.Products.ProductProjections

/-! # Parabolics and Levi subgroups of an internal direct product -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {R : Type u} [CommRing R] {A : Type u} [CommRing A] [HopfAlgebra R A]
  {p q : Spec[R] A ⟶ Spec[R] A} [IsMonHom p] [IsMonHom q]
  {K L M : ClosedSubgroupScheme (Spec[R] A)}
  {H : Subgroup (Points (Spec[R] A) (baseSpec R))}

/-- Covariance of the parabolic test under a group homomorphism. -/
lemma mem_dynamicParabolic_map_of_mem {B : Type u} [CommRing B] [HopfAlgebra R B]
    (f : Spec[R] A ⟶ Spec[R] B) [IsMonHom f] {c : Cocharacter R (Spec[R] A)}
    {x : Points (Spec[R] A) (baseSpec R)} (hx : x ∈ dynamicParabolic R A c) :
    homPoints f _ x ∈ dynamicParabolic R B (Cocharacter.map R f c) := by
  obtain ⟨y, hy⟩ := hx
  refine ⟨y ≫ f, ?_⟩
  change gmToA1 R ≫ y ≫ f = (c.hom ≫ f) * (gmProj R ≫ x ≫ f) * (c.hom ≫ f)⁻¹
  change gmToA1 R ≫ y = c.hom * (gmProj R ≫ x) * c.hom⁻¹ at hy
  rw [← Category.assoc, hy, ← homPoints_apply, map_mul, map_mul, map_inv,
    homPoints_apply, homPoints_apply, Category.assoc]

namespace ProductProjections

variable (h : ProductProjections p q)
include h

lemma other_mem_levi (c : Cocharacter R (Spec[R] A))
    (x : Points (Spec[R] A) (baseSpec R)) :
    homPoints q _ x ∈ dynamicLevi R A (Cocharacter.map R p c) := by
  have he : gmProjPointsHom R A (homPoints q _ x) = homPoints q _ (gmProjPointsHom R A x) :=
    (Category.assoc (gmProj R) x q).symm
  rw [mem_dynamicLevi_iff, conjOrbitHom, MonoidHom.coe_mk, OneHom.coe_mk, he]
  change homPoints p _ c.hom * _ * (homPoints p _ c.hom)⁻¹ = _
  rw [(h.commute _ _).eq, mul_inv_cancel_right]

lemma mem_projected (c : Cocharacter R (Spec[R] A)) (x : Points (Spec[R] A) (baseSpec R)) :
    x ∈ dynamicParabolic R A (Cocharacter.map R p c) ↔
      homPoints p _ x ∈ dynamicParabolic R A c := by
  have he : conjOrbitHom R A c (homPoints p _ x) =
      conjOrbitHom R A (Cocharacter.map R p c) (homPoints p _ x) := by
    let y := gmProjPointsHom R A x
    have he : gmProjPointsHom R A (homPoints p _ x) = homPoints p _ y :=
      (Category.assoc (gmProj R) x p).symm
    change c.hom * gmProjPointsHom R A (homPoints p _ x) * c.hom⁻¹ =
      homPoints p _ c.hom * gmProjPointsHom R A (homPoints p _ x) * (homPoints p _ c.hom)⁻¹
    rw [he]
    calc
      _ = homPoints p _ c.hom * homPoints q _ c.hom * homPoints p _ y *
          (homPoints p _ c.hom * homPoints q _ c.hom)⁻¹ := by rw [h.decompose]
      _ = _ := by rw [mul_inv_rev, mul_assoc _ (homPoints q _ c.hom),
        (h.commute _ _).symm.eq, ← mul_assoc, ← mul_assoc, mul_inv_cancel_right]
  rw [mem_dynamicParabolic_iff _ _ c, he, ← mem_dynamicParabolic_iff]
  have hq := dynamicLevi_le_dynamicParabolic _ _ _ (h.other_mem_levi c x)
  constructor
  · intro hx
    have hh := (dynamicParabolic _ _ _).mul_mem hx ((dynamicParabolic _ _ _).inv_mem hq)
    rwa [show x * (homPoints q _ x)⁻¹ = homPoints p _ x from
      eq_mul_inv_of_mul_eq (h.decompose x) |>.symm] at hh
  · intro hx
    simpa only [h.decompose] using (dynamicParabolic _ _ _).mul_mem hx hq

lemma parabolic_eq_inf (c : Cocharacter R (Spec[R] A)) :
    dynamicParabolic R A c = dynamicParabolic R A (Cocharacter.map R p c) ⊓
      dynamicParabolic R A (Cocharacter.map R q c) := by
  ext x
  rw [Subgroup.mem_inf]
  constructor
  · intro hx
    rw [← h.decompose x]
    exact ⟨(dynamicParabolic _ _ _).mul_mem (mem_dynamicParabolic_map_of_mem p hx)
        (dynamicLevi_le_dynamicParabolic _ _ _ (h.other_mem_levi c x)),
      (dynamicParabolic _ _ _).mul_mem
        (dynamicLevi_le_dynamicParabolic _ _ _ (h.symm.other_mem_levi c x))
        (mem_dynamicParabolic_map_of_mem q hx)⟩
  · rw [h.mem_projected, h.symm.mem_projected]
    rintro ⟨hp,hq⟩
    simpa only [h.decompose] using (dynamicParabolic _ _ _).mul_mem hp hq

lemma levi_eq_inf (c : Cocharacter R (Spec[R] A)) :
    dynamicLevi R A c = dynamicLevi R A (Cocharacter.map R p c) ⊓
      dynamicLevi R A (Cocharacter.map R q c) := by
  rw [← dynamicParabolic_inter_neg, h.parabolic_eq_inf c, h.parabolic_eq_inf c.neg,
    Cocharacter.map_neg, Cocharacter.map_neg, ← dynamicParabolic_inter_neg,
    ← dynamicParabolic_inter_neg]
  ac_rfl

end ProductProjections
end AlgebraicGeometry.GroupScheme
