import Papers.OnRelativeCompleteReducibility.Examples.RealForms.RealGLGeometry

/-! # Transport the geometric parabolic and Levi predicates to a real model -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct ComplexConjugate

namespace AlgebraicGeometry.GroupScheme.RealForm

variable {R A : Type} [CommRing R] [CommRing A]

variable [HopfAlgebra ℝ R] [HopfAlgebra ℂ A]

noncomputable def transfer (e : (ℂ ⊗[ℝ] R) ≃ₐc[ℂ] A) :
    Subgroup (Points (Spec[ℂ] A) (baseSpec ℂ)) ≃o Subgroup (Points (Spec[ℂ] (ℂ ⊗[ℝ] R)) (baseSpec ℂ)) :=
  (Spec.mapMulEquiv.symm.trans (identifyEquiv e)).mapSubgroup

variable (e : (ℂ ⊗[ℝ] R) ≃ₐc[ℂ] A) {P Q : Subgroup (Points (Spec[ℂ] A) (baseSpec ℂ))}

theorem mem_transfer (x : CPoint A) : identify e x ∈ transfer e P ↔ Spec.mapMulEquiv x ∈ P := by
  change identifyEquiv e x ∈ (Spec.mapMulEquiv.symm.trans (identifyEquiv e)).mapSubgroup P ↔ _
  rw [MulEquiv.mapSubgroup_apply, Subgroup.map_equiv_eq_comap_symm, Subgroup.mem_comap]
  simp

theorem transfer_parabolic (d : Cocharacter ℂ (Spec[ℂ] A)) :
    transfer e (dynamicParabolic ℂ A d) =
      dynamicParabolic ℂ (ℂ ⊗[ℝ] R) (cocharPush e.toBialgHom d) := by
  ext z
  obtain ⟨x, rfl⟩ := identify_surjective e z
  rw [mem_transfer, identify_mem_parabolic]

theorem transfer_levi (d : Cocharacter ℂ (Spec[ℂ] A)) :
    transfer e (dynamicLevi ℂ A d) =
      dynamicLevi ℂ (ℂ ⊗[ℝ] R) (cocharPush e.toBialgHom d) := by
  ext z
  obtain ⟨x, rfl⟩ := identify_surjective e z
  rw [mem_transfer, identify_mem_levi]

theorem transfer_isRParabolic :
    IsRParabolic ℂ (ℂ ⊗[ℝ] R) (transfer e P) ↔ IsRParabolic ℂ A P := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨d, rfl⟩ := exists_push e c
    exact ⟨d, (transfer e).injective (hc.trans (transfer_parabolic e d).symm)⟩
  · rintro ⟨d, rfl⟩
    exact ⟨_, transfer_parabolic e d⟩

theorem transfer_isRLevi :
    IsRLevi ℂ (ℂ ⊗[ℝ] R) (transfer e P) ↔ IsRLevi ℂ A P := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨d, rfl⟩ := exists_push e c
    exact ⟨d, (transfer e).injective (hc.trans (transfer_levi e d).symm)⟩
  · rintro ⟨d, rfl⟩
    exact ⟨_, transfer_levi e d⟩

theorem transfer_isRLeviOf :
    IsRLeviOf ℂ (ℂ ⊗[ℝ] R) (transfer e P) (transfer e Q) ↔ IsRLeviOf ℂ A P Q := by
  constructor
  · rintro ⟨c, hq, hp⟩
    obtain ⟨d, rfl⟩ := exists_push e c
    exact ⟨d, (transfer e).injective (hq.trans (transfer_parabolic e d).symm),
      (transfer e).injective (hp.trans (transfer_levi e d).symm)⟩
  · rintro ⟨d, rfl, rfl⟩
    exact ⟨_, transfer_parabolic e d, transfer_levi e d⟩

end AlgebraicGeometry.GroupScheme.RealForm
