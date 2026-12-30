import Papers.OnRelativeCompleteReducibility.Parabolics.Products.AffineProductDynamics
import Papers.OnRelativeCompleteReducibility.Examples.RealForms.RealGLConjugation
import Papers.OnRelativeCompleteReducibility.Examples.RealForms.RealTransport

/-! # Geometric parabolics in the real model of the exchanged product -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct ComplexConjugate

namespace AlgebraicGeometry.GroupScheme.RealForm

variable {R A : Type} [CommRing R] [CommRing A]

variable [HopfAlgebra ℝ R] [HopfAlgebra ℂ A]

/-- The scalar extension has all the complex points of the original group. -/
noncomputable def identifyEquiv (e : (ℂ ⊗[ℝ] R) ≃ₐc[ℂ] A) : CPoint A ≃* (Points (Spec[ℂ] (ℂ ⊗[ℝ] R)) (baseSpec ℂ)) :=
  MulEquiv.ofBijective (identify e) ⟨by
    intro x y h
    have h' := (Spec.mapMulEquiv (R := ℂ) (S := (ℂ ⊗[ℝ] R)) (T := ℂ)).injective h
    apply WithConv.ofConv_injective
    apply AlgHom.ext
    intro a
    obtain ⟨b, rfl⟩ := e.surjective a
    exact AlgHom.congr_fun (congrArg WithConv.ofConv h') b, identify_surjective e⟩

end AlgebraicGeometry.GroupScheme.RealForm

open CategoryTheory AlgebraicGeometry WithConv Matrix
open scoped MonoidalCategory MonObj TensorProduct ComplexConjugate

namespace AlgebraicGeometry.GroupScheme.RealForm.WeilGL

variable {n : ℕ}

variable {R : Type} [CommRing R] [HopfAlgebra ℝ R] {e : (ℂ ⊗[ℝ] R) ≃ₐc[ℂ] Coord n}
  {P Q : Subgroup (Pt n)} {U V : Subgroup (Points (Spec[ℂ] (ℂ ⊗[ℝ] R)) (baseSpec ℂ))}

noncomputable def coordinates (e : (ℂ ⊗[ℝ] R) ≃ₐc[ℂ] Coord n) : (Points (Spec[ℂ] (ℂ ⊗[ℝ] R)) (baseSpec ℂ)) ≃* Pt n × Pt n :=
  (identifyEquiv e).symm.trans (components n)

noncomputable def product (e : (ℂ ⊗[ℝ] R) ≃ₐc[ℂ] Coord n) (P Q : Subgroup (Pt n)) : Subgroup (Points (Spec[ℂ] (ℂ ⊗[ℝ] R)) (baseSpec ℂ)) :=
  (P.prod Q).comap (coordinates e).toMonoidHom

theorem mem_product (x : CPoint (Coord n)) :
    identify e x ∈ product e P Q ↔ (components n x).1 ∈ P ∧ (components n x).2 ∈ Q := by
  change components n ((identifyEquiv e).symm (identifyEquiv e x)) ∈ P.prod Q ↔ _
  rw [MulEquiv.symm_apply_apply, Subgroup.mem_prod]

theorem product_le_iff {P' Q' : Subgroup (Pt n)} :
    product e P Q ≤ product e P' Q' ↔ P ≤ P' ∧ Q ≤ Q' := by
  rw [product, product, Subgroup.comap_le_comap_of_surjective
    (show Function.Surjective (coordinates e).toMonoidHom from (coordinates e).surjective)]
  exact ⟨fun h => ⟨fun x hx => (h (x := (x, 1)) ⟨hx, Q.one_mem⟩).1,
    fun y hy => (h (x := (1, y)) ⟨P.one_mem, hy⟩).2⟩,
    fun h _ hx => ⟨h.1 hx.1, h.2 hx.2⟩⟩

theorem product_top : product e ⊤ ⊤ = ⊤ := by
  rw [product, Subgroup.top_prod_top, Subgroup.comap_top]

theorem product_eq_top_iff : product e P Q = ⊤ ↔ P = ⊤ ∧ Q = ⊤ := by
  rw [← top_le_iff, ← product_top (e := e), product_le_iff, top_le_iff, top_le_iff]

theorem product_parabolic (c d : Cocharacter ℂ (Spec[ℂ] (D n))) :
    product e (dynamicParabolic ℂ _ c) (dynamicParabolic ℂ _ d) =
      dynamicParabolic ℂ (ℂ ⊗[ℝ] R) (cocharPush e.toBialgHom
        (AffineProduct.cocharacter (A := D n) (B := D n) c d)) := by
  ext y
  obtain ⟨x, rfl⟩ := identify_surjective e y
  rw [mem_product, identify_mem_parabolic, mem_dynamicParabolic_mapMulEquiv_iff,
    AffineProduct.mem_parSubgroup_iff, components_apply]
  exact and_congr (mem_dynamicParabolic_mapMulEquiv_iff _ _ c _)
    (mem_dynamicParabolic_mapMulEquiv_iff _ _ d _)

theorem geometric_iff (e : (ℂ ⊗[ℝ] R) ≃ₐc[ℂ] Coord n) :
    IsRParabolic ℂ (ℂ ⊗[ℝ] R) U ↔
      ∃ P Q, IsRParabolic ℂ (D n) P ∧ IsRParabolic ℂ (D n) Q ∧ U = product e P Q := by
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨d, rfl⟩ := exists_push e c
    refine ⟨_, _, ⟨cocharPush (AffineProduct.fst ℂ (D n) (D n)) d, rfl⟩,
      ⟨cocharPush (AffineProduct.snd ℂ (D n) (D n)) d, rfl⟩, ?_⟩
    rw [product_parabolic, AffineProduct.eta]
  · rintro ⟨_, _, ⟨c, rfl⟩, ⟨d, rfl⟩, rfl⟩
    exact ⟨_, product_parabolic c d⟩

end AlgebraicGeometry.GroupScheme.RealForm.WeilGL
