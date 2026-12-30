import Papers.OnRelativeCompleteReducibility.Schemes.Morphisms.AffinePoints
import Papers.OnRelativeCompleteReducibility.Rationality.Descent.RelativeFiltrationDescent

/-! # Rational subgroups in scalar-extended quotients

Transport a vanishing ideal along a surjective coordinate map.
No density assumption on rational points is needed.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

section General

variable {A D : Type u} [CommRing A] [HopfAlgebra k A] [CommRing D] [HopfAlgebra k D]
  (f : A →ₐc[k] D) (hf : Function.Surjective f)
  {S : Subgroup (Points (Spec[k] A) (baseSpec k))}

include hf in
theorem vanishingIdeal_comap_affinePoints (hS : S ≤ (affinePoints (k := k) (A := A) (D := D) f).range) :
    vanishingIdeal k D (algPoints (k := k) (A := D) (S.comap (affinePoints (k := k) (A := A) (D := D) f))) =
      (vanishingIdeal k A (algPoints (A := A) S)).map f.toAlgHom.toRingHom := by
  ext x
  rw [Ideal.mem_map_iff_of_surjective f.toAlgHom.toRingHom hf]
  constructor
  · intro hx
    obtain ⟨y, rfl⟩ := hf x
    refine ⟨y, ?_, rfl⟩
    intro g hg
    obtain ⟨z, hz⟩ := hS hg
    obtain ⟨u, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := D) (T := k)).surjective z
    rw [affinePoints_apply] at hz
    have he : kPointsPullHom (k := k) f u = g := Spec.mapMulEquiv.injective hz
    rw [← he]
    apply hx u
    change affinePoints f (Spec.mapMulEquiv u) ∈ S
    rw [affinePoints_apply, he]
    exact hg
  · rintro ⟨y, hy, rfl⟩ u hu
    exact hy (kPointsPullHom (k := k) f u)
      (show Spec.mapMulEquiv _ ∈ S from (affinePoints_apply f u) ▸
        (show affinePoints f (Spec.mapMulEquiv u) ∈ S from hu))

theorem isZariskiClosedPoints_comap_affinePoints
    (hs : IsZariskiClosedPoints (algPoints (A := A) S)) :
    IsZariskiClosedPoints (algPoints (k := k) (A := D) (S.comap (affinePoints (k := k) (A := A) (D := D) f))) := by
  intro u hu
  change affinePoints f (Spec.mapMulEquiv u) ∈ S
  rw [affinePoints_apply]
  apply hs
  intro x hx
  refine hu (f x) ?_
  intro g hg
  apply hx (kPointsPullHom (k := k) f g)
  change Spec.mapMulEquiv _ ∈ S
  rw [← affinePoints_apply]
  exact hg

end General

variable {H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

theorem IsDefinedOver.comap_scalarQuotient (I : Ideal A₀) [I.IsHopfIdeal F]
    (hH : IsDefinedOver F H) (hle : H ≤ (affinePoints (A := (k ⊗[F] A₀)) (D := k ⊗[F] (A₀ ⧸ I)) (scalarQuotient F k I)).range) :
    IsDefinedOver (k := k) (A₀ := A₀ ⧸ I) F (H.comap (affinePoints (A := (k ⊗[F] A₀)) (D := k ⊗[F] (A₀ ⧸ I)) (scalarQuotient F k I))) := by
  obtain ⟨hs, J, hJ⟩ := hH
  refine ⟨isZariskiClosedPoints_comap_affinePoints (scalarQuotient F k I) hs, J.map (Ideal.Quotient.mk I), ?_⟩
  rw [vanishingIdeal_comap_affinePoints _ (scalarQuotient_surjective F k I) hle, hJ,
    Ideal.map_map, Ideal.map_map]
  apply congrArg (fun f : A₀ →+* (k ⊗[F] (A₀ ⧸ I)) => J.map f)
  exact RingHom.ext (fun a => scalarQuotient_tmul F k I 1 a)

theorem IsDefinedOver.preimage_scalarQuotient (I : Ideal A₀) [I.IsHopfIdeal F]
    {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))}
    (h : IsDefinedOver F (K.pointsSubgroup (baseSpec k) ⊓
      (affinePoints (A := (k ⊗[F] A₀)) (D := k ⊗[F] (A₀ ⧸ I)) (scalarQuotient F k I)).range)) :
    IsDefinedOver (k := k) (A₀ := A₀ ⧸ I) F ((K.preimage (scalarQuotient F k I)).pointsSubgroup (baseSpec k)) := by
  have hh := h.comap_scalarQuotient I inf_le_right
  rw [Subgroup.comap_inf, MonoidHom.comap_range_self, inf_top_eq] at hh
  rw [K.preimage_pointsSubgroup]
  exact hh

end AlgebraicGeometry.GroupScheme
