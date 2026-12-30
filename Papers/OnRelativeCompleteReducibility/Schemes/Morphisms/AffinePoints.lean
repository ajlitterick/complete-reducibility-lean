import Papers.OnRelativeCompleteReducibility.Schemes.Morphisms.AffinePreimage

/-! # Point subgroups under a closed immersion of affine groups -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A D : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  [CommRing D] [HopfAlgebra k D]

variable (f : A →ₐc[k] D)

/-- The geometric point map in scheme coordinates. -/
noncomputable abbrev affinePoints : Points (Spec[k] D) (baseSpec k) →* Points (Spec[k] A) (baseSpec k) :=
  homPoints (ofBialgHom f) (baseSpec k)

theorem affinePoints_apply (g : WithConv (D →ₐ[k] k)) :
    affinePoints f (Spec.mapMulEquiv g) = Spec.mapMulEquiv (kPointsPullHom (k := k) f g) := by
  apply Over.OverMorphism.ext
  exact (Spec.map_comp (CommRingCat.ofHom f.toAlgHom.toRingHom)
    (CommRingCat.ofHom g.ofConv.toRingHom)).symm

theorem affinePoints_cocharEval (c : Cocharacter k (Spec[k] D)) (t : kˣ) :
    affinePoints f (Spec.mapMulEquiv (cocharEval (k := k) c t)) =
      Spec.mapMulEquiv (cocharEval (k := k) (cocharPush f c) t) := by
  rw [affinePoints_apply, kPointsPullHom_cocharEval]

variable (hf : Function.Surjective f)
include hf

theorem affinePoints_injective : Function.Injective (affinePoints f) := by
  intro x y hx
  obtain ⟨u, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := D) (T := k)).surjective x
  obtain ⟨v, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := D) (T := k)).surjective y
  rw [affinePoints_apply, affinePoints_apply] at hx
  have he := congrArg WithConv.ofConv (Spec.mapMulEquiv.injective hx)
  apply congrArg Spec.mapMulEquiv
  apply WithConv.ofConv_injective
  ext a
  obtain ⟨b, rfl⟩ := hf a
  exact AlgHom.congr_fun he b

theorem mem_affinePoints_range_iff (g : WithConv (A →ₐ[k] k)) :
    Spec.mapMulEquiv g ∈ (affinePoints f).range ↔
      KillsIdeal k A (RingHom.ker f.toAlgHom.toRingHom) g := by
  constructor
  · rintro ⟨x, he⟩
    obtain ⟨u, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := D) (T := k)).surjective x
    rw [affinePoints_apply] at he
    rw [← Spec.mapMulEquiv.injective he]
    intro a ha
    change f a = 0 at ha
    change u.ofConv (f a) = 0
    rw [ha, map_zero]
  · intro hg
    let u := AlgHom.liftOfSurjective f.toAlgHom hf g.ofConv hg
    refine ⟨Spec.mapMulEquiv (toConv u), ?_⟩
    rw [affinePoints_apply]
    exact congrArg Spec.mapMulEquiv (WithConv.ofConv_injective
      (AlgHom.liftOfSurjective_comp f.toAlgHom hf g.ofConv hg))

theorem comap_affinePoints_parabolic (c : Cocharacter k (Spec[k] D)) :
    (dynamicParabolic k A (cocharPush f c)).comap (affinePoints f) =
      dynamicParabolic k D c := by
  ext x
  obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := D) (T := k)).surjective x
  rw [Subgroup.mem_comap, affinePoints_apply, mem_dynamicParabolic_mapMulEquiv_iff,
    mem_dynamicParabolic_mapMulEquiv_iff, kPointsPullHom_mem_parSubgroup_cocharPush_iff f hf]

theorem comap_affinePoints_levi (c : Cocharacter k (Spec[k] D)) :
    (dynamicLevi k A (cocharPush f c)).comap (affinePoints f) =
      dynamicLevi k D c := by
  ext x
  obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := D) (T := k)).surjective x
  rw [Subgroup.mem_comap, affinePoints_apply, mem_dynamicLevi_mapMulEquiv_iff,
    mem_dynamicLevi_mapMulEquiv_iff, kPointsPullHom_mem_leviSubgroup_cocharPush_iff f hf]

end AlgebraicGeometry.GroupScheme
