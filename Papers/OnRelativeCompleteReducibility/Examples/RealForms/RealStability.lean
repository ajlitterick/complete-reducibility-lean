import Papers.OnRelativeCompleteReducibility.Examples.RealForms.RealModel

/-! # Real subgroups in a complex presentation -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct ComplexConjugate

namespace AlgebraicGeometry.GroupScheme.RealForm

variable {R A : Type} [CommRing R] [CommRing A]

variable [HopfAlgebra ℝ R] [HopfAlgebra ℂ A]

/-- Transport complex points to a scalar extension of the real model. -/
noncomputable def identify (e : (ℂ ⊗[ℝ] R) ≃ₐc[ℂ] A) : CPoint A →* (Points (Spec[ℂ] (ℂ ⊗[ℝ] R)) (baseSpec ℂ)) :=
  (Spec.mapMulEquiv (R := ℂ) (S := (ℂ ⊗[ℝ] R)) (T := ℂ)).toMonoidHom.comp
    (kPointsPullHom (k := ℂ) e.toBialgHom)

theorem identify_apply (e : (ℂ ⊗[ℝ] R) ≃ₐc[ℂ] A) (x : CPoint A) :
    identify e x = Spec.mapMulEquiv (kPointsPullHom (k := ℂ) e.toBialgHom x) := rfl

theorem identify_surjective (e : (ℂ ⊗[ℝ] R) ≃ₐc[ℂ] A) : Function.Surjective (identify e) := by
  intro x
  obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := ℂ) (S := (ℂ ⊗[ℝ] R)) (T := ℂ)).surjective x
  refine ⟨kPointsPullHom (k := ℂ) e.symm.toBialgHom g, ?_⟩
  rw [identify_apply]
  apply congrArg Spec.mapMulEquiv
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro a
  exact congrArg g.ofConv (e.symm_apply_apply a)

variable {e : (ℂ ⊗[ℝ] R) ≃ₐc[ℂ] A} {τ : CPoint A → CPoint A}
  {H P Q : Subgroup (Points (Spec[ℂ] (ℂ ⊗[ℝ] R)) (baseSpec ℂ))}

theorem stable_of_defined (ht : ∀ x, Paired e.toBialgHom x (τ x))
    (hP : IsDefinedOver ℝ P) {x : CPoint A} (hx : identify e x ∈ P) :
    identify e (τ x) ∈ P := by
  obtain ⟨hc, I, he⟩ := hP
  apply hc
  rw [he]
  change I.map _ ≤ RingHom.ker (kPointsPullHom (k := ℂ) e.toBialgHom (τ x)).ofConv.toRingHom
  apply Ideal.map_le_iff_le_comap.mpr
  intro a ha
  change (τ x).ofConv (e.toBialgHom (1 ⊗ₜ[ℝ] a)) = 0
  rw [ht]
  have hm := Ideal.mem_map_of_mem
    (Algebra.TensorProduct.includeRight : R →ₐ[ℝ] (ℂ ⊗[ℝ] R)).toRingHom ha
  have hm' : (1 : ℂ) ⊗ₜ[ℝ] a ∈ vanishingIdeal ℂ (ℂ ⊗[ℝ] R) (algPoints (A := (ℂ ⊗[ℝ] R)) P) := by
    rw [he]
    exact hm
  have hz : x.ofConv (e.toBialgHom (1 ⊗ₜ[ℝ] a)) = 0 :=
    hm' (kPointsPullHom (k := ℂ) e.toBialgHom x) hx
  rw [hz, map_zero]

/-- For closed subgroups the converse holds, with no smoothness
assumption on the original complex model. -/
theorem defined_of_stable (ht : ∀ x, Paired e.toBialgHom x (τ x))
    (hP : IsZariskiClosedPoints (algPoints (k := ℂ) (A := (ℂ ⊗[ℝ] R)) P))
    (hs : ∀ x, identify e x ∈ P → identify e (τ x) ∈ P) : IsDefinedOver ℝ P := by
  refine ⟨hP, _, ideal_eq_extend_of_split _ ?_⟩
  intro a b hab
  have hh (x : CPoint A) (hx : identify e x ∈ P) :
      x.ofConv (e.toBialgHom (1 ⊗ₜ[ℝ] a)) +
        Complex.I * x.ofConv (e.toBialgHom (1 ⊗ₜ[ℝ] b)) = 0 := by
    have h := hab (kPointsPullHom (k := ℂ) e.toBialgHom x) hx
    rw [map_add, map_smul, smul_eq_mul] at h
    exact h
  have hz (g : CPoint (ℂ ⊗[ℝ] R)) (hg : Spec.mapMulEquiv g ∈ P) :
      g.ofConv (1 ⊗ₜ[ℝ] a) = 0 ∧ g.ofConv (1 ⊗ₜ[ℝ] b) = 0 := by
    obtain ⟨x, hx⟩ := identify_surjective e (Spec.mapMulEquiv g)
    have hm := hx.symm ▸ hg
    rw [identify_apply] at hx
    rw [← Spec.mapMulEquiv.injective hx]
    refine complex_parts_eq_zero (hh x hm) ?_
    have ht' := hh (τ x) (hs x hm)
    rw [ht, ht] at ht'
    exact ht'
  exact ⟨fun g hg => (hz g hg).1, fun g hg => (hz g hg).2⟩

theorem defined_parabolic_of_stable (ht : ∀ x, Paired e.toBialgHom x (τ x))
    (hp : IsRParabolic ℂ (ℂ ⊗[ℝ] R) P)
    (hs : ∀ x, identify e x ∈ P → identify e (τ x) ∈ P) : IsDefinedOver ℝ P := by
  refine defined_of_stable ht ?_ hs
  obtain ⟨c, rfl⟩ := hp
  intro g hg
  refine (killsIdeal_parabolic_iff_mem _ _).mp fun x hx => hg _ ?_
  exact fun y hy => (killsIdeal_parabolic_iff_mem _ _).mpr hy x hx

end AlgebraicGeometry.GroupScheme.RealForm
