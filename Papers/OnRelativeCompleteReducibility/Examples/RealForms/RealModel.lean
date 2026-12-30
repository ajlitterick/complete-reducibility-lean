import Papers.OnRelativeCompleteReducibility.Examples.RealForms.RealIdeals

/-! # Constructing a real form from generating coordinates

Choose finitely many real coordinates on a complex group. Closure of
the point image under conjugation descends the defining Hopf ideal.
The resulting real model is related to the original complex group by
a bialgebra isomorphism compatible with the prescribed conjugation.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct ComplexConjugate

namespace AlgebraicGeometry.GroupScheme.RealForm

variable {R A : Type} [CommRing R] [CommRing A]

variable [HopfAlgebra ℝ R] [HopfAlgebra ℂ A]

abbrev CPoint (A : Type) [CommRing A] [HopfAlgebra ℂ A] := WithConv (A →ₐ[ℂ] ℂ)

/-- A real model with a specified action of conjugation on complex
points. Descent will also be used for subgroups. -/
def HasRealModel (τ : CPoint A → CPoint A) : Prop :=
  ∃ (D : Type) (_ : CommRing D) (_ : HopfAlgebra ℝ D) (_ : Algebra.FiniteType ℝ D)
    (e : (ℂ ⊗[ℝ] D) ≃ₐc[ℂ] A), ∀ x, Paired e.toBialgHom x (τ x)

theorem hasRealModel_of_presentation [Algebra.FiniteType ℝ R]
    [Algebra.FiniteType ℂ A] [_root_.IsReduced A]
    {τ : CPoint A → CPoint A} (f : (ℂ ⊗[ℝ] R) →ₐc[ℂ] A) (hf : Function.Surjective f)
    (h : ∀ x, Paired f x (τ x)) : HasRealModel τ := by
  obtain ⟨I, hI, he⟩ := ker_eq_extend fun x => ⟨τ x, h x⟩
  have := isHopfIdeal_extendIdeal ℝ ℂ I
  let e₁ := quotBialgEquivOfKerEq (scalarQuotient ℝ ℂ I) (scalarQuotient_surjective ℝ ℂ I)
    (extendIdeal ℝ ℂ I) (scalarQuotient_ker ℝ ℂ I)
  let e₂ := quotBialgEquivOfKerEq f hf _ he
  let e := e₁.symm.trans e₂
  refine ⟨R ⧸ I, inferInstance, inferInstance,
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℝ I) Ideal.Quotient.mk_surjective, e, ?_⟩
  intro x z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hm : e.toBialgHom (1 ⊗ₜ[ℝ] Ideal.Quotient.mk I a) = f (1 ⊗ₜ[ℝ] a) := by
    rw [← scalarQuotient_tmul]
    exact congrArg e₂ (e₁.symm_apply_apply (Ideal.Quotient.mk _ ((1 : ℂ) ⊗ₜ[ℝ] a)))
  rw [hm]
  exact h x a

/-- A point is determined by its values on real coordinates. -/
theorem eq_of_real_values {x y : CPoint A} (e : (ℂ ⊗[ℝ] R) ≃ₐc[ℂ] A)
    (h : ∀ a : R, x.ofConv (e (1 ⊗ₜ[ℝ] a)) = y.ofConv (e (1 ⊗ₜ[ℝ] a))) : x = y := by
  apply WithConv.ofConv_injective
  ext a
  obtain ⟨z, rfl⟩ : ∃ z, e z = a := e.surjective a
  obtain ⟨b, c, rfl⟩ := split_tensor z
  rw [map_add, map_smul, map_add, map_add, map_smul, map_smul, h, h]

/-- The descent condition already forces the point map to be an involution. -/
theorem involutive {τ : CPoint A → CPoint A} {e : (ℂ ⊗[ℝ] R) ≃ₐc[ℂ] A}
    (h : ∀ x, Paired e.toBialgHom x (τ x)) : Function.Involutive τ := by
  intro x
  apply eq_of_real_values e
  intro a
  exact (h (τ x) a).trans ((congrArg (starRingEnd ℂ) (h x a)).trans (starRingEnd_self_apply _))

end AlgebraicGeometry.GroupScheme.RealForm
