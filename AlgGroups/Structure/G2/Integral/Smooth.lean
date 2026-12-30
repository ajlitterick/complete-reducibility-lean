import AlgGroups.Foundations.Algebra.LocalLiftingSmooth
import AlgGroups.Structure.G2.Integral.LocalLifts
import AlgGroups.Foundations.GLReductive.Smooth

/-! # Smoothness of the 63-equation group over every base ring -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {R A : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A]

theorem quotient_liftsLocalPoints (I : Ideal A)
    (h : ∀ {T U : Type u} [CommRing T] [CommRing U] [Algebra R T] [Algebra R U] [IsLocalRing U]
      (φ : T →ₐ[R] U), Function.Surjective φ → ∀ z : WithConv (A →ₐ[R] U),
        KillsIdeal R _ I z → ∃ w : WithConv (A →ₐ[R] T),
          KillsIdeal R _ I w ∧ convPost R _ φ w = z) :
    Algebra.LiftsLocalPoints R (A ⧸ I) := by
  intro T U _ _ _ _ _ φ hφ z
  let x := toConv (z.comp (Ideal.Quotient.mkₐ R I))
  have hx : KillsIdeal R _ I x := by
    intro a ha
    change z (Ideal.Quotient.mk I a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha,map_zero]
  obtain ⟨w,hw,he⟩ := h φ hφ x hx
  refine ⟨Ideal.Quotient.liftₐ I w.ofConv hw,AlgHom.ext fun b => ?_⟩
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective b
  have hh := congrArg (fun y => y.ofConv a) he
  change (convPost R _ φ w).ofConv a = _ at hh
  rw [convPost_ofConv_apply] at hh
  exact hh

theorem glHopf_finitePresentation (R : Type u) [CommRing R] (n : Type)
    [Fintype n] [DecidableEq n] : Algebra.FinitePresentation R (GLHopf R n) := by
  have : Algebra.IsStandardSmooth R (MatBialg R n) := inferInstance
  have : Algebra.IsStandardSmooth (MatBialg R n) (GLHopf R n) :=
    Algebra.IsStandardSmooth.localization_away (detPoly R n)
  have := Algebra.IsStandardSmooth.trans R (MatBialg R n) (GLHopf R n)
  infer_instance

end AlgebraicGeometry.GroupScheme

open AlgebraicGeometry.GroupScheme

namespace SplitG2

variable (R : Type u) [CommRing R]

abbrev IntegralCoord := GLHopf R (Fin 7) ⧸ relationIdeal R

theorem finitePresentation : Algebra.FinitePresentation R (IntegralCoord R) := by
  have := glHopf_finitePresentation R (Fin 7)
  exact Algebra.FinitePresentation.quotient (I := relationIdeal R)
    (Submodule.fg_span (Set.finite_range (relation R)))

theorem liftsLocalPoints : Algebra.LiftsLocalPoints R (IntegralCoord R) :=
  quotient_liftsLocalPoints (relationIdeal R) fun φ hφ z => local_point_lift φ hφ z

theorem integral_smooth : Algebra.Smooth R (IntegralCoord R) := by
  have := finitePresentation R
  exact Algebra.LiftsLocalPoints.smooth (liftsLocalPoints R)

theorem integral_smooth_scheme :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap R (IntegralCoord R)))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.mpr (integral_smooth R)

theorem reduced_fibre (k : Type u) [Field k] : _root_.IsReduced (IntegralCoord k) := by
  have := integral_smooth k
  exact Algebra.Smooth.isReduced_of_field k _

end SplitG2
