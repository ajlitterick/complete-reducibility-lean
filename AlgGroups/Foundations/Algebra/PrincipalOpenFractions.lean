import AlgGroups.Foundations.Algebra.PrincipalOpenPoints
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! # Fraction rings and transcendence degree of principal charts -/

namespace IsLocalization.Away

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] {x : A} {y : B}

noncomputable def intoFractions (hx : x ∈ nonZeroDivisors A) :
    Localization.Away x →+* FractionRing A :=
  lift x (g := algebraMap A (FractionRing A)) (IsLocalization.map_units _ ⟨x,hx⟩)

lemma intoFractions_apply (hx : x ∈ nonZeroDivisors A) (a : A) :
    intoFractions hx (algebraMap A (Localization.Away x) a) = algebraMap A (FractionRing A) a :=
  lift_eq x (g := algebraMap A (FractionRing A)) (IsLocalization.map_units _ ⟨x,hx⟩) a

/-- Works for total quotient rings, too. -/
theorem exists_fraction_iso (hx : x ∈ nonZeroDivisors A) (hy : y ∈ nonZeroDivisors B)
    (e : Localization.Away x ≃ₐ[R] Localization.Away y) :
    ∃ f : FractionRing A ≃ₐ[R] FractionRing B, ∀ a,
      f (algebraMap A (FractionRing A) a) =
        intoFractions hy (e (algebraMap A (Localization.Away x) a)) := by
  let := (intoFractions hx).toAlgebra
  let := (intoFractions hy).toAlgebra
  have : IsScalarTower A (Localization.Away x) (FractionRing A) :=
    .of_algebraMap_eq fun a => (intoFractions_apply hx a).symm
  have : IsScalarTower B (Localization.Away y) (FractionRing B) :=
    .of_algebraMap_eq fun b => (intoFractions_apply hy b).symm
  have := IsScalarTower.to₁₃₄ R A (Localization.Away x) (FractionRing A)
  have := IsScalarTower.to₁₃₄ R B (Localization.Away y) (FractionRing B)
  have := IsFractionRing.isFractionRing_of_isLocalization (Submonoid.powers x)
    (Localization.Away x) (FractionRing A) (Submonoid.powers_le.mpr hx)
  have := IsFractionRing.isFractionRing_of_isLocalization (Submonoid.powers y)
    (Localization.Away y) (FractionRing B) (Submonoid.powers_le.mpr hy)
  refine ⟨IsFractionRing.algEquivOfAlgEquiv e,fun a => ?_⟩
  rw [IsScalarTower.algebraMap_apply A (Localization.Away x) (FractionRing A),
    IsFractionRing.algEquivOfAlgEquiv_algebraMap]
  rfl

variable (R) in
theorem trdeg_eq [Nontrivial R] [IsDomain A] [FaithfulSMul R A] (hx : x ≠ 0) :
    Algebra.trdeg R (Localization.Away x) = Algebra.trdeg R A := by
  have hm := powers_le_nonZeroDivisors_of_noZeroDivisors hx
  have := IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away x) hm
  have := IsLocalization.isAlgebraic (Localization.Away x) (Submonoid.powers x)
  have : FaithfulSMul A (Localization.Away x) :=
    (faithfulSMul_iff_algebraMap_injective A _).mpr (IsLocalization.injective _ hm)
  rw [← trdeg_add_eq R A,trdeg_eq_zero (R := A),add_zero]

end IsLocalization.Away
