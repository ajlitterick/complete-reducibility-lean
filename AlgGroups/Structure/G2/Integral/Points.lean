import AlgGroups.Foundations.Morphisms.QuotientPointIso
import AlgGroups.Structure.G2.Integral.BaseChange
import AlgGroups.Structure.G2.Integral.LocalOrder

/-! # The simultaneous isometries as the group of scheme points -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme AlgebraicGeometry.GroupScheme.«GL»
open WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace SplitG2

variable {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]

variable (R T)

noncomputable def integralPoints :
    WithConv (IntegralCoord R →ₐ[R] T) ≃* formSubgroup T :=
  quotientPointIso (relationIdeal R) (algebraAction R T) (formSubgroup T)
    (kills_relationIdeal R)

noncomputable def schemePoints :
    Points (Spec[R] (IntegralCoord R)) (Spec[R] T) ≃* formSubgroup T :=
  affinePointsEquiv.symm.trans (integralPoints R T)

noncomputable def matrixEntry (i j : Fin 7) : IntegralCoord R :=
  Ideal.Quotient.mk (relationIdeal R) (glX R _ i j)

lemma integralPoints_entry (z : WithConv (IntegralCoord R →ₐ[R] T)) (i j : Fin 7) :
    (integralPoints R T z).val (unitAxis T j) i = z.ofConv (matrixEntry R i j) :=
  algebraAction_apply (quotientPull R T (relationIdeal R) z) i j

theorem forms_ext {g h : formSubgroup T}
    (he : ∀ i j, g.val (unitAxis T j) i = h.val (unitAxis T j) i) :
    g = h := by
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply (Pi.basisFun T (Fin 7)).ext
  intro j
  rw [Pi.basisFun_apply]
  exact funext fun i => he i j

theorem integralCoord_ext {z w : IntegralCoord R →ₐ[R] T}
    (he : ∀ i j, z (matrixEntry R i j) = w (matrixEntry R i j)) :
    z = w := by
  apply toConv_injective
  apply (integralPoints R T).injective
  apply forms_ext
  intro i j
  rw [integralPoints_entry,integralPoints_entry]
  exact he i j

variable {U : Type u} [CommRing U] [Algebra R U]

lemma integralPoints_post (φ : T →ₐ[R] U) (z : WithConv (IntegralCoord R →ₐ[R] T)) (i j : Fin 7) :
    (integralPoints R U (convPost R _ φ z)).val (unitAxis U j) i =
      φ ((integralPoints R T z).val (unitAxis T j) i) := by
  rw [integralPoints_entry,convPost_ofConv_apply,integralPoints_entry]

theorem integralPoints_natural [Algebra T U] [IsScalarTower R T U]
    (z : WithConv (IntegralCoord R →ₐ[R] T)) :
    integralPoints R U (convPost R _ (IsScalarTower.toAlgHom R T U) z) =
      mapForms T U (integralPoints R T z) := by
  apply forms_ext
  intro i j
  rw [integralPoints_post,mapForms_val,mapTransform_entry]
  rfl

open IsLocalRing in
theorem card_schemePoints [IsLocalRing T] [Finite T] :
    Nat.card (Points (Spec[R] (IntegralCoord R)) (Spec[R] T)) = Nat.card (maximalIdeal T) ^ 14 *
      (Nat.card (ResidueField T) ^ 6 * (Nat.card (ResidueField T) ^ 6 - 1) *
        (Nat.card (ResidueField T) ^ 2 - 1)) :=
  (Nat.card_congr (schemePoints R T).toEquiv).trans (card_finite_local T)

end SplitG2
