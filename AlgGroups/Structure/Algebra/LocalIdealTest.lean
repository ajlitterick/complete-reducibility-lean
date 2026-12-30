import AlgGroups.Structure.Dynamic.DynamicScheme
import Mathlib.RingTheory.LocalProperties.Basic

/-! # Testing a closed immersion on local algebras -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {R A : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A]

variable (R) in
/-- The ideals need not be Hopf or radical. Testing on local rings
recovers the ideal, including any nonreduced structure. -/
theorem ideal_le_iff_local_points (I J : Ideal A) :
    I ≤ J ↔ ∀ (T : Type u) [CommRing T] [Algebra R T] [IsLocalRing T]
      (z : WithConv (A →ₐ[R] T)), KillsIdeal R A J z → KillsIdeal R A I z := by
  refine ⟨fun h _ _ _ _ _ hz a ha => hz a (h ha),?_⟩
  intro h a ha
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply eq_zero_of_localization
  intro m hm
  let T := Localization.AtPrime m
  let z : WithConv (A →ₐ[R] T) :=
    toConv ((IsScalarTower.toAlgHom R (A ⧸ J) T).comp (Ideal.Quotient.mkₐ R J))
  have hz : KillsIdeal R A J z := by
    intro b hb
    change algebraMap (A ⧸ J) T (Ideal.Quotient.mk J b) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb,map_zero]
  exact h T z hz a ha

variable (R) in
theorem ideal_eq_iff_local_points (I J : Ideal A) :
    I = J ↔ ∀ (T : Type u) [CommRing T] [Algebra R T] [IsLocalRing T]
      (z : WithConv (A →ₐ[R] T)), KillsIdeal R A I z ↔ KillsIdeal R A J z := by
  constructor
  · rintro rfl
    exact fun _ _ _ _ _ => Iff.rfl
  · intro h
    exact le_antisymm
      ((ideal_le_iff_local_points R I J).mpr fun T _ _ _ z => (h T z).mpr)
      ((ideal_le_iff_local_points R J I).mpr fun T _ _ _ z => (h T z).mp)

end AlgebraicGeometry.GroupScheme
