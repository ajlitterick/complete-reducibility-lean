import AlgGroups.Structure.G2.Integral.FiniteOrder
import AlgGroups.Structure.G2.Integral.Congruence
import Mathlib.GroupTheory.Index

/-! # Congruence fibres and the order over a finite local ring -/

open IsLocalRing

universe u

namespace SplitG2

variable (R T : Type u) [CommRing R] [CommRing T] [Algebra R T]

lemma card_fourteen (A : Type*) : Nat.card (Fourteen A) = Nat.card A ^ 14 := by
  simp only [Fourteen,Five,Nat.card_prod,Nat.card_fun,Nat.card_fin]
  ring

section Reduction

variable [IsLocalHom (algebraMap R T)]

theorem card_congruence :
    Nat.card (mapForms R T).ker = Nat.card (RingHom.ker (algebraMap R T)) ^ 14 := by
  rw [← Nat.card_congr (congruenceEquiv R T),card_fourteen]

variable [IsLocalRing T] (h : Function.Surjective (algebraMap R T))

noncomputable def fibreEquiv (h : Function.Surjective (algebraMap R T)) (g : formSubgroup T) :
    {f : formSubgroup R // mapForms R T f = g} ≃ Fourteen (RingHom.ker (algebraMap R T)) :=
  (MonoidHom.fiberEquivKerOfSurjective (mapForms_surjective R T h) g).trans
    (congruenceEquiv R T).symm

include h in
theorem card_reduction :
    Nat.card (formSubgroup R) = Nat.card (RingHom.ker (algebraMap R T)) ^ 14 *
      Nat.card (formSubgroup T) := by
  rw [← card_congruence]
  exact (Subgroup.card_ker_mul_card_of_surjective (mapForms_surjective R T h)).symm

end Reduction

variable [IsLocalRing R]

/-- This identity of natural cardinals needs only a finite residue field.
For a finite local ring it is the group order. -/
theorem card_local [Finite (ResidueField R)] :
    Nat.card (formSubgroup R) = Nat.card (maximalIdeal R) ^ 14 *
      (Nat.card (ResidueField R) ^ 6 * (Nat.card (ResidueField R) ^ 6 - 1) *
        (Nat.card (ResidueField R) ^ 2 - 1)) := by
  have : IsLocalHom (algebraMap R (ResidueField R)) := by
    rw [ResidueField.algebraMap_eq]
    infer_instance
  rw [card_reduction R (ResidueField R) residue_surjective,
    ResidueField.algebraMap_eq,ker_residue]
  exact congrArg _ (card_isometries (ResidueField R))

theorem card_finite_local [Finite R] :
    Nat.card (formSubgroup R) = Nat.card (maximalIdeal R) ^ 14 *
      (Nat.card (ResidueField R) ^ 6 * (Nat.card (ResidueField R) ^ 6 - 1) *
        (Nat.card (ResidueField R) ^ 2 - 1)) := by
  have : Finite (ResidueField R) := Finite.of_surjective _ residue_surjective
  exact card_local R

end SplitG2
