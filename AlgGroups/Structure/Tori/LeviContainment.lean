/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Tori.CocharImage
import AlgGroups.Structure.Levi.LeviConjugacy

/-! # Containment of a maximal torus in a dynamic Levi -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] {K : ClosedSubgroupScheme (Spec[k] A)}
  {H L P Q : Subgroup (Points (Spec[k] A) (baseSpec k))}

section

variable (k A K)

/-- H contains the k-points of a maximal torus of the reduced
identity component of K, using its preimage ideal in A. -/
def ContainsMaxTorusOf (H : Subgroup (Points (Spec[k] A) (baseSpec k))) : Prop :=
  ∃ I : Ideal (A ⧸ K.identityComponentIdeal k A), IsMaxTorusIdeal k _ I ∧
    ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A
      (I.comap (Ideal.Quotient.mk (K.identityComponentIdeal k A))) g → Spec.mapMulEquiv g ∈ H

end

theorem ContainsMaxTorusOf.mono (ht : ContainsMaxTorusOf k A K H) (h : H ≤ L) :
    ContainsMaxTorusOf k A K L := by
  obtain ⟨I, hT, hi⟩ := ht
  exact ⟨I, hT, fun g hg => h (hi g hg)⟩

/-- A cocharacter in a connected reduced subgroup lies in a maximal
torus there, whose preimage ideal contains the ambient Levi ideal. -/
theorem exists_isMaxTorusIdeal_of_cocharFactorsThrough (J : Ideal A)
    [J.IsHopfIdeal k] [IsDomain (A ⧸ J)] (c : Cocharacter k (Spec[k] A))
    (hc : CocharFactorsThrough J c) :
    ∃ I : Ideal (A ⧸ J), IsMaxTorusIdeal k _ I ∧
      dynamicLeviIdeal k A c ≤ I.comap (Ideal.Quotient.mk J) := by
  have : Algebra.FiniteType k (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
  obtain ⟨I, hT, hi⟩ := exists_isMaxTorusIdeal_dynamicLeviIdeal_le
    (k := k) (A := A ⧸ J) (cocharRestrict J c hc)
  refine ⟨I, hT, Ideal.map_le_iff_le_comap.mp ?_⟩
  rw [map_mk_dynamicLeviIdeal J c hc]
  exact hi

/-- Every allowed Levi contains a maximal torus of K°. -/
theorem containsMaxTorusOf_dynamicLevi (c : Cocharacter k K.carrier) :
    ContainsMaxTorusOf k A K (dynamicLevi k A (K.cocharacter k c)) := by
  obtain ⟨I, hT, he⟩ := exists_isMaxTorusIdeal_of_cocharFactorsThrough
    (K.identityComponentIdeal k A) _ (cocharFactorsThrough_identityComponentIdeal K c)
  exact ⟨I, hT, fun g hg => (killsIdeal_levi_iff_mem _ g).mp (fun a ha => hg a (he ha))⟩

end AlgebraicGeometry.GroupScheme
