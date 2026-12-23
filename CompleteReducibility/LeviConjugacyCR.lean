/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Levi.LeviConjugacy
import CompleteReducibility.RelativeCR

/-!
# Lemma 2.6(ii) of Attenborough–Bate–Gruchot–Litterick–Röhrle

Relative complete reducibility via conjugacy of R-Levi subgroups
(`AlgGroups.Structure.Levi.LeviConjugacy`).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonoidalCategory MonObj
open scoped TensorProduct


universe u

namespace AlgebraicGeometry

namespace GroupScheme

section Main

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- **Lemma 2.6(ii)** of Attenborough–Bate–Gruchot–Litterick–Röhrle, for `G` reductive over an
algebraically closed field and any closed subgroup scheme `K` of `G`: a subgroup `H` of `G(k)` is
relatively `G`-completely reducible with respect to `K` iff for every `λ ∈ Y(K)` with
`H ≤ P_λ` there is `u ∈ U_λ ∩ K` with `H ≤ L_{u·λ}`. -/
theorem isRelativelyGCompletelyReducible_iff_unipotentConjCondition_of_isReductive
    (hred : IsReductive k (Spec[k] A))
    (K : ClosedSubgroupScheme (Spec[k] A))
    (H : Subgroup (Points (Spec[k] A) (baseSpec k))) :
    IsRelativelyGCompletelyReducible k A K H ↔
      UnipotentConjCondition k A (Set.range (K.cocharacter k))
        (K.pointsSubgroup (baseSpec k)) H :=
  isRelativelyGCompletelyReducible_iff_unipotentConjCondition (leviConjugacy_of_isReductive hred K)

end Main

section Statement

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- `LeviConjugacyImpliesUnipotentConjCondition` holds: under `RelativeCRSetting`, Lemma 2.6(ii) is a theorem. -/
theorem leviConjugacyImpliesUnipotentConjCondition_of_isReductive (K : ClosedSubgroupScheme (Spec[k] A)) :
    LeviConjugacyImpliesUnipotentConjCondition k A K := by
  intro hset H
  have := hset.isAlgClosed
  exact isRelativelyGCompletelyReducible_iff_unipotentConjCondition_of_isReductive
    hset.reductive K H

end Statement

end GroupScheme

end AlgebraicGeometry
