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

variable {H : Subgroup (Points (Spec[k] A) (baseSpec k))}

/-- Choose the unipotent conjugator directly from a cocharacter of K.
The conclusion tests each conjugate in the original Levi. -/
theorem IsRelativelyGCompletelyReducible.exists_unipotent_conjugator
    {K : ClosedSubgroupScheme (Spec[k] A)} (h : IsRelativelyGCompletelyReducible k A K H)
    (hG : IsReductive k (Spec[k] A)) (c : Cocharacter k K.carrier)
    (hc : H ≤ dynamicParabolic k A (K.cocharacter k c)) :
    ∃ u ∈ dynamicUnipotent k A (K.cocharacter k c) ⊓ K.pointsSubgroup (baseSpec k),
      ∀ x ∈ H, u⁻¹ * x * u ∈ dynamicLevi k A (K.cocharacter k c) := by
  obtain ⟨u, hu, hl⟩ :=
    h.unipotentConjCondition (leviConjugacy_of_isReductive hG K) _ ⟨c, rfl⟩ hc
  exact ⟨u, hu, fun x hx => (mem_dynamicLevi_conj_iff k A u _ x).mp (hl hx)⟩

/-- The absolute form of the unipotent conjugacy test for a single cocharacter. -/
theorem IsGCompletelyReducible.exists_unipotent_conjugator
    (h : IsGCompletelyReducible k A H) (hG : IsReductive k (Spec[k] A))
    (c : Cocharacter k (Spec[k] A)) (hc : H ≤ dynamicParabolic k A c) :
    ∃ u ∈ dynamicUnipotent k A c, ∀ x ∈ H, u⁻¹ * x * u ∈ dynamicLevi k A c := by
  have hr := isRelativelyGCompletelyReducible_top_iff.mpr h
  obtain ⟨u, hu, hl⟩ := hr.unipotentConjCondition (leviConjugacy_of_isReductive hG _) c
    ⟨c, ClosedSubgroupScheme.top_cocharacter k (G := Spec[k] A) c⟩ hc
  exact ⟨u, hu.1, fun x hx => (mem_dynamicLevi_conj_iff k A u c x).mp (hl hx)⟩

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
