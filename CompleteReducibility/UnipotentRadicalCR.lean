/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Radical.UnipotentRadicalRelative
import CompleteReducibility.LeviConjugacyCR

/-!
# Lemma 2.6(ii) of Attenborough–Bate–Gruchot–Litterick–Röhrle with `R_u(P_c(K))`
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonoidalCategory MonObj
open scoped TensorProduct


universe u

namespace AlgebraicGeometry

namespace GroupScheme

open CommutingCocharacters

variable {k : Type u} [Field k] [IsAlgClosed k]

section Subgroup

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

omit [Algebra.FiniteType k A] in
/-- **Lemma 2.6(ii) of Attenborough–Bate–Gruchot–Litterick–Röhrle**, with the unipotent radical
of `P_c(K)`.  Let `G` and `K ≤ G` be reductive (not necessarily connected) over an algebraically
closed field.  A subgroup `H ≤ G(k)` is relatively `G`-completely reducible with respect to `K` iff
for every `c ∈ Y(K)` with `H ≤ P_c(G)` there is `u ∈ R_u(P_c(K))` with `H ≤ L_{u·c}(G)`.
Here `P_c(K)(k) = P_c(G)(k) ∩ K(k)`, and `R_u(P_c(K)) = U_c(G) ∩ K` by
`dynamicUnipotent_inf_pointsSubgroup_eq_unipotentRadicalOfPoints`. -/
theorem isRelativelyGCompletelyReducible_iff_exists_mem_unipotentRadical
    (hred : IsReductive k (Spec[k] A))
    (K : ClosedSubgroupScheme (Spec[k] A)) (hK : K.IsReductive k)
    (H : Subgroup (Points (Spec[k] A) (baseSpec k))) :
    IsRelativelyGCompletelyReducible k A K H ↔
      ∀ c : Cocharacter k K.carrier, H ≤ dynamicParabolic k A (K.cocharacter k c) →
        ∃ u ∈ unipotentRadicalOfPoints (dynamicParabolic k A (K.cocharacter k c) ⊓
            K.pointsSubgroup (baseSpec k)),
          H ≤ dynamicLevi k A (Cocharacter.conj k ((baseSpecIsoUnit k).inv ≫ u)
            (K.cocharacter k c)) := by
  have := finiteType_of_isReductive hred
  rw [isRelativelyGCompletelyReducible_iff_unipotentConjCondition_of_isReductive hred K H]
  constructor
  · intro h c hc
    obtain ⟨u, hu, hH⟩ := h _ ⟨c, rfl⟩ hc
    exact ⟨u, by rwa [← dynamicUnipotent_inf_pointsSubgroup_eq_unipotentRadicalOfPoints K hK c],
      hH⟩
  · rintro h _ ⟨c, rfl⟩ hc
    obtain ⟨u, hu, hH⟩ := h c hc
    exact ⟨u, by rwa [dynamicUnipotent_inf_pointsSubgroup_eq_unipotentRadicalOfPoints K hK c],
      hH⟩

end Subgroup

end GroupScheme

end AlgebraicGeometry
