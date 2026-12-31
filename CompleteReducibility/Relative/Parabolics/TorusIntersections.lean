/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.Relative.Parabolics.TorusRepresentatives
import CompleteReducibility.Relative.Parabolics.Nested
import AlgGroups.Structure.Tori.LeviContainment
import AlgGroups.Structure.Dynamic.ParabolicSums

/-! # Maximal tori in intersections of relative parabolics -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] {K : ClosedSubgroupScheme (Spec[k] A)}
  {P Q : Subgroup (Points (Spec[k] A) (baseSpec k))}

/-- For two allowed members a common maximal torus of K° is equivalent
to the possibility of choosing commuting representatives. -/
theorem IsRelativeRParabolic.containsMaxTorusOf_inf_iff_commuting
    (hP : IsRelativeRParabolic k A K P) (hQ : IsRelativeRParabolic k A K Q) :
    ContainsMaxTorusOf k A K (P ⊓ Q) ↔
      ∃ c d : Cocharacter k K.carrier, P = dynamicParabolic k A (K.cocharacter k c) ∧
        Q = dynamicParabolic k A (K.cocharacter k d) ∧
        CocharFactorsThrough (dynamicLeviIdeal k A (K.cocharacter k c)) (K.cocharacter k d) := by
  constructor
  · rintro ⟨I, hT, h⟩
    obtain ⟨c, hc, hp⟩ := hP.exists_cocharacter_of_maxTorus_le hT (fun g hg => (h g hg).1)
    obtain ⟨d, hd, hq⟩ := hQ.exists_cocharacter_of_maxTorus_le hT (fun g hg => (h g hg).2)
    have ht := hT.toIsTorusIdeal.comap_mk (K.identityComponentIdeal k A)
    exact ⟨c, d, hp, hq, fun a ha => hd a (dynamicLeviIdeal_le_of_cocharFactorsThrough ht hc ha)⟩
  · rintro ⟨c, d, rfl, rfl, hcd⟩
    obtain ⟨m, hm⟩ := exists_relative_cocharacter_nsmul_add c d hcd
    obtain ⟨e, -, -, hl⟩ := hm m le_rfl
    exact (containsMaxTorusOf_dynamicLevi e).mono (hl.le.trans
      (inf_le_inf (dynamicLevi_le_dynamicParabolic _ _ _) (dynamicLevi_le_dynamicParabolic _ _ _)))

/-- For reductive K the common torus condition is automatic. -/
theorem IsRelativeRParabolic.containsMaxTorusOf_inf (hK : K.IsReductive k)
    (hP : IsRelativeRParabolic k A K P) (hQ : IsRelativeRParabolic k A K Q) :
    ContainsMaxTorusOf k A K (P ⊓ Q) := by
  obtain ⟨c, hp, hc⟩ := hP.exists_cocharacter_mem hQ hK
  obtain ⟨d, hq, hd⟩ := hQ.exists_cocharacter_in_levi_of_mem hc
  exact (hP.containsMaxTorusOf_inf_iff_commuting hQ).mpr ⟨c, d, hp, hq, hd⟩

end AlgebraicGeometry.GroupScheme
