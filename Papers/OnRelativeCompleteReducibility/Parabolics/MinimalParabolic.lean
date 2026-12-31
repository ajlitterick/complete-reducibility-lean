import AlgGroups.Structure.Dynamic.MinimalRelative
import Papers.OnRelativeCompleteReducibility.Opposition.OppositionByRadicals
import Papers.OnRelativeCompleteReducibility.Parabolics.Compatibility

/-!
# Minimal allowed parabolics over H

Minimise by Noetherianity of the coordinate ring. For a commuting
representative d of any other allowed parabolic over H, minimality of
P(c) forces L(c) ≤ P(d). The proof uses a positive combination and
projection to L(c). It works even for nonreductive G and K.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {P Q H : Subgroup (Points (Spec[k] A) (baseSpec k))}

/-- The parabolic obtained by adjoining U(c) to a parabolic in L(c)
defined by a commuting d is allowed. -/
theorem isRelativeRParabolic_inf_sup_unipotent [Algebra.FiniteType k A]
    (c d : Cocharacter k K.carrier)
    (hd : CocharFactorsThrough (dynamicLeviIdeal k A (K.cocharacter k c)) (K.cocharacter k d)) :
    IsRelativeRParabolic k A K
      ((dynamicParabolic k A (K.cocharacter k d) ⊓ dynamicLevi k A (K.cocharacter k c)) ⊔
        dynamicUnipotent k A (K.cocharacter k c)) := by
  obtain ⟨m, he⟩ := exists_relative_cocharacter_nsmul_add c d hd
  obtain ⟨e, -, hp, -⟩ := he m le_rfl
  exact ⟨e, hp.symm⟩

/-- Minimality forces every other parabolic over H defined by a
commuting cocharacter to contain the entire Levi of P(c). -/
theorem IsMinimalRelativeOvergroup.levi_le_of_commute [Algebra.FiniteType k A]
    {c d : Cocharacter k K.carrier}
    (hm : IsMinimalRelativeOvergroup k A K H (dynamicParabolic k A (K.cocharacter k c)))
    (hd : CocharFactorsThrough (dynamicLeviIdeal k A (K.cocharacter k c)) (K.cocharacter k d))
    (hh : H ≤ dynamicParabolic k A (K.cocharacter k d)) :
    dynamicLevi k A (K.cocharacter k c) ≤ dynamicParabolic k A (K.cocharacter k d) := by
  let a := K.cocharacter k c
  let b := K.cocharacter k d
  let M := dynamicParabolic k A b ⊓ dynamicLevi k A a
  have hP : IsRelativeRParabolic k A K (M ⊔ dynamicUnipotent k A a) :=
    isRelativeRParabolic_inf_sup_unipotent c d hd
  have hh' : H ≤ M ⊔ dynamicUnipotent k A a :=
    (le_inf hm.1.2 hh).trans (dynamicParabolic_inf_le_sum_of_commute a b hd)
  have hle := hm.2 ⟨hP, hh'⟩ (sup_le (inf_le_right.trans
    (dynamicLevi_le_dynamicParabolic _ _ _)) (dynamicUnipotent_le_dynamicParabolic _ _ _))
  have he : (M ⊔ dynamicUnipotent k A a) ⊓ dynamicLevi k A a = M :=
    sup_dynamicUnipotent_inf_dynamicLevi a inf_le_right
  exact (le_inf ((dynamicLevi_le_dynamicParabolic _ _ _).trans hle) le_rfl).trans
    (he.le.trans inf_le_left)

/-- Conversely, if H lies in L(c), the test inside that Levi implies
minimality, using reductivity of G for the unipotent inclusion. -/
theorem isMinimalRelativeOvergroup_iff (hG : IsReductive k (Spec[k] A))
    (c : Cocharacter k K.carrier) (h : H ≤ dynamicLevi k A (K.cocharacter k c)) :
    IsMinimalRelativeOvergroup k A K H (dynamicParabolic k A (K.cocharacter k c)) ↔
      ∀ d : Cocharacter k K.carrier,
        CocharFactorsThrough (dynamicLeviIdeal k A (K.cocharacter k c)) (K.cocharacter k d) →
        H ≤ dynamicParabolic k A (K.cocharacter k d) →
        dynamicLevi k A (K.cocharacter k c) ≤ dynamicParabolic k A (K.cocharacter k d) := by
  have := finiteType_of_isReductive hG
  refine ⟨fun hm _ => hm.levi_le_of_commute, fun hr => ?_⟩
  refine ⟨⟨⟨c, rfl⟩, h.trans (dynamicLevi_le_dynamicParabolic _ _ _)⟩, ?_⟩
  rintro Q ⟨hq, hh⟩ hle
  have hu : dynamicUnipotent k A (K.cocharacter k c) ≤ Q := by
    obtain ⟨d, rfl⟩ := hq
    exact BMR.dynamicUnipotent_le_of_dynamicParabolic_le hG _ _ hle
  have hc := hq.isRParabolic.cocharEval_mem_of_unipotent_le hG _ hu
  obtain ⟨d, rfl, hd⟩ := hq.exists_cocharacter_in_levi_of_mem hc
  exact (dynamicParabolic_le_iff _).mpr ⟨hr d hd hh, hu⟩

end AlgebraicGeometry.GroupScheme
