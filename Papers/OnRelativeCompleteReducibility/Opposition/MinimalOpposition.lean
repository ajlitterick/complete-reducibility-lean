import AlgGroups.Structure.Dynamic.SubgroupCell
import Papers.OnRelativeCompleteReducibility.Parabolics.MinimalParabolic
import AlgGroups.Structure.Dynamic.OpenCellFactorization

/-!
# A single minimal opposition test

For reductive G and K a subgroup H is relatively completely reducible
iff some minimal allowed parabolic over H has a signed partner over H.
It suffices in fact that this parabolic have commuting representatives
with every allowed parabolic over H.

Given P(c) minimal and a commuting P(d), minimality forces L(c) ≤ L(d).
Factor a given conjugator for the first Levi inside K as a product in
P(d) P(−d). The first factor is already a conjugator for the second.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {P Q H : Subgroup (Points (Spec[k] A) (baseSpec k))}

variable [IsAlgClosed k]

/-- Send a Levi witness from a minimal P over H to any Q over H
sharing a maximal torus of K° with P. -/
theorem IsMinimalRelativeOvergroup.transfer [Algebra.FiniteType k A]
    (hG : IsReductive k (Spec[k] A)) (hm : IsMinimalRelativeOvergroup k A K H P)
    (hl : HasRelativeLeviContaining k A K P H)
    (hq : IsRelativeRParabolic k A K Q) (hh : H ≤ Q)
    (ht : ContainsMaxTorusOf k A K (P ⊓ Q)) :
    HasRelativeLeviContaining k A K Q H := by
  obtain ⟨c, d, rfl, rfl, hd⟩ := (hl.isRelativeRParabolic.containsMaxTorusOf_inf_iff_commuting
    hq).mp ht
  have hL : dynamicLevi k A (K.cocharacter k c) ≤ dynamicLevi k A (K.cocharacter k d) := by
    rw [← dynamicLeviScheme_pointsSubgroup]
    apply le_dynamicLevi_of_reductive_of_cocharFactorsThrough _
      (isReductive_dynamicLevi_of_isReductive hG _) _ hd
    rw [show ClosedSubgroupScheme.ofHopfIdeal k A (dynamicLeviIdeal k A (K.cocharacter k c)) =
      dynamicLeviScheme k A (K.cocharacter k c) from rfl, dynamicLeviScheme_pointsSubgroup]
    exact hm.levi_le_of_commute hd hh
  obtain ⟨u, huk, hu, huL⟩ := hl.exists_conjugator hG
  obtain ⟨a, hak, ha, b, -, hb, rfl⟩ := exists_relative_cell_factorization c d hd huk hu
  apply hasRelativeLeviContaining_of_conj d hak ha
  intro x hx
  rw [← dynamicParabolic_inter_neg]
  have hpos := mul_mem (mul_mem (inv_mem ha) (hh hx)) ha
  refine ⟨hpos, ?_⟩
  have hneg := ((le_dynamicLevi_iff _).mp hL).2 (huL x hx)
  have he := mul_mem (mul_mem hb hneg) (inv_mem hb)
  rwa [show a⁻¹ * x * a = b * ((a * b)⁻¹ * x * (a * b)) * b⁻¹ by group]

/-- A single minimal witness suffices provided that P shares a maximal
torus of K° with every allowed Q over H. No reductivity of K is needed. -/
theorem IsMinimalRelativeOvergroup.relativeCR_of_partner [Algebra.FiniteType k A]
    (hG : IsReductive k (Spec[k] A)) (hm : IsMinimalRelativeOvergroup k A K H P)
    (hs : ∃ S, IsRelativeParabolicPartner k A K P S ∧ H ≤ S)
    (ht : ∀ Q, IsRelativeRParabolic k A K Q → H ≤ Q → ContainsMaxTorusOf k A K (P ⊓ Q)) :
    IsRelativelyGCompletelyReducible k A K H := by
  have hl := (hasRelativeLeviContaining_iff_exists_partner hm.1.2).mpr hs
  rw [isRelativelyGCompletelyReducible_iff_exists_partner]
  intro Q hq hh
  exact (hasRelativeLeviContaining_iff_exists_partner hh).mp
    (hm.transfer hG hl hq hh (ht Q hq hh))

/-- One minimal parabolic with a partner over H suffices to test
relative complete reducibility, even for disconnected reductive groups. -/
theorem isRelativelyGCompletelyReducible_iff_exists_minimal_partner
    (hG : IsReductive k (Spec[k] A)) (hK : K.IsReductive k) :
    IsRelativelyGCompletelyReducible k A K H ↔
      ∃ P, IsMinimalRelativeOvergroup k A K H P ∧
        ∃ Q, IsRelativeParabolicPartner k A K P Q ∧ H ≤ Q := by
  have := finiteType_of_isReductive hG
  have := Algebra.FiniteType.isNoetherianRing k A
  constructor
  · intro h
    obtain ⟨P, hm, -⟩ := (top_isRelativeRParabolic (R := k) (A := A) (K := K)).exists_minimal_overgroup
      (show H ≤ ⊤ from le_top)
    exact ⟨P, hm, isRelativelyGCompletelyReducible_iff_exists_partner.mp h P hm.1.1 hm.1.2⟩
  · rintro ⟨P, hm, hs⟩
    exact hm.relativeCR_of_partner hG hs fun _ hq _ => hm.1.1.containsMaxTorusOf_inf hK hq

end AlgebraicGeometry.GroupScheme
