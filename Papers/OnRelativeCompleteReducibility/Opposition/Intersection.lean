import CompleteReducibility.Relative.Parabolics.Intersection
import Papers.OnRelativeCompleteReducibility.Opposition.Basic
import Papers.OnRelativeCompleteReducibility.Opposition.ReductiveIntersection
import CompleteReducibility.DisconnectedKempf

/-!
# The relative test by ambient Levi intersections

An intersection that is an ambient Levi suffices for the existential test
on H. This does not identify the original pair of parabolics with a pair
coming from opposite signs. The proof chooses a representative of P with
image in Q and then applies the reductive subgroup lemma to P ∩ Q.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {H P Q : Subgroup (Points (Spec[k] A) (baseSpec k))}

/-- If the intersection is the point group of a reductive closed subgroup,
we can replace Q by a cocharacter partner without losing any point of P ∩ Q.
Reductivity of G is unnecessary in this direction. -/
theorem IsRelativeRParabolic.exists_partner_of_reductive_inf [Algebra.FiniteType k A]
    (hP : IsRelativeRParabolic k A K P) (hQ : IsRelativeRParabolic k A K Q)
    (hK : K.IsReductive k) {M : ClosedSubgroupScheme (Spec[k] A)} (hM : M.IsReductive k)
    (he : P ⊓ Q = M.pointsSubgroup (baseSpec k)) :
    ∃ Q', IsRelativeParabolicPartner k A K P Q' ∧ P ⊓ Q ≤ P ⊓ Q' := by
  obtain ⟨c, rfl, hc⟩ := hP.exists_cocharacter_mem hQ hK
  refine ⟨_, ⟨c, rfl, rfl⟩, ?_⟩
  rw [dynamicParabolic_inter_neg]
  exact dynamicParabolic_inf_le_dynamicLevi_of_reductive_inf _ hc hM he

/-- For a prescribed pair, the intersection can be realised *exactly* by a
representative of P from K iff it is a Levi of P. There is no condition on
the intersection as a Levi of Q, and Q need not be the negative parabolic. -/
theorem IsRelativeRParabolic.isRLeviOf_inf_iff
    (hP : IsRelativeRParabolic k A K P) (hQ : IsRelativeRParabolic k A K Q)
    (hG : IsReductive k (Spec[k] A)) (hK : K.IsReductive k) :
    IsRLeviOf k A (P ⊓ Q) P ↔
      ∃ c : Cocharacter k K.carrier, P = dynamicParabolic k A (K.cocharacter k c) ∧
        P ⊓ Q = dynamicLevi k A (K.cocharacter k c) := by
  have := finiteType_of_isReductive hG
  constructor
  · intro hL
    obtain ⟨c, rfl, hc⟩ := hP.exists_cocharacter_mem hQ hK
    refine ⟨c, rfl, hL.eq_dynamicLevi_of_le hG ?_⟩
    obtain ⟨d, -, hd⟩ := hL
    exact dynamicParabolic_inf_le_dynamicLevi_of_isRLevi hG _ hc ⟨d, hd⟩
  · rintro ⟨c, he, hl⟩
    exact ⟨_, he, hl⟩

/-- A weakening of the intersection test. Only the intersection on points
has to be realised by a reductive closed subgroup. -/
theorem isRelativelyGCompletelyReducible_iff_exists_reductive_inf
    (hG : IsReductive k (Spec[k] A)) (hK : K.IsReductive k) :
    IsRelativelyGCompletelyReducible k A K H ↔
      ∀ P, IsRelativeRParabolic k A K P → H ≤ P →
        ∃ Q, IsRelativeRParabolic k A K Q ∧ H ≤ Q ∧
          ∃ M : ClosedSubgroupScheme (Spec[k] A), M.IsReductive k ∧
            P ⊓ Q = M.pointsSubgroup (baseSpec k) := by
  have := finiteType_of_isReductive hG
  rw [isRelativelyGCompletelyReducible_iff_exists_partner]
  constructor
  · intro h P hP hp
    obtain ⟨Q, hQ, hq⟩ := h P hP hp
    exact ⟨Q, hQ.right, hq, hQ.isRLevi.exists_reductive_points hG⟩
  · intro h P hP hp
    obtain ⟨Q, hQ, hq, M, hM, he⟩ := h P hP hp
    obtain ⟨Q', hQ', hle⟩ := hP.exists_partner_of_reductive_inf hQ hK hM he
    exact ⟨Q', hQ', (le_inf hp hq).trans (hle.trans inf_le_right)⟩

/-- The assertion before Theorem 1.2, using the literal ambient R-Levi test
and allowing disconnected reductive groups. This is an existential test on H.
The Q supplied by that test may have to be replaced. -/
theorem isRelativelyGCompletelyReducible_iff_exists_isRLevi_inf
    (hG : IsReductive k (Spec[k] A)) (hK : K.IsReductive k) :
    IsRelativelyGCompletelyReducible k A K H ↔
      ∀ P, IsRelativeRParabolic k A K P → H ≤ P →
        ∃ Q, IsRelativeRParabolic k A K Q ∧ H ≤ Q ∧ IsRLevi k A (P ⊓ Q) := by
  have := finiteType_of_isReductive hG
  constructor
  · intro h P hP hp
    obtain ⟨Q, hQ, hq⟩ := isRelativelyGCompletelyReducible_iff_exists_partner.mp h P hP hp
    exact ⟨Q, hQ.right, hq, hQ.isRLevi⟩
  · intro h
    refine (isRelativelyGCompletelyReducible_iff_exists_isRLevi_inf_of_lift ?_).mpr
      (fun P hP _ => h P hP)
    intro P Q hP _ hQ hL
    obtain ⟨c, rfl, hc⟩ := hP.exists_cocharacter_mem hQ hK
    exact ⟨c, rfl, dynamicParabolic_inf_le_dynamicLevi_of_isRLevi hG _ hc hL⟩

/-- If opposition requires a common Levi of the two parabolics, the same
existential criterion holds. No uniqueness of the second parabolic is used. -/
theorem isRelativelyGCompletelyReducible_iff_exists_common_levi
    (hG : IsReductive k (Spec[k] A)) (hK : K.IsReductive k) :
    IsRelativelyGCompletelyReducible k A K H ↔
      ∀ P, IsRelativeRParabolic k A K P → H ≤ P →
        ∃ Q, IsRelativeRParabolic k A K Q ∧ H ≤ Q ∧
          IsRLeviOf k A (P ⊓ Q) P ∧ IsRLeviOf k A (P ⊓ Q) Q := by
  refine ⟨fun h _ => h.exists_common_levi, fun h => ?_⟩
  apply (isRelativelyGCompletelyReducible_iff_exists_isRLevi_inf hG hK).mpr
  intro P hP hp
  obtain ⟨Q, hQ, hq, ⟨c, -, hL⟩, -⟩ := h P hP hp
  exact ⟨Q, hQ, hq, c, hL⟩

end AlgebraicGeometry.GroupScheme
