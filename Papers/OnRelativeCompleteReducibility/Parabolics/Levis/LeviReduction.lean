import Papers.OnRelativeCompleteReducibility.Opposition.MinimalOpposition
import Papers.OnRelativeCompleteReducibility.Parabolics.InsideSubgroup

/-!
# Relative irreducibility in a Levi and Theorem 1.2

The Levi is represented by its actual coordinate ring, the acting
subgroup by the pullback of K and H by its preimage on points.
Relative irreducibility in L(c) is exactly minimality of P(c) over H.
The proof of (i) ↔ (iii) allows disconnected reductive groups.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {H P Q : Subgroup (Points (Spec[k] A) (baseSpec k))}

/-- The public definition of relative irreducibility in L(c) with
acting group K ∩ L(c). Use together with H ≤ L(c). -/
def IsRelativelyIrreducibleInLevi (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A]
    (K : ClosedSubgroupScheme (Spec[k] A)) (H : Subgroup (Points (Spec[k] A) (baseSpec k)))
    (c : Cocharacter k (Spec[k] A)) : Prop :=
  let J := dynamicLeviIdeal k A c
  IsRelativelyGIrreducible k (A ⧸ J) (K.restrictToHopfIdeal J)
    (H.comap (hopfQuotientPoints (k := k) J))

theorem isRelativelyIrreducibleInLevi_iff (c : Cocharacter k (Spec[k] A))
    (h : H ≤ dynamicLevi k A c) :
    IsRelativelyIrreducibleInLevi k A K H c ↔
      ∀ d : Cocharacter k K.carrier,
        CocharFactorsThrough (dynamicLeviIdeal k A c) (K.cocharacter k d) →
        H ≤ dynamicParabolic k A (K.cocharacter k d) →
        dynamicLevi k A c ≤ dynamicParabolic k A (K.cocharacter k d) := by
  rw [← dynamicLeviScheme_pointsSubgroup k A c] at h ⊢
  exact isRelativelyGIrreducible_restrictToHopfIdeal_iff K (dynamicLeviIdeal k A c) h

variable [IsAlgClosed k]

/-- The forward step from a minimal parabolic to an irreducible
subgroup of its Levi uses no reductivity. -/
theorem IsMinimalRelativeOvergroup.irreducibleInLevi [Algebra.FiniteType k A]
    {c : Cocharacter k K.carrier}
    (hm : IsMinimalRelativeOvergroup k A K H (dynamicParabolic k A (K.cocharacter k c)))
    (h : H ≤ dynamicLevi k A (K.cocharacter k c)) :
    IsRelativelyIrreducibleInLevi k A K H (K.cocharacter k c) :=
  (isRelativelyIrreducibleInLevi_iff _ h).mpr fun _ => hm.levi_le_of_commute

/-- Any minimal allowed parabolic with the subgroup in its given Levi
is equivalent to irreducibility inside that Levi. -/
theorem isRelativelyIrreducibleInLevi_iff_minimal (hG : IsReductive k (Spec[k] A))
    (c : Cocharacter k K.carrier) (h : H ≤ dynamicLevi k A (K.cocharacter k c)) :
    IsRelativelyIrreducibleInLevi k A K H (K.cocharacter k c) ↔
      IsMinimalRelativeOvergroup k A K H (dynamicParabolic k A (K.cocharacter k c)) :=
  (isRelativelyIrreducibleInLevi_iff _ h).trans (isMinimalRelativeOvergroup_iff hG c h).symm

/-- (i) ⇒ (iii) for finite type affine G and arbitrary closed K. -/
theorem IsRelativelyGCompletelyReducible.exists_irreducibleInLevi [Algebra.FiniteType k A]
    (h : IsRelativelyGCompletelyReducible k A K H) :
    ∃ c : Cocharacter k K.carrier, H ≤ dynamicLevi k A (K.cocharacter k c) ∧
      IsRelativelyIrreducibleInLevi k A K H (K.cocharacter k c) := by
  have := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨P, hm, -⟩ := (top_isRelativeRParabolic (R := k) (A := A) (K := K)).exists_minimal_overgroup
    (show H ≤ ⊤ from le_top)
  obtain ⟨d, he⟩ := hm.1.1
  subst P
  obtain ⟨c, hp, hc⟩ := h d hm.1.2
  rw [hp] at hm
  exact ⟨c, hc, hm.irreducibleInLevi hc⟩

/-- (i) ↔ (iii) of Theorem 1.2, also valid for disconnected G. -/
theorem isRelativelyGCompletelyReducible_iff_exists_irreducibleInLevi
    (hG : IsReductive k (Spec[k] A)) (hK : K.IsReductive k) :
    IsRelativelyGCompletelyReducible k A K H ↔
      ∃ c : Cocharacter k K.carrier, H ≤ dynamicLevi k A (K.cocharacter k c) ∧
        IsRelativelyIrreducibleInLevi k A K H (K.cocharacter k c) := by
  have := finiteType_of_isReductive hG
  refine ⟨fun h => h.exists_irreducibleInLevi, ?_⟩
  rintro ⟨c, hc, hi⟩
  exact (isRelativelyGCompletelyReducible_iff_exists_minimal_partner hG hK).mpr
    ⟨_, (isRelativelyIrreducibleInLevi_iff_minimal hG c hc).mp hi,
      _, ⟨c, rfl, rfl⟩, ((le_dynamicLevi_iff _).mp hc).2⟩

/-- Signed partners containing H preserve minimality over H. -/
theorem IsRelativeParabolicPartner.isMinimalOvergroup (hG : IsReductive k (Spec[k] A))
    (h : IsRelativeParabolicPartner k A K P Q)
    (hm : IsMinimalRelativeOvergroup k A K H P) (hq : H ≤ Q) :
    IsMinimalRelativeOvergroup k A K H Q := by
  have := finiteType_of_isReductive hG
  obtain ⟨c, rfl, rfl⟩ := h
  have hl := (le_dynamicLevi_iff _).mpr ⟨hm.1.2, hq⟩
  have hi := hm.irreducibleInLevi hl
  rw [← K.cocharacter_neg]
  have hn : H ≤ dynamicLevi k A (K.cocharacter k c.neg) := by
    rwa [K.cocharacter_neg, dynamicLevi_neg]
  apply (isRelativelyIrreducibleInLevi_iff_minimal hG _ hn).mp
  rw [isRelativelyIrreducibleInLevi_iff _ hn, K.cocharacter_neg, dynamicLevi_neg,
    dynamicLeviIdeal_neg]
  exact (isRelativelyIrreducibleInLevi_iff _ hl).mp hi

end AlgebraicGeometry.GroupScheme
