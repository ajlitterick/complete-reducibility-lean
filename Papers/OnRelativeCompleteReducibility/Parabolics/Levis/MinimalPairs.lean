import Papers.OnRelativeCompleteReducibility.Parabolics.Levis.LeviReduction
import Papers.OnRelativeCompleteReducibility.Parabolics.Reconstruction

/-!
# Opposite minimal pairs and the maximal criterion

If P and Q are minimal over H, commuting representatives give the
same Levi. Thus even for disconnected G, the ambient Levi test works
for a specified minimal pair when K is reductive. Combine with
reconstruction for the equivalent maximal and irreducibility tests.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {H P Q : Subgroup (Points (Spec[k] A) (baseSpec k))}

/-- If P and Q are minimal, any ambient R-Levi intersection already is a
Levi of both whenever they have commuting representatives from K. -/
theorem IsMinimalRelativeOvergroup.partner_iff_isRLevi [Algebra.FiniteType k A]
    (hG : IsReductive k (Spec[k] A)) (hp : IsMinimalRelativeOvergroup k A K H P)
    (hq : IsMinimalRelativeOvergroup k A K H Q) (ht : ContainsMaxTorusOf k A K (P ⊓ Q)) :
    IsRelativeParabolicPartner k A K P Q ↔ IsRLevi k A (P ⊓ Q) := by
  refine ⟨fun h => h.isRLevi, fun hl => ?_⟩
  obtain ⟨c, d, rfl, rfl, hd⟩ := (hp.1.1.containsMaxTorusOf_inf_iff_commuting hq.1.1).mp ht
  apply (isRelativeParabolicPartner_iff_common_levi_and_maxTorus hG hp.1.1).mpr
  have hp' := dynamicLevi_le_dynamicParabolic k A (K.cocharacter k c)
  have hq' := dynamicLevi_le_dynamicParabolic k A (K.cocharacter k d)
  refine ⟨⟨_, rfl, le_antisymm ?_ (le_inf hp' (hp.levi_le_of_commute hd hq.1.2))⟩,
    ⟨_, rfl, le_antisymm ?_ (le_inf (hq.levi_le_of_commute hd.levi_symm hp.1.2) hq')⟩, ht⟩
  · exact dynamicParabolic_inf_le_dynamicLevi_of_isRLevi hG _ hd.levi_symm.eval_mem_parabolic hl
  · rw [inf_comm] at hl ⊢
    exact dynamicParabolic_inf_le_dynamicLevi_of_isRLevi hG _ hd.eval_mem_parabolic hl

/-- A fixed minimal pair in possibly disconnected G. -/
theorem IsMinimalRelativeOvergroup.partner_iff_relativeCR_inf
    (hG : IsReductive k (Spec[k] A)) (hp : IsMinimalRelativeOvergroup k A K H P)
    (hq : IsMinimalRelativeOvergroup k A K H Q) :
    IsRelativeParabolicPartner k A K P Q ↔ IsRelativelyGCompletelyReducible k A K (P ⊓ Q) := by
  have := finiteType_of_isReductive hG
  rw [hp.1.1.relativeCR_inf_iff_levi_and_maxTorus hG hq.1.1]
  exact ⟨fun h => ⟨h.isRLevi, h.containsMaxTorusOf⟩,
    fun h => (hp.partner_iff_isRLevi hG hq h.2).mpr h.1⟩

/-- Fix any one minimal P above H. It suffices to find a second
minimal Q whose intersection with P is an R-Levi of G. -/
theorem IsMinimalRelativeOvergroup.relativeCR_iff_exists_minimal
    (hG : IsReductive k (Spec[k] A)) (hK : K.IsReductive k)
    (hp : IsMinimalRelativeOvergroup k A K H P) :
    IsRelativelyGCompletelyReducible k A K H ↔
      ∃ Q, IsMinimalRelativeOvergroup k A K H Q ∧ IsRLevi k A (P ⊓ Q) := by
  have := finiteType_of_isReductive hG
  constructor
  · intro h
    obtain ⟨Q, hs, hq⟩ := isRelativelyGCompletelyReducible_iff_exists_partner.mp
      h P hp.1.1 hp.1.2
    exact ⟨Q, hs.isMinimalOvergroup hG hp hq, hs.isRLevi⟩
  · rintro ⟨Q, hq, hl⟩
    have h := (hp.partner_iff_isRLevi hG hq (hp.1.1.containsMaxTorusOf_inf hK hq.1.1)).mpr hl
    exact (isRelativelyGCompletelyReducible_iff_exists_minimal_partner hG hK).mpr
      ⟨P, hp, Q, h, hq.1.2⟩

/-- Theorem 1.2. The three conditions use the public definition of
relative CR, maximal proper members with ambient R-Levi intersection
and relative irreducibility in an allowed Levi, respectively. -/
theorem relative_complete_reducibility_iff_maximal_iff_irreducibleInLevi
    [ConnectedSpace (Spec ↧A)] (hG : IsReductive k (Spec[k] A)) (hK : K.IsReductive k) :
    List.TFAE [
      IsRelativelyGCompletelyReducible k A K H,
      ∀ P, IsMaximalRelativeRParabolic k A K P → H ≤ P →
        ∃ Q, IsMaximalRelativeRParabolic k A K Q ∧ H ≤ Q ∧ IsRLevi k A (P ⊓ Q),
      ∃ c : Cocharacter k K.carrier, H ≤ dynamicLevi k A (K.cocharacter k c) ∧
        IsRelativelyIrreducibleInLevi k A K H (K.cocharacter k c)] := by
  tfae_have 1 ↔ 2 := isRelativelyGCompletelyReducible_iff_maximal_test hG hK
  tfae_have 1 ↔ 3 := isRelativelyGCompletelyReducible_iff_exists_irreducibleInLevi hG hK
  tfae_finish

/-- Disconnected extension, replacing maximal proper members with
maximal non-Levi members and adding a minimal-pair criterion. -/
theorem relative_complete_reducibility_tfae
    (hG : IsReductive k (Spec[k] A)) (hK : K.IsReductive k) :
    List.TFAE [
      IsRelativelyGCompletelyReducible k A K H,
      ∀ P, IsMaximalRelativeNonLevi k A K P → H ≤ P →
        ∃ Q, IsMaximalRelativeNonLevi k A K Q ∧ H ≤ Q ∧ IsRLevi k A (P ⊓ Q),
      ∃ c : Cocharacter k K.carrier, H ≤ dynamicLevi k A (K.cocharacter k c) ∧
        IsRelativelyIrreducibleInLevi k A K H (K.cocharacter k c),
      ∃ P Q, IsMinimalRelativeOvergroup k A K H P ∧ IsMinimalRelativeOvergroup k A K H Q ∧
        IsRLevi k A (P ⊓ Q)] := by
  tfae_have 1 ↔ 2 := isRelativelyGCompletelyReducible_iff_maximalNonLevi_test hG hK
  tfae_have 1 ↔ 3 := isRelativelyGCompletelyReducible_iff_exists_irreducibleInLevi hG hK
  tfae_have 1 → 4 := by
    intro h
    obtain ⟨P, hp, Q, hq, hh⟩ :=
      (isRelativelyGCompletelyReducible_iff_exists_minimal_partner hG hK).mp h
    exact ⟨P, Q, hp, hq.isMinimalOvergroup hG hp hh, hq.isRLevi⟩
  tfae_have 4 → 1 := by
    rintro ⟨P, Q, hp, hq, hl⟩
    exact (hp.relativeCR_iff_exists_minimal hG hK).mpr ⟨Q, hq, hl⟩
  tfae_finish

end AlgebraicGeometry.GroupScheme
