import Papers.OnRelativeCompleteReducibility.Opposition.LeviMeets

/-! # Descent to a commuting factor of the acting group -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {K L : ClosedSubgroupScheme (Spec[k] A)}
  {H : Subgroup (Points (Spec[k] A) (baseSpec k))}

/-- Relative complete reducibility descends to any subgroup L ≤ K
such that K acts on L by inner automorphisms of L. No normalisation
hypothesis on H or reductivity hypothesis on either acting group. -/
theorem IsRelativelyGCompletelyReducible.central_factor (hr : IsRelativelyGCompletelyReducible k A K H)
    (hG : IsReductive k (Spec[k] A))
    (hl : L.pointsSubgroup (baseSpec k) ≤ K.pointsSubgroup (baseSpec k))
    (hk : ∀ u ∈ K.pointsSubgroup (baseSpec k), ∃ v ∈ L.pointsSubgroup (baseSpec k),
      u⁻¹ * v ∈ Subgroup.centralizer (L.pointsSubgroup (baseSpec k) : Set _)) :
    IsRelativelyGCompletelyReducible k A L H := by
  intro a ha
  obtain ⟨c, hc⟩ := K.exists_cocharacter_of_eval_mem (L.cocharacter k a)
    (fun t => hl (mapMulEquiv_cocharEval_mem L a t))
  obtain ⟨u, hu, hp, hh⟩ := HasRelativeLeviContaining.exists_conjugator hG
    (c := c) (H := H) (K := K) (hr c (hc.symm ▸ ha))
  rw [hc] at hp hh
  obtain ⟨v, hv, hz⟩ := hk u hu
  have hle : u⁻¹ * v ∈ dynamicLevi k A (L.cocharacter k a) := by
    rw [dynamicLevi_eq_centralizer]
    exact Subgroup.mem_centralizer_iff.mpr (Set.forall_mem_range.mpr fun t =>
      Subgroup.mem_centralizer_iff.mp hz _ (mapMulEquiv_cocharEval_mem L a t))
  apply hasRelativeLeviContaining_of_conj a hv
  · simpa only [mul_inv_cancel_left] using (dynamicParabolic _ _ _).mul_mem
      (dynamicUnipotent_le_dynamicParabolic _ _ _ hp) (dynamicLevi_le_dynamicParabolic _ _ _ hle)
  · intro x hx
    have hm := (dynamicLevi _ _ _).mul_mem
      ((dynamicLevi _ _ _).mul_mem ((dynamicLevi _ _ _).inv_mem hle) (hh x hx)) hle
    simpa only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left] using hm

end AlgebraicGeometry.GroupScheme
