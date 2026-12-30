import Papers.OnRelativeCompleteReducibility.Opposition.Incidence.FamilyConjugator

/-!
# Simultaneous Levi witnesses for a commuting family

The intersection of the Levis can be realised by one allowed
cocharacter, with a parabolic containing the intersection of the
parabolics. Thus relative complete reducibility supplies a single
conjugator inside all the given parabolics. The family need not
be finite or have a common Borel subgroup.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {H P Q : Subgroup (Points (Spec[k] A) (baseSpec k))}

variable [IsAlgClosed k] [Algebra.FiniteType k A]

variable {Idx : Type*}

/-- Among the cocharacters with Levi containing the intersection
and parabolic containing the parabolic intersection, minimise the
Levi. One more two-term sum forces equality. This includes the
empty family, with both intersections equal to the whole group. -/
theorem exists_cocharacter_levi_iInf (c : Idx → Cocharacter k K.carrier)
    (hc : ∀ i j, CocharFactorsThrough (dynamicLeviIdeal k A (K.cocharacter k (c i)))
      (K.cocharacter k (c j))) :
    ∃ e : Cocharacter k K.carrier,
      (⨅ i, dynamicParabolic k A (K.cocharacter k (c i))) ≤ dynamicParabolic k A (K.cocharacter k e) ∧
      dynamicLevi k A (K.cocharacter k e) = ⨅ i, dynamicLevi k A (K.cocharacter k (c i)) := by
  have := Algebra.FiniteType.isNoetherianRing k A
  let L := ⨅ i, dynamicLevi k A (K.cocharacter k (c i))
  let S := ⨅ i, dynamicParabolic k A (K.cocharacter k (c i))
  let D := {M | L ≤ M ∧ ∃ e : Cocharacter k K.carrier,
    M = dynamicLevi k A (K.cocharacter k e) ∧ S ≤ dynamicParabolic k A (K.cocharacter k e)}
  have hne : D.Nonempty := by
    refine ⟨⊤, le_top, trivialCocharacter k K.carrier, ?_⟩
    rw [K.cocharacter_trivial, dynamicLevi_trivial, dynamicParabolic_trivial]
    exact ⟨rfl, le_top⟩
  have hm : ∃ M, Minimal (· ∈ D) M := by
    refine exists_minimal_of_closed_points (fun M h => ?_) hne
    obtain ⟨e, rfl, -⟩ := h.2
    exact ⟨dynamicLeviIdeal k A (K.cocharacter k e), fun g => killsIdeal_levi_iff_mem _ g⟩
  obtain ⟨M, hm⟩ := hm
  obtain ⟨hL, e, rfl, he⟩ := hm.1
  refine ⟨e, he, le_antisymm (le_iInf fun i => ?_) hL⟩
  have hd : CocharFactorsThrough (dynamicLeviIdeal k A (K.cocharacter k e))
      (K.cocharacter k (c i)) := by
    rw [cocharFactorsThrough_iff_forall_cocharEval]
    intro t
    apply (killsIdeal_levi_iff_mem _ _).mpr
    apply hL
    exact Subgroup.mem_iInf.mpr fun j => (killsIdeal_levi_iff_mem _ _).mp
      ((cocharFactorsThrough_iff_forall_cocharEval _ _).mp (hc j i) t)
  obtain ⟨m, hf⟩ := exists_relative_cocharacter_nsmul_add e (c i) hd
  obtain ⟨f, -, hp, hl⟩ := hf m le_rfl
  have hmem : dynamicLevi k A (K.cocharacter k f) ∈ D := by
    refine ⟨?_, f, rfl, ?_⟩
    · rw [hl]
      exact le_inf hL (iInf_le _ i)
    · rw [hp]
      exact (le_inf he (iInf_le _ i)).trans (dynamicParabolic_inf_le_sum_of_commute _ _ hd)
  exact (hm.2 hmem (hl.le.trans inf_le_left)).trans (hl.le.trans inf_le_right)

omit [Algebra.FiniteType k A] in
/-- Relative complete reducibility gives simultaneous witnesses
for any family of commuting cocharacters with H in every parabolic.
One point of K conjugates H into all their Levis and stabilises
all the parabolics. -/
theorem IsRelativelyGCompletelyReducible.exists_conjugator_of_commuting
    (hG : IsReductive k (Spec[k] A)) (h : IsRelativelyGCompletelyReducible k A K H)
    (c : Idx → Cocharacter k K.carrier)
    (hc : ∀ i j, CocharFactorsThrough (dynamicLeviIdeal k A (K.cocharacter k (c i)))
      (K.cocharacter k (c j)))
    (hh : ∀ i, H ≤ dynamicParabolic k A (K.cocharacter k (c i))) :
    ∃ a ∈ K.pointsSubgroup (baseSpec k), ∀ i,
      a ∈ dynamicParabolic k A (K.cocharacter k (c i)) ∧
        ∀ x ∈ H, a⁻¹ * x * a ∈ dynamicLevi k A (K.cocharacter k (c i)) := by
  have := finiteType_of_isReductive hG
  obtain ⟨e, he, hl⟩ := exists_cocharacter_levi_iInf c hc
  have hs : HasRelativeLeviContaining k A K (dynamicParabolic k A (K.cocharacter k e)) H :=
    h e ((le_iInf hh).trans he)
  obtain ⟨a, ha, hg⟩ := hs.exists_conjugator_for_all hG
  exact ⟨a, ha, fun i => hg (c i) (hh i) (hl.le.trans (iInf_le _ i))⟩

omit [Algebra.FiniteType k A] in
/-- A simultaneous criterion with any fixed nonempty index type.
The reverse implication uses constant families. -/
theorem isRelativelyGCompletelyReducible_iff_simultaneous (Idx : Type*) [Nonempty Idx]
    (hG : IsReductive k (Spec[k] A)) :
    IsRelativelyGCompletelyReducible k A K H ↔
    ∀ c : Idx → Cocharacter k K.carrier,
      (∀ i j, CocharFactorsThrough (dynamicLeviIdeal k A (K.cocharacter k (c i)))
        (K.cocharacter k (c j))) →
      (∀ i, H ≤ dynamicParabolic k A (K.cocharacter k (c i))) →
      ∃ a ∈ K.pointsSubgroup (baseSpec k), ∀ i,
        a ∈ dynamicParabolic k A (K.cocharacter k (c i)) ∧
          ∀ x ∈ H, a⁻¹ * x * a ∈ dynamicLevi k A (K.cocharacter k (c i)) := by
  refine ⟨fun h => h.exists_conjugator_of_commuting hG, ?_⟩
  intro h c hc
  obtain ⟨i⟩ := ‹Nonempty Idx›
  obtain ⟨a, ha, he⟩ := h (fun _ => c) (fun _ _ => cocharFactorsThrough_dynamicLeviIdeal _)
    (fun _ => hc)
  exact hasRelativeLeviContaining_of_conj c ha (he i).1 (he i).2

end AlgebraicGeometry.GroupScheme
