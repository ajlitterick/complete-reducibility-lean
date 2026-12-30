import AlgGroups.Structure.Borel.BorelUnipotent
import Papers.OnRelativeCompleteReducibility.Opposition.Meets

/-!
# Positive combinations of commuting cocharacters

Given a finite family, a common Borel puts U(cᵢ) inside P(cⱼ) for i < j.
This last condition alone suffices, even without reductivity. The weights
may exceed any prescribed lower bounds. Both the parabolic and the Levi
of the resulting cocharacter are the corresponding intersections.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}

omit [IsAlgClosed k] in
/-- Detect a product of morphisms by their values on unit sections. -/
theorem cocharacter_hom_eq_pow_mul [Infinite k] (c d e : Cocharacter k (Spec[k] A)) (m : ℕ)
    (he : ∀ t : kˣ, cocharEval (k := k) e t = cocharEval (k := k) c t ^ m *
      cocharEval (k := k) d t) :
    e.hom = (c.hom : Points (Spec[k] A) (Gm k)) ^ m * d.hom := by
  have := infinite_units_of_infinite_field (k := k)
  apply gmPoints_ext_of_units unitsSeparatePowers_of_infinite_units
  intro t
  rw [map_mul, map_pow, mapPoints_unitSection_cocharacter,
    mapPoints_unitSection_cocharacter, mapPoints_unitSection_cocharacter, he, map_mul, map_pow]

/-- Split the infimum of a nonempty finite tuple at the first entry. -/
theorem iInf_fin_succ_eq {α : Type*} [CompleteLattice α] {n : ℕ} (f : Fin (n + 1) → α) :
    (⨅ i, f i) = f 0 ⊓ ⨅ j : Fin n, f j.succ := by
  refine le_antisymm (le_inf (iInf_le f 0) (le_iInf fun j : Fin n => iInf_le f j.succ)) ?_
  refine le_iInf (Fin.cases inf_le_left ?_)
  exact fun j => inf_le_right.trans (iInf_le (fun i : Fin n => f i.succ) j)

/-- Ordered version of Lemma 2.4. The containment needed at step i
only concerns later parabolics. The product represents the sum in
cocharacter notation and is an equality of ambient morphisms. -/
theorem exists_positive_combination_of_unipotent_le [Algebra.FiniteType k A] {r : ℕ}
    (c : Fin r → Cocharacter k K.carrier)
    (hc : ∀ i j, i < j → CocharFactorsThrough (dynamicLeviIdeal k A (K.cocharacter k (c i)))
      (K.cocharacter k (c j)))
    (hu : ∀ i j, i < j → dynamicUnipotent k A (K.cocharacter k (c i)) ≤
      dynamicParabolic k A (K.cocharacter k (c j)))
    (b : Fin r → ℕ) :
    ∃ (n : Fin r → ℕ) (e : Cocharacter k K.carrier), (∀ i, b i < n i) ∧
      (K.cocharacter k e).hom = (List.ofFn fun i =>
        ((K.cocharacter k (c i)).hom : Points (Spec[k] A) (Gm k)) ^ n i).prod ∧
      dynamicParabolic k A (K.cocharacter k e) =
        ⨅ i, dynamicParabolic k A (K.cocharacter k (c i)) ∧
      dynamicLevi k A (K.cocharacter k e) = ⨅ i, dynamicLevi k A (K.cocharacter k (c i)) := by
  induction r with
  | zero =>
    refine ⟨Fin.elim0, trivialCocharacter k K.carrier, fun i => i.elim0, ?_⟩
    rw [K.cocharacter_trivial, List.ofFn_zero, List.prod_nil, dynamicParabolic_trivial,
      dynamicLevi_trivial, iInf_of_empty, iInf_of_empty]
    exact ⟨rfl, rfl, rfl⟩
  | succ r ih =>
    obtain ⟨n, d, hn, hd, hp, hl⟩ := ih (fun i => c i.succ)
      (fun i j h => hc _ _ (Fin.succ_lt_succ_iff.mpr h))
      (fun i j h => hu _ _ (Fin.succ_lt_succ_iff.mpr h)) (fun i => b i.succ)
    have hcd : CocharFactorsThrough (dynamicLeviIdeal k A (K.cocharacter k (c 0)))
        (K.cocharacter k d) := by
      apply CocharFactorsThrough.levi_symm
      rw [cocharFactorsThrough_iff_forall_cocharEval]
      intro t
      rw [killsIdeal_levi_iff_mem, hl, Subgroup.mem_iInf]
      intro i
      exact (killsIdeal_levi_iff_mem _ _).mp ((cocharFactorsThrough_iff_forall_cocharEval _ _).mp
        (hc 0 i.succ (Fin.succ_pos i)).levi_symm t)
    have hud : dynamicUnipotent k A (K.cocharacter k (c 0)) ≤
        dynamicParabolic k A (K.cocharacter k d) := by
      rw [hp]
      exact le_iInf fun i => hu 0 i.succ (Fin.succ_pos i)
    obtain ⟨m₀, hm⟩ := exists_relative_cocharacter_nsmul_add (c 0) d hcd
    let m := max m₀ (b 0 + 1)
    obtain ⟨e, he, heP, heL⟩ := hm m (le_max_left _ _)
    refine ⟨Fin.cons (α := fun _ => ℕ) m n, e, ?_, ?_, ?_, ?_⟩
    · refine Fin.cases ?_ (fun i => ?_)
      · rw [Fin.cons_zero]
        exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
      · rw [Fin.cons_succ]
        exact hn i
    · rw [cocharacter_hom_eq_pow_mul _ _ _ m he, hd, List.ofFn_succ]
      simp only [List.prod_cons, Fin.cons_zero, Fin.cons_succ]
    · rw [heP, ← dynamicParabolic_inf_of_unipotent_le _ hud, hp, iInf_fin_succ_eq]
    · rw [heL, hl, iInf_fin_succ_eq]

/-- Relative version of Lemma 2.4. A common Borel suffices even
when the closed acting subgroup K is arbitrary. -/
theorem exists_relative_positive_combination_of_borel (hG : IsReductive k (Spec[k] A))
    {r : ℕ} (c : Fin r → Cocharacter k K.carrier)
    (hc : ∀ i j, i < j → CocharFactorsThrough (dynamicLeviIdeal k A (K.cocharacter k (c i)))
      (K.cocharacter k (c j)))
    {B : Ideal A} (hB : IsBorelIdeal k A B)
    (h : ∀ i, ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A B g →
      Spec.mapMulEquiv g ∈ dynamicParabolic k A (K.cocharacter k (c i))) (b : Fin r → ℕ) :
    ∃ (n : Fin r → ℕ) (e : Cocharacter k K.carrier), (∀ i, b i < n i) ∧
      (K.cocharacter k e).hom = (List.ofFn fun i =>
        ((K.cocharacter k (c i)).hom : Points (Spec[k] A) (Gm k)) ^ n i).prod ∧
      dynamicParabolic k A (K.cocharacter k e) =
        ⨅ i, dynamicParabolic k A (K.cocharacter k (c i)) ∧
      dynamicLevi k A (K.cocharacter k e) = ⨅ i, dynamicLevi k A (K.cocharacter k (c i)) := by
  have := finiteType_of_isReductive hG
  refine exists_positive_combination_of_unipotent_le c hc ?_ b
  intro i j _ x hx
  obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective x
  exact h j g (hB.kills_of_mem_dynamicUnipotent hG _ (h i) hx)

/-- Lemma 2.4 with prescribed lower bounds for the positive coefficients
and the equality of the Levis included. Use b = 0 for positivity alone. -/
theorem exists_positive_combination_of_borel (hG : IsReductive k (Spec[k] A))
    {r : ℕ} (c : Fin r → Cocharacter k (Spec[k] A))
    (hc : ∀ i j, i < j → ∀ s t : kˣ,
      Commute (cocharEval (k := k) (c i) s) (cocharEval (k := k) (c j) t))
    {B : Ideal A} (hB : IsBorelIdeal k A B)
    (h : ∀ i, ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A B g →
      Spec.mapMulEquiv g ∈ dynamicParabolic k A (c i)) (b : Fin r → ℕ) :
    ∃ (n : Fin r → ℕ) (e : Cocharacter k (Spec[k] A)), (∀ i, b i < n i) ∧
      e.hom = (List.ofFn fun i => ((c i).hom : Points (Spec[k] A) (Gm k)) ^ n i).prod ∧
      dynamicParabolic k A e = ⨅ i, dynamicParabolic k A (c i) ∧
      dynamicLevi k A e = ⨅ i, dynamicLevi k A (c i) := by
  refine exists_relative_positive_combination_of_borel (K := ClosedSubgroupScheme.top _)
    hG c ?_ hB h b
  intro i j hij
  change CocharFactorsThrough (dynamicLeviIdeal k A (c i)) (c j)
  rw [cocharFactorsThrough_iff_forall_cocharEval]
  exact fun t => (killsIdeal_dynamicLeviIdeal_iff_commute _ _).mpr fun s => hc i j hij s t

end AlgebraicGeometry.GroupScheme
