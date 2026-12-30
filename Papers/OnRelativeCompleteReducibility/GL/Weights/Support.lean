import Papers.OnRelativeCompleteReducibility.GL.Weights.WeightOrder
import Papers.OnRelativeCompleteReducibility.Parabolics.InsideSubgroup

/-!
# The support graph and the diagonal torus

Each nonzero matrix entry in row i and column j gives an edge j → i.
For the full diagonal torus, relative irreducibility means the graph
is strongly connected. Relative complete reducibility means every edge
lies on a directed cycle. The results hold over every field, using the
torus as a subgroup scheme even when its rational points are trivial.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme
namespace «GL»

section Ring

variable {R : Type u} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]
  (H : Subgroup (Points (Spec[R] (GLHopf R n)) (baseSpec R)))

/-- A nonzero entry of some element of H. The arrow goes from
the column to the row. -/
def supportEdge (j i : n) : Prop :=
  ∃ g : Matrix.GeneralLinearGroup n R, ofMatrix R g ∈ H ∧ g.val i j ≠ 0

/-- A weight is nondecreasing on all paths just when H preserves
the filtration it defines. -/
theorem le_parabolic_iff_reachable (w : n → ℤ) :
    H ≤ dynamicParabolic R _ (cocharOfWeights R w) ↔
      ∀ i j, Relation.ReflTransGen (supportEdge H) i j → w i ≤ w j := by
  constructor
  · intro h i j hp
    induction hp with
    | refl => exact le_rfl
    | @tail b c _ he ih =>
      obtain ⟨g, hg, hn⟩ := he
      exact ih.trans (le_of_not_gt fun hl =>
        hn ((mem_dynamicParabolic_cocharOfWeights_iff R w g).mp (h hg) c b hl))
  · intro h x hx
    obtain ⟨g, rfl⟩ := (ofMatrix R (n := n)).surjective x
    apply (mem_dynamicParabolic_cocharOfWeights_iff _ _ _).mpr
    intro i j hij
    by_contra hn
    exact hij.not_ge (h j i (.single ⟨g, hx, hn⟩))

theorem le_levi_iff_support (w : n → ℤ) :
    H ≤ dynamicLevi R _ (cocharOfWeights R w) ↔
      ∀ i j, supportEdge H i j → w i = w j := by
  constructor
  · rintro h i j ⟨g, hg, hn⟩
    exact (of_not_not (fun hne => hn ((mem_dynamicLevi_cocharOfWeights_iff R w g).mp
      (h hg) j i hne))).symm
  · intro h x hx
    obtain ⟨g, rfl⟩ := (ofMatrix R (n := n)).surjective x
    apply (mem_dynamicLevi_cocharOfWeights_iff _ _ _).mpr
    intro i j hij
    by_contra hn
    exact hij (h j i ⟨g, hx, hn⟩).symm

/-- Failure of reachability has a two-weight witness. The high
weight space is the set of coordinates reachable from i. -/
theorem exists_weights_of_not_reachable {i j : n}
    (h : ¬ Relation.ReflTransGen (supportEdge H) i j) :
    ∃ w : n → ℤ, H ≤ dynamicParabolic R _ (cocharOfWeights R w) ∧
      w i = 1 ∧ w j = 0 ∧ ∀ a, w a = 0 ∨ w a = 1 := by
  classical
  let w : n → ℤ := fun a => if Relation.ReflTransGen (supportEdge H) i a then 1 else 0
  refine ⟨w, (le_parabolic_iff_reachable H w).mpr ?_, by simp [w, Relation.ReflTransGen.refl],
    by simp [w, h], fun a => by unfold w; split <;> simp⟩
  intro a b hab
  by_cases ha : Relation.ReflTransGen (supportEdge H) i a
  · simp [w, ha, ha.trans hab]
  · simp only [w, ite_eq_right ha]
    split <;> decide

end Ring

variable {k : Type u} [Field k] {n : ℕ}
  {H : Subgroup (Points (Spec[k] (GLHopf k (Fin n))) (baseSpec k))}

/-- The split diagonal subgroup scheme. -/
noncomputable abbrev diagonalTorus (k : Type u) [Field k] (n : ℕ) :=
  ClosedSubgroupScheme.ofHopfIdeal k (GLHopf k (Fin n)) (glTorusIdeal k n)

/-- All integer weights are available over k itself. -/
theorem diagonalTorus_lift (w : Fin n → ℤ) :
    ∃ c : Cocharacter k (diagonalTorus k n).carrier,
      (diagonalTorus k n).cocharacter k c = cocharOfWeights k w := by
  apply (ClosedSubgroupScheme.exists_cocharacter_ofHopfIdeal_iff _ _).mpr
  intro a ha
  rw [cocharAlg_cocharOfWeights]
  change GLHopf.cocharBialgHom k w a = 0
  have hw : ∀ i, w i = ∑ l, w l * glWeights n i l :=
    fun i => by simp [glWeights, ClassicalRoots.eps, Pi.single_apply, mul_ite]
  rw [cocharBialgHom_eq_wtEval k w w hw, (mem_wtTorusIdeal k (glWeights n) a).mp ha, map_zero]

theorem diagonalTorus_weights (c : Cocharacter k (diagonalTorus k n).carrier) :
    ∃ w : Fin n → ℤ, (diagonalTorus k n).cocharacter k c = cocharOfWeights k w :=
  exists_cocharOfWeights_of_diagonal _ ((ClosedSubgroupScheme.exists_cocharacter_ofHopfIdeal_iff
    (glTorusIdeal k n) _).mp ⟨c, rfl⟩)

theorem diagonalTorus_irreducible_iff :
    IsRelativelyGIrreducible k _ (diagonalTorus k n) H ↔
      ∀ i j, Relation.ReflTransGen (supportEdge H) i j := by
  constructor
  · intro h i j
    by_contra hn
    obtain ⟨w, hh, hi, hj, -⟩ := exists_weights_of_not_reachable H hn
    obtain ⟨c, hc⟩ := diagonalTorus_lift (k := k) w
    have ht := h c (hc.symm ▸ hh)
    rw [hc, parabolic_eq_top_iff_weights] at ht
    have := ht i j
    omega
  · intro h c hh
    obtain ⟨w, hw⟩ := diagonalTorus_weights c
    rw [hw] at hh ⊢
    exact (parabolic_eq_top_iff_weights w).mpr fun i j =>
      (le_parabolic_iff_reachable H w).mp hh i j (h i j)

/-- Relative complete reducibility for the full diagonal torus is
equivalent to the existence of a return path for every edge. -/
theorem diagonalTorus_relativeCR_iff :
    IsRelativelyGCompletelyReducible k _ (diagonalTorus k n) H ↔
      ∀ i j, supportEdge H i j → Relation.ReflTransGen (supportEdge H) j i := by
  constructor
  · intro h i j hij
    by_contra hn
    obtain ⟨w, hh, hj, hi, -⟩ := exists_weights_of_not_reachable H hn
    obtain ⟨c, hc⟩ := diagonalTorus_lift (k := k) w
    obtain ⟨d, he, hd⟩ := h c (hc.symm ▸ hh)
    obtain ⟨v, hv⟩ := diagonalTorus_weights d
    rw [hc, hv] at he
    rw [hv] at hd
    have hle := (parabolic_le_iff_weights v w).mp he.ge j i
      ((le_levi_iff_support H v).mp hd i j hij).ge
    omega
  · intro h c hh
    obtain ⟨w, hw⟩ := diagonalTorus_weights c
    refine ⟨c, rfl, ?_⟩
    rw [hw] at hh ⊢
    have hle := (le_parabolic_iff_reachable H w).mp hh
    exact (le_levi_iff_support H w).mpr fun i j hij =>
      le_antisymm (hle i j (.single hij)) (hle j i (h i j hij))

end «GL»
end AlgebraicGeometry.GroupScheme
