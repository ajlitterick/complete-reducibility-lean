import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Preorder.Finite
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separating strict comparisons by maximal nonconstant coarsenings

In any additive subgroup of integral weights on a finite set a given
strict comparison survives in some maximal nonconstant coarsening.
In particular, if every nonconstant weight has a two-valued coarsening,
one can prescribe a strict comparison to retain. No saturation or scalar
weights are needed.
-/

namespace AlgebraicGeometry.GroupScheme.«GL»

variable {α : Type*} {W : AddSubgroup (α → ℤ)}

/-- Both levels are attained. -/
def HasTwoValues (v : α → ℤ) : Prop :=
  ∃ i j, v i < v j ∧ ∀ a, v a = v i ∨ v a = v j

/-- The weak comparisons of w. Inclusion of these relations is
coarsening, allowing ties but no reversals. -/
def weightOrder (w : α → ℤ) : Set (α × α) :=
  {p | w p.1 ≤ w p.2}

theorem weightOrder_le_iff {w v : α → ℤ} :
    weightOrder w ≤ weightOrder v ↔ ∀ i j, w i ≤ w j → v i ≤ v j :=
  ⟨fun h i j => @h (i,j), fun h p => h p.1 p.2⟩

/-- The coarsenings have to belong to the same additive subgroup. -/
def AdmitsTwoValuedCoarsenings (W : AddSubgroup (α → ℤ)) : Prop :=
  ∀ w ∈ W, (∃ i j, w i < w j) → ∃ v ∈ W, HasTwoValues v ∧ weightOrder w ≤ weightOrder v

variable [Fintype α]

/-- If v coarsens w and ties i,j, subtract as much of v as
possible while respecting all weak comparisons in w. Clearing
denominators gives an integral weight with one more tie and still
strictly separating i and j. -/
theorem exists_strict_coarsening_of_tie {w v : α → ℤ} (hw : w ∈ W) (hv : v ∈ W)
    (ht : ∃ l r, v l < v r) (hle : weightOrder w ≤ weightOrder v)
    {i j : α} (hij : w i < w j) (he : v i = v j) :
    ∃ u ∈ W, weightOrder w < weightOrder u ∧ u i < u j := by
  classical
  obtain ⟨l, r, hlr⟩ := ht
  have hle' := weightOrder_le_iff.mp hle
  let S := Finset.univ.filter (fun p : α × α => v p.1 < v p.2)
  have hn : S.Nonempty := ⟨(l, r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlr⟩⟩
  let ratio (x y : α) := ((w y - w x : ℤ) : ℚ) / ((v y - v x : ℤ) : ℚ)
  obtain ⟨⟨a, b⟩, hab, hmin⟩ := S.exists_min_image (fun p => ratio p.1 p.2) hn
  have hav : v a < v b := (Finset.mem_filter.mp hab).2
  have haw : w a < w b := lt_of_not_ge (fun h => hav.not_ge (hle' _ _ h))
  let u := (v b - v a) • w - (w b - w a) • v
  have hu : u ∈ W := W.sub_mem (W.zsmul_mem hw _) (W.zsmul_mem hv _)
  have diff (x y) : u y - u x =
      (v b - v a) * (w y - w x) - (w b - w a) * (v y - v x) := by
    simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨u, hu, ⟨weightOrder_le_iff.mpr ?_, ?_⟩, ?_⟩
  · intro x y hxy
    apply sub_nonneg.mp
    rw [diff]
    rcases (hle' x y hxy).eq_or_lt with hz | hz
    · rw [hz, sub_self, mul_zero, sub_zero]
      exact mul_nonneg (sub_nonneg.mpr hav.le) (sub_nonneg.mpr hxy)
    · have hm : ratio a b ≤ ratio x y :=
        hmin (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
      have hm' := (div_le_div_iff₀
        (by exact_mod_cast sub_pos.mpr hav : (0 : ℚ) < ((v b - v a : ℤ) : ℚ))
        (by exact_mod_cast sub_pos.mpr hz : (0 : ℚ) < ((v y - v x : ℤ) : ℚ))).mp hm
      rw [mul_comm (v b - v a)]
      apply sub_nonneg.mpr
      exact_mod_cast hm'
  · intro h
    have heq : u b - u a = 0 := by rw [diff, mul_comm, sub_self]
    exact haw.not_ge (weightOrder_le_iff.mp h b a (sub_nonpos.mp heq.le))
  · apply sub_pos.mp
    rw [diff, he, sub_self, mul_zero, sub_zero]
    exact mul_pos (sub_pos.mpr hav) (sub_pos.mpr hij)

/-- Maximality among coarsenings preserving a particular comparison
already gives maximality among *all* nonconstant coarsenings. -/
theorem exists_maximal_weight_separating {w : α → ℤ} (hw : w ∈ W)
    {i j : α} (hij : w i < w j) :
    ∃ u ∈ W, weightOrder w ≤ weightOrder u ∧ u i < u j ∧
      ∀ v ∈ W, (∃ a b, v a < v b) → weightOrder u ≤ weightOrder v →
        weightOrder v ≤ weightOrder u := by
  let D := {s | ∃ u ∈ W, s = weightOrder u ∧ weightOrder w ≤ s ∧ u i < u j}
  have hn : D.Nonempty := ⟨_, w, hw, rfl, le_rfl, hij⟩
  obtain ⟨s, hs⟩ := (Set.toFinite D).exists_maximal hn
  obtain ⟨u, hu, rfl, hw', hu'⟩ := hs.1
  refine ⟨u, hu, hw', hu', fun v hv ht hle => ?_⟩
  have hvij : v i < v j := by
    by_contra! hge
    have he := le_antisymm (weightOrder_le_iff.mp hle _ _ hu'.le) hge
    obtain ⟨z, hz, hlt, hzij⟩ := exists_strict_coarsening_of_tie hu hv ht hle hu' he
    exact hlt.not_ge (hs.2 ⟨z, hz, rfl, hw'.trans hlt.le, hzij⟩ hlt.le)
  exact hs.2 ⟨v, hv, rfl, hw'.trans hle, hvij⟩ hle

omit [Fintype α] in
theorem HasTwoValues.nonconstant {v : α → ℤ} (h : HasTwoValues v) : ∃ i j, v i < v j := by
  obtain ⟨i, j, hij, -⟩ := h
  exact ⟨i, j, hij⟩

/-- Coarsen as far as possible while retaining i < j in the weight
order. Any two-valued coarsening must still distinguish them. -/
theorem AdmitsTwoValuedCoarsenings.separate (h : AdmitsTwoValuedCoarsenings W)
    {w : α → ℤ} (hw : w ∈ W) {i j : α} (hij : w i < w j) :
    ∃ v ∈ W, HasTwoValues v ∧ weightOrder w ≤ weightOrder v ∧ v i < v j := by
  obtain ⟨u, hu, hw', hu', hm⟩ := exists_maximal_weight_separating hw hij
  obtain ⟨v, hv, ht, hle⟩ := h u hu ⟨i, j, hu'⟩
  refine ⟨v, hv, ht, hw'.trans hle, lt_of_not_ge (fun hge => ?_)⟩
  exact hu'.not_ge (weightOrder_le_iff.mp (hm v hv ht.nonconstant hle) _ _ hge)

end AlgebraicGeometry.GroupScheme.«GL»
