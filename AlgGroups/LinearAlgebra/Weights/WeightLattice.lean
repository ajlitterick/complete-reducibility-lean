import AlgGroups.LinearAlgebra.Weights.TwoWeightCuts
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Subgroup.Finite

/-!
# When are two-valued coarsenings always available?

An integer weight lattice has the two-value property exactly when,
after clearing denominators and ignoring scalar shifts, its only
constraints are equalities of coordinates.
-/

namespace AlgebraicGeometry.GroupScheme.«GL»

variable {α : Type*} {W : AddSubgroup (α → ℤ)}

/-- Integral weights represented up to a positive integer multiple
and a scalar shift. Both operations preserve every weak comparison. -/
def weightsModScalars (W : AddSubgroup (α → ℤ)) : AddSubgroup (α → ℤ) where
  carrier := {v | ∃ m b : ℤ, 0 < m ∧ (fun i => m * v i + b) ∈ W}
  zero_mem' := ⟨1, 0, by decide, by simpa only [one_mul, add_zero] using W.zero_mem⟩
  add_mem' := by
    rintro v z ⟨m, a, hm, hv⟩ ⟨n, b, hn, hz⟩
    refine ⟨m * n, n * a + m * b, mul_pos hm hn, ?_⟩
    convert W.add_mem (W.zsmul_mem hv n) (W.zsmul_mem hz m) using 1
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  neg_mem' := by
    rintro v ⟨m, a, hm, hv⟩
    refine ⟨m, -a, hm, ?_⟩
    convert W.neg_mem hv using 1
    ext i
    simp only [Pi.neg_apply]
    ring

theorem eq_of_mem_weightsModScalars {z : α → ℤ} (hz : z ∈ weightsModScalars W)
    {i j : α} (h : ∀ v ∈ W, v i = v j) : z i = z j := by
  obtain ⟨m, b, hm, hv⟩ := hz
  exact mul_left_cancel₀ hm.ne' (add_right_cancel (h _ hv))

theorem constant_mem_weightsModScalars (W : AddSubgroup (α → ℤ)) (b : ℤ) :
    (fun _ => b) ∈ weightsModScalars W := by
  refine ⟨1, -b, by decide, ?_⟩
  convert W.zero_mem using 1
  ext i
  simp

variable [Fintype α]

/-- A single allowed weight separates every pair that any allowed
weight separates. This holds before assuming the two-value property. -/
theorem exists_weight_separating (W : AddSubgroup (α → ℤ)) :
    ∃ w ∈ W, ∀ i j, w i = w j ↔ ∀ v ∈ W, v i = v j := by
  let D := {s : Set (α × α) | ∃ w ∈ W, s = {p | w p.1 ≠ w p.2}}
  have hn : D.Nonempty := ⟨_, 0, W.zero_mem, rfl⟩
  obtain ⟨s, hs⟩ := (Set.toFinite D).exists_maximal hn
  obtain ⟨w, hw, rfl⟩ := hs.1
  refine ⟨w, hw, fun i j => ⟨?_, fun h => h w hw⟩⟩
  intro hij v hv
  obtain ⟨⟨a, b⟩, -, hmax⟩ := (Finset.univ : Finset (α × α)).exists_max_image
    (fun p => v p.1 - v p.2) ⟨(i,i), Finset.mem_univ _⟩
  let m := v a - v b + 1
  have hm (x y) : v x - v y < m := Int.lt_add_one_iff.mpr (hmax (x,y) (Finset.mem_univ _))
  have hpos : 0 < m := by simpa using hm i i
  let z := m • w + v
  have hz := W.add_mem (W.zsmul_mem hw m) hv
  have hl (x y) (h : w x < w y) : z x < z y := by
    have he := mul_le_mul_of_nonneg_left (show w x + 1 ≤ w y by omega) hpos.le
    rw [mul_add, mul_one] at he
    simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := hm x y
    omega
  have hle : {p : α × α | w p.1 ≠ w p.2} ≤ {p | z p.1 ≠ z p.2} := by
    intro p hp
    rcases lt_or_gt_of_ne hp with h | h
    · exact (hl _ _ h).ne
    · exact (hl _ _ h).ne'
  have he := hs.2 ⟨z, hz, rfl⟩ hle
  have hzij : z i = z j := by
    by_contra h
    exact (he (show (i,j) ∈ {p : α × α | z p.1 ≠ z p.2} from h)) hij
  simpa only [z, Pi.add_apply, Pi.smul_apply, hij, add_right_inj] using hzij

/-- Every upper cut of an allowed weight is represented up to
positive scaling and translation. Use the adjacent levels at the cut. -/
theorem AdmitsTwoValuedCoarsenings.cut (h : AdmitsTwoValuedCoarsenings W)
    {w : α → ℤ} (hw : w ∈ W) (t : ℤ) :
    (fun i => if w i ≤ t then (0 : ℤ) else 1) ∈ weightsModScalars W := by
  by_cases ha : ∃ i, w i ≤ t
  swap
  · push Not at ha
    convert constant_mem_weightsModScalars W 1 using 1
    ext i
    exact ite_eq_right (not_le_of_gt (ha i))
  by_cases hb : ∃ j, t < w j
  swap
  · push Not at hb
    convert constant_mem_weightsModScalars W 0 using 1
    ext i
    exact ite_eq_left (hb i)
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  obtain ⟨i, hi, hmax⟩ := (Finset.univ.filter (fun i => w i ≤ t)).exists_max_image w
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  obtain ⟨j, hj, hmin⟩ := (Finset.univ.filter (fun j => t < w j)).exists_min_image w
    ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
  have hij := lt_of_le_of_lt (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  obtain ⟨v, hv, ⟨l, r, hlr, ht⟩, hle, hvij⟩ := h.separate hw hij
  refine ⟨v r - v l, v l, sub_pos.mpr hlr, ?_⟩
  convert hv using 1
  ext x
  have hxi := ht i
  have hxj := ht j
  have hx := ht x
  dsimp only
  split
  · next hxt =>
    have := weightOrder_le_iff.mp hle x i
      (hmax x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxt⟩))
    rw [mul_zero, zero_add]
    omega
  · next hxt =>
    have := weightOrder_le_iff.mp hle j x
      (hmin x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hxt⟩))
    rw [mul_one]
    omega

/-- Subtract consecutive cuts to isolate any level. -/
theorem AdmitsTwoValuedCoarsenings.level (h : AdmitsTwoValuedCoarsenings W)
    {w : α → ℤ} (hw : w ∈ W) (t : ℤ) :
    (fun i => if w i = t then (1 : ℤ) else 0) ∈ weightsModScalars W := by
  convert (weightsModScalars W).sub_mem (h.cut hw (t - 1)) (h.cut hw t) using 1
  ext i
  simp only [Pi.sub_apply]
  split_ifs <;> omega

/-- Characterisation up to scalar shifts and clearing denominators.
Any weight constant on the blocks of forced equalities is represented. -/
theorem admitsTwoValuedCoarsenings_iff :
    AdmitsTwoValuedCoarsenings W ↔
      ∀ z : α → ℤ, (∀ i j, (∀ v ∈ W, v i = v j) → z i = z j) → z ∈ weightsModScalars W := by
  classical
  constructor
  · intro h z hz
    obtain ⟨w, hw, hsep⟩ := exists_weight_separating W
    let f : ℤ → ℤ := fun t => if ht : ∃ i, w i = t then z ht.choose else 0
    have hf (i : α) : f (w i) = z i := by
      have ht : ∃ j, w j = w i := ⟨i, rfl⟩
      dsimp only [f]
      rw [dite_eq_left ht]
      exact hz _ _ ((hsep _ _).mp ht.choose_spec)
    let s := Finset.univ.image w
    have hsum : (∑ t ∈ s, f t • (fun i => if w i = t then (1 : ℤ) else 0)) ∈
        weightsModScalars W :=
      (weightsModScalars W).sum_mem (fun t _ =>
        (weightsModScalars W).zsmul_mem (h.level hw t) (f t))
    convert hsum using 1
    ext i
    have hi : w i ∈ s := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    simp [Finset.sum_apply, mul_ite, hi, hf]
  · rintro h w hw ⟨i, j, hij⟩
    let z (a : α) := if w a ≤ w i then (0 : ℤ) else 1
    obtain ⟨m, b, hm, hv⟩ := h z (fun x y he => by simp only [z, he w hw])
    refine ⟨_, hv, ⟨i, j, ?_, ?_⟩, weightOrder_le_iff.mpr ?_⟩
    · simp [z, hij.not_ge, hm]
    · intro a
      simp only [z]
      split_ifs <;> omega
    · intro a c hac
      dsimp only [z]
      split_ifs <;> omega

end AlgebraicGeometry.GroupScheme.«GL»
