import Papers.OnRelativeCompleteReducibility.G2.Flags.Dominant
import Papers.OnRelativeCompleteReducibility.GL.Weights.WeightCuts
import Mathlib.Order.Fin.Basic

/-! # The wall and chamber flags of the split stabiliser -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme AlgebraicGeometry.GroupScheme.«GL»
open scoped MonoidalCategory MonObj

universe u

namespace SplitG2

variable {k : Type u} [Field k]
  {K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin 7)))}
  {H P : Subgroup (Pt k (Fin 7))} {U W : Space k} {x : V k}
  {F D : Set (Space k)} {g : Pt k (Fin 7)}

def lineFlag (U : Space k) : Set (Space k) := {U, delta U, perp (delta U), perp U}

def planeFlag (U : Space k) : Set (Space k) := {U, perp U}

lemma Preserves.send_lineFlag {u : Transform k} (hu : Preserves u) (U : Space k) :
    send u '' lineFlag U = lineFlag (send u U) := by
  simp only [lineFlag, Set.image_insert_eq, Set.image_singleton, hu.send_perp, hu.send_delta]

lemma Preserves.send_planeFlag {u : Transform k} (hu : Preserves u) (U : Space k) :
    send u '' planeFlag U = planeFlag (send u U) := by
  simp only [planeFlag, Set.image_insert_eq, Set.image_singleton, hu.send_perp]

lemma lineFlag_front :
    lineFlag (front k 1) = {front k 1, front k 3, front k 4, front k 6} := by
  rw [lineFlag, delta_front_one, perp_front_3, perp_front_1]

lemma planeFlag_front : planeFlag (front k 2) = {front k 2, front k 5} := by
  rw [planeFlag, perp_front_2]

lemma weights_antitone {s t : ℤ} (hs : 0 ≤ s-t) (ht : s-t ≤ t) :
    Antitone (weights s t) := by
  apply Fin.antitone_iff_succ_le.mpr
  intro i
  fin_cases i <;> simp [weights] <;> omega

/-- The origin gives the empty flag. On the two walls exactly one
of these families occurs, and inside the chamber both occur. -/
theorem dominant_steps {s t : ℤ} (hs : 0 ≤ s-t) (ht : s-t ≤ t) :
    W ∈ steps (dynamicParabolic k _ (cocharOfWeights k (weights s t))) ↔
      t < s ∧ W ∈ lineFlag (front k 1) ∨ s-t < t ∧ W ∈ planeFlag (front k 2) := by
  rw [steps_iff_strict_drop (weights_antitone hs ht), lineFlag_front, planeFlag_front]
  simp only [Fin.exists_fin_succ, Fin.exists_fin_zero, or_false, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  change (t < s ∧ W = front k 1 ∨ s-t < t ∧ W = front k 2 ∨
    0 < s-t ∧ W = front k 3 ∨ t-s < 0 ∧ W = front k 4 ∨
    -t < t-s ∧ W = front k 5 ∨ -s < -t ∧ W = front k 6) ↔ _
  rw [show 0 < s-t ↔ t < s by omega, show t-s < 0 ↔ t < s by omega,
    show -t < t-s ↔ s-t < t by omega, neg_lt_neg_iff]
  tauto

lemma line_steps :
    steps (dynamicParabolic k _ (cocharOfWeights k (weights 2 1))) = lineFlag (front k 1) := by
  ext U
  rw [dominant_steps (by decide) (by decide)]
  simp

lemma plane_steps :
    steps (dynamicParabolic k _ (cocharOfWeights k (weights 1 1))) = planeFlag (front k 2) := by
  ext U
  rw [dominant_steps (by decide) (by decide)]
  simp

lemma chamber_steps :
    steps (dynamicParabolic k _ (cocharOfWeights k (weights 3 2))) =
      lineFlag (front k 1) ∪ planeFlag (front k 2) := by
  ext U
  rw [dominant_steps (by decide) (by decide)]
  simp

end SplitG2
