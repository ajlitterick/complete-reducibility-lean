import Mathlib.Algebra.BigOperators.Fin
import AlgGroups.LinearAlgebra.FilteredOperators.Power
import AlgGroups.LinearAlgebra.FilteredOperators.Products

/-! # Interpolation in ordered root coordinates

In each layer the active coordinates can be read off by linear functions,
once the coordinates of smaller height have been subtracted. Coordinates
acting trivially are interpolated separately. Thus the argument also works
when the group action has a positive-dimensional kernel.
-/
open Polynomial
universe u v
namespace AlgebraicGeometry.GroupScheme.LowHeight

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W] {m : ℕ}

/-- Properties of the ordered root factors on the weight filtration. -/
structure Factors (F : ℤ → Submodule k W) (g : Fin m → k → Module.End k W)
    (d : Fin m → ℤ) (X : Fin m → Module.End k W) : Prop where
  anti : Antitone F
  pos : ∀ i, 2 ≤ d i
  zero : ∀ i, g i 0 = 1
  raise : ∀ i, X i ∈ raises F (d i)
  step : ∀ i a, g i a - 1 ∈ raises F (d i)
  diff : ∀ i a, g i a - 1 - a • X i ∈ raises F (d i+1)
  curve : ∀ i (P : Polynomial k), (X i ≠ 0 → 2 * (P.natDegree : ℤ) ≤ d i) →
    RaisingCurve F fun t => g i (P.eval t)
  detect : ∀ i, X i ≠ 0 → ∃ ℓ : Module.Dual k (Module.End k W),
    (∀ j, ℓ (X j) = if i = j then 1 else 0) ∧ (∀ f ∈ raises F (d i+1), ℓ f = 0)

namespace Factors
variable {F : ℤ → Submodule k W} {g : Fin m → k → Module.End k W}
    {d : Fin m → ℤ} {X : Fin m → Module.End k W} (hg : Factors F g d X)

include hg

theorem step_two (a : Fin m → k) :
    (List.ofFn fun i => g i (a i)).prod - 1 ∈ raises F 2 := by
  rw [List.ofFn_eq_map]
  exact list_step hg.anti (by decide) _ _ fun i => raises_mono hg.anti (hg.pos i) (hg.step i _)

theorem product (P : Fin m → Polynomial k)
    (hP : ∀ i, X i ≠ 0 → 2 * ((P i).natDegree : ℤ) ≤ d i) :
    RaisingCurve F fun t => (List.ofFn fun i => g i ((P i).eval t)).prod := by
  simp only [List.ofFn_eq_map]
  exact RaisingCurve.prod hg.anti _ (fun i t => g i ((P i).eval t)) (fun i => hg.curve i _ (hP i))

theorem read_coord (i : Fin m) (ℓ : Module.Dual k (Module.End k W))
    (hℓ : ∀ j, ℓ (X j) = if i = j then 1 else 0) (hz : ∀ f ∈ raises F (d i+1), ℓ f = 0)
    (a b : Fin m → k) (hlo : ∀ j, d j < d i → a j = b j)
    (hhi : ∀ j, d i ≤ d j → b j = 0) :
    ℓ (List.ofFn (fun j => g j (a j))).prod - ℓ (List.ofFn (fun j => g j (b j))).prod = a i := by
  let c (j : Fin m) := if d j < d i then (0 : Module.End k W) else a j • X j
  have hs : ∀ j t, g j t - 1 ∈ raises F 1 :=
    fun j t => raises_mono hg.anti (le_trans (by decide : (1 : ℤ) ≤ 2) (hg.pos j)) (hg.step j t)
  have hc : ∀ j, c j ∈ raises F (d i) := by
    intro j
    unfold c
    split
    · exact zero_mem _
    · exact raises_mono hg.anti (by omega : d i ≤ d j) ((raises F (d j)).smul_mem _ (hg.raise j))
  have hd : ∀ j, g j (a j) - g j (b j) - c j ∈ raises F (d i+1) := by
    intro j
    by_cases h : d j < d i
    · simp [c,h,hlo j h]
    · rw [hhi j (not_lt.mp h),hg.zero]
      simp only [c,ite_eq_right h]
      exact raises_mono hg.anti (by omega : d i + 1 ≤ d j + 1) (hg.diff j (a j))
  have he := hz _ (list_difference hg.anti (List.finRange m) (fun j => g j (a j))
    (fun j => g j (b j)) c (fun j => hs _ _) (fun j => hs _ _) hc hd)
  simp only [map_sub,map_sub,sub_eq_zero,← List.ofFn_eq_map,List.sum_ofFn,map_sum] at he
  rw [he,Finset.sum_eq_single i]
  · simp [c,hℓ]
  · intro j _ hji
    unfold c
    split <;> simp [hℓ,hji.symm]
  · simp

variable {p : ℕ} [Fact p.Prime] [CharP k p] (a : ℕ → Fin m → k)
    {u : Module.End k W} (hu : u - 1 ∈ raises F 2)
    (hf : ∀ l : ℕ, p ≤ l → ∀ f ∈ raises F (2*l), f = 0)
    (ha : ∀ s : ℕ, s < p → (List.ofFn fun j => g j (a s j)).prod = u ^ s)

include hu ha hf

theorem interpolate (i : Fin m) :
    ∃ P : Polynomial k, (∀ s : ℕ, s < p → P.eval (s : k) = a s i) ∧
      (X i ≠ 0 → 2 * (P.natDegree : ℤ) ≤ d i) := by
  classical
  induction i using WellFounded.induction (measure (fun l => (d l).toNat)).wf with
  | h i ih =>
    have hi := hg.pos i
    by_cases h : X i = 0
    · have hin : Set.InjOn (fun s : ℕ => (s : k)) (Finset.range p) := by
        simpa using CharP.natCast_injOn_Iio k p
      refine ⟨Lagrange.interpolate (Finset.range p) Nat.cast (fun s => a s i),fun s hs => ?_,
        fun hn => (hn h).elim⟩
      exact Lagrange.eval_interpolate_at_node _ hin (Finset.mem_range.mpr hs)
    obtain ⟨ℓ,hℓ,hz⟩ := hg.detect i h
    have prev (j : Fin m) : ∃ P : Polynomial k,
        (∀ s : ℕ, s < p → (d j < d i → a s j = P.eval (s : k)) ∧
          (d i ≤ d j → P.eval (s : k) = 0)) ∧ (X j ≠ 0 → 2 * (P.natDegree : ℤ) ≤ d j) := by
      have hj := hg.pos j
      by_cases hd : d j < d i
      · obtain ⟨P,hP,hP'⟩ := ih j (show (d j).toNat < (d i).toNat by omega)
        exact ⟨P,fun s hs => ⟨fun _ => (hP s hs).symm,fun he => (hd.not_ge he).elim⟩,hP'⟩
      · exact ⟨0,fun _ _ => ⟨fun he => (hd he).elim,fun _ => by simp⟩, fun _ => by simp; omega⟩
    choose P hP hdeg using prev
    let n := (d i).toNat / 2
    have hzero : ∀ l : ℕ, n < l → ∀ f ∈ raises F (2*l), ℓ f = 0 := by
      intro l hl f hfl
      unfold n at hl
      exact hz f (raises_mono hg.anti (by omega : d i + 1 ≤ 2*(l : ℤ)) hfl)
    obtain ⟨B,hB,hB'⟩ := (powerAt_curve hg.anti hu p).scalar ℓ n hzero
    obtain ⟨C,hC,hC'⟩ := (hg.product P hdeg).scalar ℓ n hzero
    refine ⟨B-C,fun s hs => ?_,fun _ => ?_⟩
    · have hn : (u - 1) ^ p = 0 := hf p le_rfl _ (by rw [mul_comm]; exact raises_pow hu p)
      rw [eval_sub,hB',hC',powerAt_nat hn,← ha s hs]
      exact hg.read_coord i ℓ hℓ hz _ _ (fun j => (hP j s hs).1) (fun j => (hP j s hs).2)
    · have he := natDegree_sub_le B C
      unfold n at hB hC
      omega

theorem recover :
    ∃ P : Fin m → Polynomial k, (∀ s : ℕ, s < p → ∀ i, (P i).eval (s : k) = a s i) ∧
      ∀ t, (List.ofFn fun j => g j ((P j).eval t)).prod = powerAt p u t := by
  choose P hP hd using hg.interpolate a hu hf ha
  refine ⟨P,fun s hs i => hP i s hs,?_⟩
  apply congrFun
  refine RaisingCurve.eq_of_nat (Fact.out : p.Prime).pos hf (hg.product P hd)
    (powerAt_curve hg.anti hu p) (fun s hs => ?_)
  have hn : (u - 1) ^ p = 0 := hf p le_rfl _ (by rw [mul_comm]; exact raises_pow hu p)
  rw [powerAt_nat hn,← ha s hs]
  simp only [show ∀ j, (P j).eval (s : k) = a s j from fun j => hP j s hs]

end Factors
end AlgebraicGeometry.GroupScheme.LowHeight
