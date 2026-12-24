/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.Bracket.Table
import CompleteReducibility.SerreRankBound.Char.Cases

/-!
# Serre's theorem for subgroups of type `A₁`: type `E₈` in characteristic `17`

The finite computations for the theorem in `Bracket.Seventeen`.

* `values17`: the values of the simple roots.
* `last17`: the values of the roots in the case which is left.

Suppose that the image is not completely reducible. By `exists_generic_chain_hom` there is a chain of `15` steps of weight `2 q`, `q = 17ⁱ`, on a level of a parabolic subgroup `P = L Q`, and some
simple root `α_g` of `L` has a value greater than `2 q`. The coefficients at `α_g` and at a simple root `α_j` outside `L` are constant in the chain, and the height grows by at least `15`. The
kernel checks that there are only `13` possibilities for `(j, g)` and the first root (`table17`), that `α_j` is the only simple root outside `L`, and that the other simple roots have the value `2 q`.
The value `-32 q` of the first root and the sum zero of the first level determine the values of `α_j` and `α_g`. All cases but one are excluded by these relations, by the bound for the value of
`α_g`, or by the next weight of a level. In the last case `L` has type `D₇`, the values are `(-32, 2, 2, 2, 2, 2, 2, 24) q`, and `false_of_top` gives a contradiction.
-/

open CategoryTheory AlgebraicGeometry WithConv SL2Poly SL2Restricted SL2Restricted.IsRestricted SL2Ext Module.End
open scoped TensorProduct

universe u

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1

open IntVector Dat IsLabelled LeviProjection SerreBound LinearlyReductiveExtension LevelCohomology LevelModule DiagonalCocharacter
open _root_.AlgebraicGeometry.GroupScheme.SerreRankBound.Graded
open SL2Hom (ptHom)

set_option maxRecDepth 100000

/-! ### Finite computations -/

/-- The labels of the roots of type `E₈`, in the order of `signed posE8`. -/
def rootsE8 : List (List ℤ) := (signed posE8).map fun l => List.ofFn fun t : Fin 8 => ∑ s : Fin 8, l.getD s 0 * datE8.cart 8 s t

theorem perm_E8 : rootsE8.Perm orbitE8 := by decide +kernel

theorem rootList_E8' : RootList datE8 8 rootsE8 64 where
  simple i := perm_E8.mem_iff.2 (rootList_E8.simple i)
  refl l hl i := perm_E8.mem_iff.2 (rootList_E8.refl l (perm_E8.mem_iff.1 hl) i)
  sign l hl := rootList_E8.sign l (perm_E8.mem_iff.1 hl)
  bound l hl := rootList_E8.bound l (perm_E8.mem_iff.1 hl)
  count j m hm := (perm_E8.filter _).length_eq.trans_le (rootList_E8.count j m hm)

theorem heights_E8' : Heights datE8 8 rootsE8 posE8 27 16 := ⟨fun l hl => heights_E8.mem l (perm_E8.mem_iff.1 hl), heights_E8.chk⟩

theorem rootGen_E8 : RootGen datE8 8 rootsE8 := ⟨by decide +kernel, by decide +kernel⟩

theorem full_E8 : Full datE8 8 rootsE8 posE8 := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- No two roots differ by a multiple `e α_s`, `e ≥ 2`. -/
theorem single_E8 : ∀ l₀ ∈ posE8, ∀ l₁ ∈ posE8, ∀ s : Fin 8, (∀ j : Fin 8, j ≠ s → l₀.getD j 0 = l₁.getD j 0) → l₁.getD s 0 ≤ l₀.getD s 0 + 1 := by decide +kernel

theorem valN_E8 (x : Fin 8 → ℤ) (a b c d e f g h : ℕ) : valN x [a, b, c, d, e, f, g, h] = a * x 0 + b * x 1 + c * x 2 + d * x 3 + e * x 4 + f * x 5 + g * x 6 + h * x 7 := by
  rw [valN]; simp [Fin.sum_univ_succ]; ring

theorem val_E8 (x : Fin 8 → ℤ) (a b c d e f g h : ℤ) : val x [a, b, c, d, e, f, g, h] = a * x 0 + b * x 1 + c * x 2 + d * x 3 + e * x 4 + f * x 5 + g * x 6 + h * x 7 := by
  rw [val]; simp [Fin.sum_univ_succ]; ring

theorem sum_E8_0 {p i : ℕ} {x : Fin 8 → ℤ} (S : Sys p i 8 (signed posE8) 0 x) :
    64 * x 0 + 80 * x 1 + 112 * x 2 + 160 * x 3 + 128 * x 4 + 96 * x 5 + 64 * x 6 + 32 * x 7 = 0 := by
  have h := S.sum 1 one_ne_zero
  rwa [sum_map_val, show (List.ofFn fun s : Fin 8 => (((signed posE8).filter fun l => l.getD (((0 : Fin 8) : ℕ)) 0 = 1).map (·.getD s 0)).sum) =
    [64, 80, 112, 160, 128, 96, 64, 32] from by decide +kernel, val_E8] at h

theorem sum_E8_6 {p i : ℕ} {x : Fin 8 → ℤ} (S : Sys p i 8 (signed posE8) 6 x) :
    36 * x 0 + 54 * x 1 + 72 * x 2 + 108 * x 3 + 90 * x 4 + 72 * x 5 + 54 * x 6 + 27 * x 7 = 0 := by
  have h := S.sum 1 one_ne_zero
  rwa [sum_map_val, show (List.ofFn fun s : Fin 8 => (((signed posE8).filter fun l => l.getD (((6 : Fin 8) : ℕ)) 0 = 1).map (·.getD s 0)).sum) =
    [36, 54, 72, 108, 90, 72, 54, 27] from by decide +kernel, val_E8] at h

theorem sum_E8_7 {p i : ℕ} {x : Fin 8 → ℤ} (S : Sys p i 8 (signed posE8) 7 x) :
    56 * x 0 + 84 * x 1 + 112 * x 2 + 168 * x 3 + 140 * x 4 + 112 * x 5 + 84 * x 6 + 56 * x 7 = 0 := by
  have h := S.sum 1 one_ne_zero
  rwa [sum_map_val, show (List.ofFn fun s : Fin 8 => (((signed posE8).filter fun l => l.getD (((7 : Fin 8) : ℕ)) 0 = 1).map (·.getD s 0)).sum) =
    [56, 84, 112, 168, 140, 112, 84, 56] from by decide +kernel, val_E8] at h

/-- The values in the last case, as multiples of `q`. -/
def X17 : Fin 8 → ℤ := ![-32, 2, 2, 2, 2, 2, 2, 24]

/-- A vector is determined by its entries. -/
theorem eq_smul_vec {x X : Fin 8 → ℤ} {q : ℤ} (h : ∀ s, x s = X s * q) : x = fun s => X s * q := funext h

/-- **The values of the simple roots.** -/
theorem values17 {i : ℕ} {x : Fin 8 → ℤ} {q : ℤ} (hq : q = (((17 : ℕ) ^ i : ℕ) : ℤ)) (hq0 : 0 < q) {j g : Fin 8} {l₀ : List ℕ} (hc : (j, g, l₀) ∈ cases17)
    (S : Sys 17 i 8 (signed posE8) j x) (h2 : ∀ s, s ≠ j → s ≠ g → x s = 2 * q) (hg : 2 * q < x g) (h0 : valN x l₀ = -(32 * q)) : j = 0 ∧ x = fun s => X17 s * q := by
  simp only [cases17, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hc
  rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  rw [valN_E8] at h0 <;> simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h0
  · have s0 := sum_E8_0 S
    have p1 := h2 1 (by decide) (by decide)
    have p2 := h2 2 (by decide) (by decide)
    have p3 := h2 3 (by decide) (by decide)
    have p4 := h2 4 (by decide) (by decide)
    have p5 := h2 5 (by decide) (by decide)
    have p6 := h2 6 (by decide) (by decide)
    refine ⟨rfl, eq_smul_vec fun s => ?_⟩
    fin_cases s <;> simp [X17] <;> omega
  · exfalso
    have s0 := sum_E8_0 S
    have p1 := h2 1 (by decide) (by decide)
    have p2 := h2 2 (by decide) (by decide)
    have p3 := h2 3 (by decide) (by decide)
    have p4 := h2 4 (by decide) (by decide)
    have p5 := h2 5 (by decide) (by decide)
    have p6 := h2 6 (by decide) (by decide)
    omega
  all_goals exfalso
  · have p0 := h2 0 (by decide) (by decide)
    have p1 := h2 1 (by decide) (by decide)
    have p2 := h2 2 (by decide) (by decide)
    have p3 := h2 3 (by decide) (by decide)
    have p4 := h2 4 (by decide) (by decide)
    have p5 := h2 5 (by decide) (by decide)
    have s0 := sum_E8_6 S
    have hx : x = fun s => (![2, 2, 2, 2, 2, 2, -32, 32] : Fin 8 → ℤ) s * q := eq_smul_vec fun s => by fin_cases s <;> simp <;> omega
    rw [hx, hq] at S
    exact S.not_below (by norm_num) [2, 3, 4, 6, 5, 4, 3, 2] (by decide +kernel)
  · have p0 := h2 0 (by decide) (by decide)
    have p1 := h2 1 (by decide) (by decide)
    have p2 := h2 2 (by decide) (by decide)
    have p3 := h2 3 (by decide) (by decide)
    have p4 := h2 4 (by decide) (by decide)
    have p5 := h2 5 (by decide) (by decide)
    have s0 := sum_E8_6 S
    omega
  · have p0 := h2 0 (by decide) (by decide)
    have p1 := h2 1 (by decide) (by decide)
    have p2 := h2 2 (by decide) (by decide)
    have p3 := h2 3 (by decide) (by decide)
    have p4 := h2 4 (by decide) (by decide)
    have p5 := h2 5 (by decide) (by decide)
    have s0 := sum_E8_6 S
    have hx : x = fun s => (![2, 2, 2, 2, 2, 2, -34, 36] : Fin 8 → ℤ) s * q := eq_smul_vec fun s => by fin_cases s <;> simp <;> omega
    rw [hx, hq] at S
    exact S.not_below (by norm_num) [2, 3, 4, 6, 5, 4, 3, 2] (by decide +kernel)
  · have p0 := h2 0 (by decide) (by decide)
    have p1 := h2 1 (by decide) (by decide)
    have p2 := h2 2 (by decide) (by decide)
    have p3 := h2 3 (by decide) (by decide)
    have p4 := h2 4 (by decide) (by decide)
    have p5 := h2 5 (by decide) (by decide)
    have s0 := sum_E8_6 S
    omega
  · have p0 := h2 0 (by decide) (by decide)
    have p1 := h2 1 (by decide) (by decide)
    have p2 := h2 2 (by decide) (by decide)
    have p3 := h2 3 (by decide) (by decide)
    have p4 := h2 4 (by decide) (by decide)
    have p5 := h2 5 (by decide) (by decide)
    have s0 := sum_E8_6 S
    omega
  · have p0 := h2 0 (by decide) (by decide)
    have p1 := h2 1 (by decide) (by decide)
    have p2 := h2 2 (by decide) (by decide)
    have p3 := h2 3 (by decide) (by decide)
    have p4 := h2 4 (by decide) (by decide)
    have p5 := h2 5 (by decide) (by decide)
    have s0 := sum_E8_6 S
    omega
  · have p1 := h2 1 (by decide) (by decide)
    have p2 := h2 2 (by decide) (by decide)
    have p3 := h2 3 (by decide) (by decide)
    have p4 := h2 4 (by decide) (by decide)
    have p5 := h2 5 (by decide) (by decide)
    have p6 := h2 6 (by decide) (by decide)
    have s0 := sum_E8_7 S
    omega
  · have p0 := h2 0 (by decide) (by decide)
    have p1 := h2 1 (by decide) (by decide)
    have p2 := h2 2 (by decide) (by decide)
    have p3 := h2 3 (by decide) (by decide)
    have p4 := h2 4 (by decide) (by decide)
    have p5 := h2 5 (by decide) (by decide)
    have s0 := sum_E8_7 S
    have hx : x = fun s => (![2, 2, 2, 2, 2, 2, 16, -48] : Fin 8 → ℤ) s * q := eq_smul_vec fun s => by fin_cases s <;> simp <;> omega
    rw [hx, hq] at S
    exact S.not_below (by norm_num) [2, 3, 4, 6, 5, 4, 3, 1] (by decide +kernel)
  · have p0 := h2 0 (by decide) (by decide)
    have p1 := h2 1 (by decide) (by decide)
    have p2 := h2 2 (by decide) (by decide)
    have p3 := h2 3 (by decide) (by decide)
    have p4 := h2 4 (by decide) (by decide)
    have p5 := h2 5 (by decide) (by decide)
    have s0 := sum_E8_7 S
    have hx : x = fun s => (![2, 2, 2, 2, 2, 2, 20, -54] : Fin 8 → ℤ) s * q := eq_smul_vec fun s => by fin_cases s <;> simp <;> omega
    rw [hx, hq] at S
    exact S.not_below (by norm_num) [2, 3, 4, 6, 5, 4, 3, 1] (by decide +kernel)
  · have p0 := h2 0 (by decide) (by decide)
    have p1 := h2 1 (by decide) (by decide)
    have p2 := h2 2 (by decide) (by decide)
    have p3 := h2 3 (by decide) (by decide)
    have p4 := h2 4 (by decide) (by decide)
    have p5 := h2 5 (by decide) (by decide)
    have s0 := sum_E8_7 S
    omega
  · have p0 := h2 0 (by decide) (by decide)
    have p1 := h2 1 (by decide) (by decide)
    have p2 := h2 2 (by decide) (by decide)
    have p3 := h2 3 (by decide) (by decide)
    have p4 := h2 4 (by decide) (by decide)
    have p5 := h2 5 (by decide) (by decide)
    have s0 := sum_E8_7 S
    omega

/-- The roots which matter in the last case. -/
theorem last17 : ∀ l ∈ signed posE8, l.getD 0 0 ≤ 2 ∧ (1 ≤ l.getD 0 0 → val X17 l ≤ 34 ∧ Even (val X17 l) ∧ (val X17 l = 32 → l = [1, 3, 3, 5, 4, 3, 2, 1])) ∧
    (l.getD 0 0 = 1 → val X17 l = 2 → l = [1, 0, 1, 1, 1, 1, 1, 1]) ∧ (l.getD 1 0 = 3 → l.getD 2 0 = l.getD 0 0 + 2 → l.getD 3 0 = l.getD 0 0 + 4 → l.getD 0 0 = 1 ∨ l.getD 0 0 = 2) := by
  decide +kernel

end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
