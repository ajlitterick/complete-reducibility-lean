/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.Char.Exclude
import CompleteReducibility.SerreRankBound.E8Eleven.Lie

/-!
# From groups of type `E₈` in characteristic `11` to the two cases

* `exists_lambda`: the roots with a value in `q ℤ`, `q = 11ⁱ`, are the zeros of a functional. To see this, take the shortest functional `v` which is congruent to the given one modulo `q`, and a base for
  which it is dominant. Then `|v(β)| ≤ q` for all roots, by a reflection in the highest root, and `11` does not divide the coefficients of the highest root.
* `exists_case`: if the image of `φ` is not completely reducible then there are values with the properties in `CaseI` or in `CaseII`.
-/

open CategoryTheory AlgebraicGeometry WithConv SL2Poly SL2Restricted SL2Restricted.IsRestricted SL2Ext Module.End
open scoped TensorProduct Classical

universe u

set_option linter.unusedSectionVars false

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1
namespace Eleven

open IntVector Dat IsLabelled LeviProjection SerreBound LinearlyReductiveExtension LevelCohomology LevelModule DiagonalCocharacter
open _root_.AlgebraicGeometry.GroupScheme.SerreRankBound.Graded
open _root_.AlgebraicGeometry.GroupScheme.SerreRankBound.Dominance (exists_dominant)
open SL2Hom (ptHom)

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}

/-- A base for which a functional is dominant. -/
theorem rebase (hty : IsOfDynkinType I hred hT .E8) (f : CharLattice k I →+ ℤ) :
    ∃ (b : (reductiveRootDatum I hred hT).Base) (a : Fin 8 → rootSet I hT.isTorus), IsLabelled b a datE8 ∧ ∀ j, 0 ≤ f (a j).1 := by
  obtain ⟨b₀, e₀, he₀⟩ := hty
  obtain ⟨b, ε, he, hya⟩ := exists_dominant b₀ e₀ f
  exact ⟨b, fun i => (ε i).1, isLabelled_of_cartanMatrix (t := .E8) (he.trans he₀) cartE8, hya⟩

variable {b : (reductiveRootDatum I hred hT).Base} {a : Fin 8 → rootSet I hT.isTorus}

/-- Sums over the roots are sums over the list. -/
theorem sum_roots (h : IsLabelled b a datE8) (hss : IsSemisimpleGroup I hred hT) (f : List ℤ → ℤ) : ∑ β : rootSet I hT.isTorus, f (vec hred hT a β.1) = (Z8.map f).sum := by
  rw [← List.sum_toFinset _ nodup_Z8]
  refine Finset.sum_bij (fun β _ => vec hred hT a β.1) (fun β _ => List.mem_toFinset.2 (vec_mem h β)) (fun β _ β' _ e => Subtype.ext (vec_inj h hss (fun _ => β.2) (fun _ => β'.2) e)) (fun l hl => ?_)
    fun _ _ => rfl
  obtain ⟨β, hβ⟩ := vec_sur (hred := hred) h (List.mem_toFinset.1 hl)
  exact ⟨β, Finset.mem_univ _, hβ⟩

set_option maxHeartbeats 1000000 in
/-- **The roots with values in `q ℤ`** are the zeros of a functional. -/
theorem exists_lambda (hss : IsSemisimpleGroup I hred hT) (hty : IsOfDynkinType I hred hT .E8) (Γ : CharLattice k I →+ ℤ) (i : ℕ) :
    ∃ L : CharLattice k I →+ ℤ, ∀ β ∈ rootSet I hT.isTorus, L β = 0 ↔ ((11 ^ i : ℕ) : ℤ) ∣ Γ β := by
  have hq : (0 : ℤ) < ((11 ^ i : ℕ) : ℤ) := by positivity
  set q : ℤ := ((11 ^ i : ℕ) : ℤ) with hqdef
  -- the shortest functional
  let S : (CharLattice k I →+ ℤ) → ℕ := fun v => ∑ β : rootSet I hT.isTorus, (v β.1).natAbs ^ 2
  have hS : ∀ v, ((S v : ℕ) : ℤ) = ∑ β : rootSet I hT.isTorus, v β.1 ^ 2 := fun v => by
    simp only [S, Nat.cast_sum, Nat.cast_pow, Int.natCast_natAbs, sq_abs]
  have hex : ∃ n, ∃ z : CharLattice k I →+ ℤ, S (Γ + q • z) = n := ⟨_, 0, rfl⟩
  obtain ⟨z, hz⟩ := Nat.find_spec hex
  have hmin : ∀ z', S (Γ + q • z) ≤ S (Γ + q • z') := fun z' => by rw [hz]; exact Nat.find_min' hex ⟨z', rfl⟩
  set v := Γ + q • z with hv
  have hdvd : ∀ β, q ∣ Γ β ↔ q ∣ v β := fun β => by
    rw [hv, AddMonoidHom.add_apply, AddMonoidHom.smul_apply, smul_eq_mul]
    exact (Int.dvd_add_left (dvd_mul_right _ _)).symm
  obtain ⟨b, a, h, hdom⟩ := rebase hty v
  obtain ⟨θ, hθ⟩ := vec_sur (hred := hred) h hi_mem
  have hval : ∀ β : rootSet I hT.isTorus, v β.1 = ∑ s : Fin 8, cw hred hT a datE8 s β.1 * v (a s).1 := fun β => by
    rw [← apply_vec (hred := hred) h v (fun _ => β.2), val]
    exact Finset.sum_congr rfl fun s _ => by rw [vec_getD]
  have hθs : ∀ s : Fin 8, cw hred hT a datE8 s θ.1 = hi.getD s 0 := fun s => by rw [← hθ, vec_getD]
  have hbd : ∀ (β : rootSet I hT.isTorus) (s : Fin 8), cw hred hT a datE8 s β.1 ≤ hi.getD s 0 ∧ -hi.getD s 0 ≤ cw hred hT a datE8 s β.1 := fun β s => by
    rw [← vec_getD]; exact hi_max _ (vec_mem h β) s
  have hvθ : v θ.1 = ∑ s : Fin 8, hi.getD s 0 * v (a s).1 := by rw [hval]; exact Finset.sum_congr rfl fun s _ => by rw [hθs]
  -- the value of the highest root
  have hle : v θ.1 ≤ q := by
    by_contra! hlt
    have h1 := hmin (z - cw hred hT a datE8 7)
    have h2 : Γ + q • (z - cw hred hT a datE8 7) = v - q • cw hred hT a datE8 7 := by rw [hv, smul_sub]; abel
    rw [h2, ← Nat.cast_le (α := ℤ), hS, hS] at h1
    have h3 : ∑ β : rootSet I hT.isTorus, cw hred hT a datE8 7 β.1 * cw hred hT a datE8 7 β.1 = 120 := by
      rw [← sum_hi.1, ← sum_roots h hss]; exact Finset.sum_congr rfl fun β _ => by rw [← vec_getD]; rfl
    have h4 : ∀ s : Fin 8, ∑ β : rootSet I hT.isTorus, cw hred hT a datE8 7 β.1 * cw hred hT a datE8 s β.1 = 60 * hi.getD s 0 := fun s => by
      rw [← sum_hi.2 s, ← sum_roots h hss]; exact Finset.sum_congr rfl fun β _ => by rw [← vec_getD, ← vec_getD]; rfl
    have h5 : ∑ β : rootSet I hT.isTorus, cw hred hT a datE8 7 β.1 * v β.1 = 60 * v θ.1 := by
      rw [hvθ, Finset.mul_sum]
      calc _ = ∑ β : rootSet I hT.isTorus, ∑ s : Fin 8, cw hred hT a datE8 7 β.1 * cw hred hT a datE8 s β.1 * v (a s).1 :=
            Finset.sum_congr rfl fun β _ => by rw [hval β, Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
        _ = _ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s _ => by rw [← Finset.sum_mul, h4, mul_assoc]
    have h6 : ∑ β : rootSet I hT.isTorus, (v - q • cw hred hT a datE8 7) β.1 ^ 2 = ∑ β : rootSet I hT.isTorus, v β.1 ^ 2 - 2 * q * (60 * v θ.1) + q ^ 2 * 120 := by
      rw [← h5, ← h3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, smul_eq_mul]; ring
    rw [h6] at h1
    nlinarith
  by_cases hlt : v θ.1 < q
  · refine ⟨v, fun β hβ => ?_⟩
    rw [hdvd]
    refine ⟨fun h0 => h0 ▸ dvd_zero _, fun h0 => Int.eq_zero_of_abs_lt_dvd h0 (lt_of_le_of_lt (abs_le.2 ⟨?_, ?_⟩) hlt)⟩
    · rw [hvθ, hval ⟨β, hβ⟩, ← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun s _ => by rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (hbd ⟨β, hβ⟩ s).2 (hdom s)
    · rw [hvθ, hval ⟨β, hβ⟩]
      exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hbd ⟨β, hβ⟩ s).1 (hdom s)
  have hq' : v θ.1 = q := le_antisymm hle (not_lt.1 hlt)
  -- the support
  let T : List Bool := List.ofFn fun s : Fin 8 => decide (0 < v (a s).1)
  have hTl : T.length = 8 := List.length_ofFn
  have hTs : ∀ s : Fin 8, T.getD s false = true ↔ 0 < v (a s).1 := fun s => by
    rw [show T.getD s false = decide (0 < v (a s).1) from getD_ofFn _ s false, decide_eq_true_iff]
  have hTn : ∀ j : ℕ, T.getD j false = true → ∃ s : Fin 8, (s : ℕ) = j := fun j hj => by
    by_cases h8 : j < 8
    · exact ⟨⟨j, h8⟩, rfl⟩
    · rw [List.getD_eq_default _ _ (by omega)] at hj; cases hj
  have hT8 : T ∈ allB 8 := by have := mem_allB T; rwa [hTl] at this
  refine ⟨∑ s : Fin 8, (fnL T).getD s 0 • cw hred hT a datE8 s, fun β hβ => ?_⟩
  set r := vec hred hT a β with hr
  have hrm : r ∈ Z8 := vec_mem h ⟨β, hβ⟩
  have hrl := length_Z8 r hrm
  have hrs : ∀ s : Fin 8, r.getD s 0 = cw hred hT a datE8 s β := fun s => vec_getD β s
  have h1 : (∑ s : Fin 8, (fnL T).getD s 0 • cw hred hT a datE8 s) β = dotL r (fnL T) := by
    rw [dotL_eq hrl (length_fnL T hTl), AddMonoidHom.finsetSum_apply]
    exact Finset.sum_congr rfl fun s _ => by rw [AddMonoidHom.smul_apply, smul_eq_mul, hrs, mul_comm]
  have h2 : dotL r (fnL T) = 0 ↔ propL T r hi = true := by rw [← fn_check T hT8 r hrm, beq_iff_eq]
  have h3 : v β = ∑ s : Fin 8, r.getD s 0 * v (a s).1 := (hval ⟨β, hβ⟩).trans (Finset.sum_congr rfl fun s _ => by rw [hrs])
  rw [h1, h2, hdvd]
  constructor
  · intro h4
    obtain ⟨s₀, hs₀⟩ : ∃ s : Fin 8, 0 < v (a s).1 := by
      by_contra! hc
      refine absurd hq' (ne_of_lt (lt_of_le_of_lt ?_ hq))
      rw [hvθ]
      exact Finset.sum_nonpos fun s _ => by rw [le_antisymm (hc s) (hdom s), mul_zero]
    obtain ⟨j, hj, h5⟩ := propL_spec (hTl.trans hrl.symm) (hrl.trans rfl) h4 ⟨s₀, (hTs s₀).2 hs₀⟩
    obtain ⟨s, rfl⟩ := hTn j hj
    have h6 : hi.getD s 0 * v β = r.getD s 0 * q := by
      rw [h3, ← hq', hvθ, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rcases (hdom t).eq_or_lt with h7 | h7
      · rw [← h7]; ring
      · have := h5 t ((hTs t).2 h7)
        linear_combination v (a t).1 * this
    have h7 : IsCoprime q (hi.getD s 0) := by
      rw [hqdef]; push_cast
      refine IsCoprime.pow_left ?_
      have : ∀ s : Fin 8, IsCoprime (11 : ℤ) (hi.getD s 0) := fun s => by rw [Int.isCoprime_iff_gcd_eq_one]; revert s; decide
      exact this s
    exact h7.dvd_of_dvd_mul_left ⟨r.getD s 0, by rw [h6, mul_comm]⟩
  · rintro ⟨m, hm⟩
    have hm1 : m ≤ 1 := by
      have h5 : v β ≤ v θ.1 := by
        rw [hvθ, hval ⟨β, hβ⟩]
        exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hbd ⟨β, hβ⟩ s).1 (hdom s)
      rw [hm, hq'] at h5; nlinarith
    have hm2 : -1 ≤ m := by
      have h5 : -v θ.1 ≤ v β := by
        rw [hvθ, hval ⟨β, hβ⟩, ← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum fun s _ => by rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (hbd ⟨β, hβ⟩ s).2 (hdom s)
      rw [hm, hq'] at h5; nlinarith
    refine propL_of m (hTl.trans hrl.symm) (hrl.trans rfl) fun j hj => ?_
    obtain ⟨s, rfl⟩ := hTn j hj
    have hs := (hTs s).1 hj
    have hbd' : ∀ t : Fin 8, r.getD t 0 ≤ hi.getD t 0 ∧ -hi.getD t 0 ≤ r.getD t 0 := hi_max r hrm
    -- a sum of terms with the same sign
    have key : ∀ g : Fin 8 → ℤ, (∀ t, 0 ≤ g t) → ∑ t, g t * v (a t).1 = 0 → g s = 0 := fun g hg h0 =>
      (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun t _ => mul_nonneg (hg t) (hdom t)).1 h0 s (Finset.mem_univ s))).resolve_right hs.ne'
    have hsum : ∀ u w : ℤ, ∑ t : Fin 8, (u * hi.getD t 0 + w * r.getD t 0) * v (a t).1 = u * q + w * (q * m) := fun u w => by
      rw [← hm, h3, ← hq', hvθ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring
    obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    · have := key (fun t => 1 * hi.getD t 0 + 1 * r.getD t 0) (fun t => by have := hbd' t; linarith) (by rw [hsum]; ring)
      linarith
    · rcases sign_Z8 r hrm with h5 | h5
      · have := key (fun t => 0 * hi.getD t 0 + 1 * r.getD t 0) (fun t => by have := h5 t; linarith) (by rw [hsum]; ring)
        linarith
      · have := key (fun t => 0 * hi.getD t 0 + -1 * r.getD t 0) (fun t => by have := h5 t; linarith) (by rw [hsum]; ring)
        linarith
    · have := key (fun t => 1 * hi.getD t 0 + -1 * r.getD t 0) (fun t => by have := hbd' t; linarith) (by rw [hsum]; ring)
      linarith

/-! ### Small steps -/

section Steps
variable {C Γ : CharLattice k I →+ ℤ}

/-- The roots of the Levi subgroup with a value `2 · 11ʲ`, `j < i`. -/
def Small (hT : IsMaxTorusIdeal k A I) (C Γ : CharLattice k I →+ ℤ) (i : ℕ) : Set (CharLattice k I) := {β | β ∈ rootSet I hT.isTorus ∧ C β = 0 ∧ ∃ j < i, Γ β = 2 * (11 ^ j : ℕ)}

/-- A sum of roots of the value `2 q`: either one of the roots has the value `2 q`, or all are small. -/
theorem closure_split {i : ℕ} {μ : CharLattice k I} (h : μ ∈ AddSubmonoid.closure (Gen hT C Γ 11 (11 ^ i))) (hμ : Γ μ = 2 * (11 ^ i : ℕ)) :
    (μ ∈ rootSet I hT.isTorus ∧ C μ = 0) ∨ μ ∈ AddSubmonoid.closure (Small hT C Γ i) := by
  have hpos : ∀ ν ∈ AddSubmonoid.closure (Gen hT C Γ 11 (11 ^ i)), ν = 0 ∨ 0 < Γ ν := fun ν hν => by
    induction hν using AddSubmonoid.closure_induction with
    | mem x hx => obtain ⟨-, -, j, -, h4⟩ := hx; exact .inr (by rw [h4]; positivity)
    | zero => exact .inl rfl
    | add x y _ _ hx hy =>
      rcases hx with rfl | hx
      · rwa [zero_add]
      · rcases hy with rfl | hy
        · rw [add_zero]; exact .inr hx
        · rw [map_add]; exact .inr (add_pos hx hy)
  have key : μ ∈ AddSubmonoid.closure (Small hT C Γ i) ∨ ∃ ρ ∈ rootSet I hT.isTorus, C ρ = 0 ∧ Γ ρ = 2 * (11 ^ i : ℕ) ∧ μ - ρ ∈ AddSubmonoid.closure (Gen hT C Γ 11 (11 ^ i)) := by
    clear hμ
    induction h using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨h1, h2, j, h3, h4⟩ := hx
      rcases ((Nat.pow_le_pow_iff_right (by norm_num)).1 h3).eq_or_lt with rfl | h5
      · exact .inr ⟨x, h1, h2, h4, by rw [sub_self]; exact zero_mem _⟩
      · exact .inl (AddSubmonoid.subset_closure ⟨h1, h2, j, h5, h4⟩)
    | zero => exact .inl (zero_mem _)
    | add x y hx' hy' hx hy =>
      rcases hx with hx | ⟨ρ, h1, h2, h3, h4⟩
      · rcases hy with hy | ⟨ρ, h1, h2, h3, h4⟩
        · exact .inl (add_mem hx hy)
        · exact .inr ⟨ρ, h1, h2, h3, by rw [add_sub_assoc]; exact add_mem hx' h4⟩
      · exact .inr ⟨ρ, h1, h2, h3, by rw [add_sub_right_comm]; exact add_mem h4 hy'⟩
  rcases key with h1 | ⟨ρ, h1, h2, h3, h4⟩
  · exact .inr h1
  · rcases hpos _ h4 with h5 | h5
    · rw [sub_eq_zero.1 h5]; exact .inl ⟨h1, h2⟩
    · rw [map_sub, hμ, h3, sub_self] at h5; exact absurd h5 (lt_irrefl _)

theorem vec_add (χ μ : CharLattice k I) (s : Fin 8) : (vec hred hT a (χ + μ)).getD s 0 = (vec hred hT a χ).getD s 0 + (vec hred hT a μ).getD s 0 := by
  rw [vec_getD, vec_getD, vec_getD, map_add]

theorem UA_empty (l : List ℤ) : UA ∅ l := fun s hs => absurd hs (Finset.notMem_empty s)

/-- **The height of a sum of small roots.** -/
theorem small_height (h : IsLabelled b a datE8) (hC : ∀ j, 0 ≤ C (a j).1) (hΓ : ∀ j, C (a j).1 = 0 → 0 ≤ Γ (a j).1) {i : ℕ} {μ : CharLattice k I} (hμ : μ ∈ AddSubmonoid.closure (Small hT C Γ i)) :
    (∀ s, 0 ≤ cw hred hT a datE8 s μ) ∧ (∀ s, cw hred hT a datE8 s μ ≠ 0 → 11 * Γ (a s).1 ≤ 2 * (11 ^ i : ℕ)) ∧ 11 * Γ μ ≤ 2 * (11 ^ i : ℕ) * ∑ s, cw hred hT a datE8 s μ := by
  induction hμ using AddSubmonoid.closure_induction with
  | zero => simp
  | add x y _ _ hx hy =>
    obtain ⟨h1, h2, h3⟩ := hx
    obtain ⟨h4, h5, h6⟩ := hy
    refine ⟨fun s => by rw [map_add]; exact add_nonneg (h1 s) (h4 s), fun s hs => ?_, ?_⟩
    · by_cases h7 : cw hred hT a datE8 s x = 0
      · exact h5 s fun h8 => hs (by rw [map_add, h7, h8, add_zero])
      · exact h2 s h7
    · simp only [map_add, Finset.sum_add_distrib, mul_add]; exact add_le_add h3 h6
  | mem β hβ =>
    obtain ⟨h1, h2, j, h3, h4⟩ := hβ
    have h5 := apply_vec (hred := hred) h C (χ := β) fun _ => h1
    have h6 := apply_vec (hred := hred) h Γ (χ := β) fun _ => h1
    have h7 : 11 * Γ β ≤ 2 * (11 ^ i : ℕ) := by
      rw [h4]
      have : 11 ^ (j + 1) ≤ 11 ^ i := Nat.pow_le_pow_right (by norm_num) h3
      rw [pow_succ] at this
      have : ((11 ^ j * 11 : ℕ) : ℤ) ≤ (11 ^ i : ℕ) := by exact_mod_cast this
      push_cast at this ⊢; linarith
    obtain ⟨g1, -, g3⟩ := pos_of (A := ∅) (fun s _ => hC s) (fun s _ => hΓ s) (vec_mem h ⟨β, h1⟩) (UA_empty _) (h5.trans h2) (by rw [h6, h4]; positivity)
    simp only [vec_getD] at g1 g3
    refine ⟨g1, fun s hs => ?_, ?_⟩
    · have := g3 s hs; rw [h6] at this; linarith
    · obtain ⟨s, hs⟩ := ne_zero_Z8 _ (vec_mem (hred := hred) h ⟨β, h1⟩)
      rw [vec_getD] at hs
      change cw hred hT a datE8 s β ≠ 0 at hs
      have h8 := Finset.single_le_sum (fun t _ => g1 t) (Finset.mem_univ s)
      have h9 : 1 ≤ ∑ s, cw hred hT a datE8 s β := by have := g1 s; omega
      refine h7.trans (le_mul_of_one_le_right (by positivity) h9)

/-- A step by a root of the Levi subgroup of value `2 q`. -/
def RSt (hT : IsMaxTorusIdeal k A I) (C Γ : CharLattice k I →+ ℤ) (i : ℕ) (β β' : rootSet I hT.isTorus) : Prop := ∃ ρ ∈ rootSet I hT.isTorus, C ρ = 0 ∧ Γ ρ = 2 * (11 ^ i : ℕ) ∧ β'.1 = β.1 + ρ

/-- A step in the support of `x(1)`. -/
def SSt (hT : IsMaxTorusIdeal k A I) (C Γ : CharLattice k I →+ ℤ) (i : ℕ) (β β' : rootSet I hT.isTorus) : Prop :=
  C β'.1 = C β.1 ∧ Γ β'.1 = Γ β.1 + 2 * (11 ^ i : ℕ) ∧ β'.1 - β.1 ∈ AddSubmonoid.closure (Gen hT C Γ 11 (11 ^ i))

theorem SSt.split {i : ℕ} {β β' : rootSet I hT.isTorus} (h : SSt hT C Γ i β β') : RSt hT C Γ i β β' ∨ β'.1 - β.1 ∈ AddSubmonoid.closure (Small hT C Γ i) := by
  have h1 : Γ (β'.1 - β.1) = 2 * (11 ^ i : ℕ) := by rw [map_sub, h.2.1]; ring
  refine (closure_split h.2.2 h1).imp (fun h2 => ⟨_, h2.1, h2.2, h1, (add_sub_cancel _ _).symm⟩) id

/-- **A chain in the support**: either all steps are roots, or the height increases by at least `11` in some step. -/
theorem chain_split (h : IsLabelled b a datE8) (hC : ∀ j, 0 ≤ C (a j).1) (hΓ : ∀ j, C (a j).1 = 0 → 0 ≤ Γ (a j).1) {i : ℕ} (n : ℕ) : ∀ {β β' : rootSet I hT.isTorus}, Reach (SSt hT C Γ i) n β β' →
    (∀ s, 0 ≤ cw hred hT a datE8 s (β'.1 - β.1)) ∧ (∀ s, cw hred hT a datE8 s (β'.1 - β.1) ≠ 0 → C (a s).1 = 0 ∧ Γ (a s).1 ≤ 2 * (11 ^ i : ℕ)) ∧ (n : ℤ) ≤ ∑ s, cw hred hT a datE8 s (β'.1 - β.1) ∧
    (Reach (RSt hT C Γ i) n β β' ∨ (n : ℤ) + 10 ≤ ∑ s, cw hred hT a datE8 s (β'.1 - β.1) ∧ ∃ μ, 11 ≤ ∑ s, cw hred hT a datE8 s μ ∧
      ∀ s, 0 ≤ cw hred hT a datE8 s μ ∧ cw hred hT a datE8 s μ ≤ cw hred hT a datE8 s (β'.1 - β.1) ∧ (cw hred hT a datE8 s μ ≠ 0 → 11 * Γ (a s).1 ≤ 2 * (11 ^ i : ℕ))) := by
  have hq : (0 : ℤ) < (11 ^ i : ℕ) := by positivity
  induction n with
  | zero => rintro β _ rfl; simp [Reach]
  | succ n ih =>
    rintro β β' ⟨δ, h1, h2⟩
    obtain ⟨g1, g2, g3, g4⟩ := ih h1
    have hsum : ∀ s, cw hred hT a datE8 s (β'.1 - β.1) = cw hred hT a datE8 s (δ.1 - β.1) + cw hred hT a datE8 s (β'.1 - δ.1) := fun s => by rw [← map_add]; congr 1; abel
    have hΓδ : Γ (β'.1 - δ.1) = 2 * (11 ^ i : ℕ) := by rw [map_sub, h2.2.1]; ring
    have hCδ : C (β'.1 - δ.1) = 0 := by rw [map_sub, h2.1, sub_self]
    simp only [hsum, Finset.sum_add_distrib]
    -- the last step
    have hstep : (∀ s, 0 ≤ cw hred hT a datE8 s (β'.1 - δ.1)) ∧ (∀ s, cw hred hT a datE8 s (β'.1 - δ.1) ≠ 0 → C (a s).1 = 0 ∧ Γ (a s).1 ≤ 2 * (11 ^ i : ℕ)) ∧ 1 ≤ ∑ s, cw hred hT a datE8 s (β'.1 - δ.1) ∧
        (RSt hT C Γ i δ β' ∨ 11 ≤ ∑ s, cw hred hT a datE8 s (β'.1 - δ.1) ∧ ∀ s, cw hred hT a datE8 s (β'.1 - δ.1) ≠ 0 → 11 * Γ (a s).1 ≤ 2 * (11 ^ i : ℕ)) := by
      rcases h2.split with h3 | h3
      · obtain ⟨ρ, h4, h5, h6, h7⟩ := h3
        have h8 : β'.1 - δ.1 = ρ := by rw [h7, add_sub_cancel_left]
        have e1 := apply_vec (hred := hred) h C (χ := ρ) fun _ => h4
        have e2 := apply_vec (hred := hred) h Γ (χ := ρ) fun _ => h4
        obtain ⟨k1, k2, k3⟩ := pos_of (A := ∅) (fun s _ => hC s) (fun s _ => hΓ s) (vec_mem h ⟨ρ, h4⟩) (UA_empty _) (e1.trans h5) (by rw [e2, h6]; positivity)
        simp only [vec_getD] at k1 k2 k3
        rw [h8]
        refine ⟨k1, fun s hs => ⟨by by_contra h9; exact hs (k2 s h9), by have := k3 s hs; rwa [e2, h6] at this⟩, ?_, .inl ⟨ρ, h4, h5, h6, h7⟩⟩
        obtain ⟨s, hs⟩ := ne_zero_Z8 _ (vec_mem (hred := hred) h ⟨ρ, h4⟩)
        rw [vec_getD] at hs
        change cw hred hT a datE8 s ρ ≠ 0 at hs
        have h9 := Finset.single_le_sum (fun t _ => k1 t) (Finset.mem_univ s)
        have := k1 s; omega
      · obtain ⟨k1, k2, k3⟩ := small_height (hred := hred) h hC hΓ h3
        rw [hΓδ] at k3
        have h9 : 11 ≤ ∑ s, cw hred hT a datE8 s (β'.1 - δ.1) := le_of_mul_le_mul_left (by linarith) (show (0 : ℤ) < 2 * (11 ^ i : ℕ) by positivity)
        refine ⟨k1, fun s hs => ⟨?_, ?_⟩, by omega, .inr ⟨h9, k2⟩⟩
        · -- the coefficients outside the Levi subgroup
          have e1 : ∀ ν ∈ AddSubmonoid.closure (Small hT C Γ i), C (a s).1 ≠ 0 → cw hred hT a datE8 s ν = 0 := fun ν hν hCs => by
            induction hν using AddSubmonoid.closure_induction with
            | zero => exact map_zero _
            | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
            | mem β hβ =>
              obtain ⟨m1, m2, j, m3, m4⟩ := hβ
              have := (pos_of (A := ∅) (fun s _ => hC s) (fun s _ => hΓ s) (vec_mem (hred := hred) h ⟨β, m1⟩) (UA_empty _) ((apply_vec h C fun _ => m1).trans m2)
                (by rw [apply_vec h Γ fun _ => m1, m4]; positivity)).2.1 s hCs
              rwa [vec_getD] at this
          by_contra h10; exact hs (e1 _ h3 h10)
        · have := k2 s hs; linarith
    obtain ⟨k1, k2, k3, k4⟩ := hstep
    refine ⟨fun s => add_nonneg (g1 s) (k1 s), fun s hs => ?_, by push_cast; linarith, ?_⟩
    · by_cases h3 : cw hred hT a datE8 s (δ.1 - β.1) = 0
      · exact k2 s fun h4 => hs (by rw [h3, h4, add_zero])
      · exact g2 s h3
    · rcases k4 with k4 | ⟨k4, k5⟩
      · rcases g4 with g4 | ⟨g4, μ, m1, m2⟩
        · exact .inl ⟨δ, g4, k4⟩
        · exact .inr ⟨by push_cast; linarith, μ, m1, fun s => ⟨(m2 s).1, by have := (m2 s).2.1; have := k1 s; linarith, (m2 s).2.2⟩⟩
      · exact .inr ⟨by push_cast; linarith, β'.1 - δ.1, k4, fun s => ⟨k1 s, by have := g1 s; linarith, k5 s⟩⟩

end Steps

/-! ### The two cases -/

/-- The nonnegative roots are the vectors in `posE8`. -/
theorem nonneg_Z8 : ∀ l ∈ Z8, (∀ s : Fin 8, 0 ≤ l.getD s 0) → l ∈ List.map (List.map fun n : ℕ => (n : ℤ)) posE8 := by decide +kernel

theorem getD_cast (l : List ℕ) (s : ℕ) : (List.map (fun n : ℕ => (n : ℤ)) l).getD s 0 = ((l.getD s 0 : ℕ) : ℤ) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[s]? <;> rfl

theorem length_posE8 : ∀ l ∈ posE8, l.length = 8 := by decide +kernel

/-- Bounds for differences of heights. -/
theorem height_bound {l l' : List ℤ} (hl : l ∈ Z8) (hl' : l' ∈ Z8) (h0 : ∀ s : Fin 8, 0 ≤ l.getD s 0) (h1 : ∀ s : Fin 8, l.getD s 0 ≤ l'.getD s 0) {j : Fin 8} (hj : l.getD j 0 = l'.getD j 0)
    (hj' : 0 < l.getD j 0) : ∑ s : Fin 8, (l'.getD s 0 - l.getD s 0) ≤ 27 ∧ ∀ t : Fin 8, t ≠ j → l.getD t 0 = l'.getD t 0 → ∑ s : Fin 8, (l'.getD s 0 - l.getD s 0) ≤ 16 := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 (nonneg_Z8 l hl h0)
  obtain ⟨m', hm', rfl⟩ := List.mem_map.1 (nonneg_Z8 l' hl' fun s => (h0 s).trans (h1 s))
  simp only [getD_cast, Nat.cast_inj, Nat.cast_le, Nat.cast_pos] at h1 hj hj' ⊢
  have h2 := heights_E8'.chk m hm m' hm' h1 j hj hj'
  have h3 : ∑ s : Fin 8, (((m'.getD s 0 : ℕ) : ℤ) - (m.getD s 0 : ℕ)) = (m'.sum : ℕ) - (m.sum : ℕ) := by
    rw [Finset.sum_sub_distrib, sum_eq_sum (length_posE8 m hm), sum_eq_sum (length_posE8 m' hm')]; push_cast; rfl
  rw [h3]
  exact ⟨by have := h2.1; omega, fun t ht h4 => by have := h2.2 ⟨t, ht, h4⟩; omega⟩

/-- A homomorphism to `L_c` is a homomorphism to `L_θ` if the roots of `L_c` are roots of `L_θ`. -/
theorem levi_le {c θ : Cocharacter k (Spec[k] A)} (hc : CocharFactorsThrough I c) (hθ : CocharFactorsThrough I θ) (hT : IsMaxTorusIdeal k A I)
    (h : ∀ β ∈ rootSet I hT.isTorus, cocharLatticeOf I c hc β = 0 → cocharLatticeOf I θ hθ β = 0) : leviSubgroup k k c ≤ leviSubgroup k k θ := fun x hx => by
  have h1 := (dynamicLeviIdeal_le_dynamicLeviIdeal_iff I hT.isTorus θ c hθ hc).2 fun β hβ h0 => h β hβ h0
  exact (killsIdeal_levi_iff k _).1 fun f hf => (killsIdeal_levi_iff k _).2 hx f (h1 hf)

/-- A lexicographic combination of two functionals. -/
theorem exists_lex (f g : CharLattice k I →+ ℤ) (hT : IsMaxTorusIdeal k A I) : ∃ M : ℕ, ∀ β ∈ rootSet I hT.isTorus, 0 ≤ (M • f + g) β → 0 ≤ f β ∧ (f β = 0 → 0 ≤ g β) := by
  refine ⟨1 + ∑ β : rootSet I hT.isTorus, (g β.1).natAbs, fun β hβ h => ?_⟩
  set M := 1 + ∑ β : rootSet I hT.isTorus, (g β.1).natAbs with hM
  have h1 : (g β).natAbs ≤ ∑ β : rootSet I hT.isTorus, (g β.1).natAbs := Finset.single_le_sum (f := fun β : rootSet I hT.isTorus => (g β.1).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨β, hβ⟩)
  rw [AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul] at h
  refine ⟨?_, fun h0 => by rwa [h0, mul_zero, zero_add] at h⟩
  by_contra! hlt
  have h2 : (M : ℤ) * f β ≤ M * (-1) := mul_le_mul_of_nonneg_left (by omega) (by positivity)
  omega

section Cases
variable [CharP k 11] {c γ : Cocharacter k (Spec[k] A)} (hc : CocharFactorsThrough I c) (hγI : CocharFactorsThrough I γ) {ψ : A →ₐc[k] SLHopf k (Fin 2)} {i : ℕ}

/-- Steps in terms of vectors. -/
theorem RSt.vec {C Γ : CharLattice k I →+ ℤ} (h : IsLabelled b a datE8) {X : Fin 8 → ℤ} {S : Finset (Fin 8)}
    (hX : ∀ β ∈ rootSet I hT.isTorus, ((11 ^ i : ℕ) : ℤ) ∣ Γ β → UA S (vec hred hT a β) ∧ val X (vec hred hT a β) * (11 ^ i : ℕ) = Γ β) {β β' : rootSet I hT.isTorus} (hs : RSt hT C Γ i β β') :
    RStep X (fun s => C (a s).1) S (Eleven.vec hred hT a β.1) (Eleven.vec hred hT a β'.1) := by
  obtain ⟨ρ, h1, h2, h3, h4⟩ := hs
  obtain ⟨h5, h6⟩ := hX ρ h1 (by rw [h3]; exact dvd_mul_left _ _)
  refine ⟨_, vec_mem h ⟨ρ, h1⟩, h5, (apply_vec h C fun _ => h1).trans h2, ?_, fun s => by rw [h4, vec_add]⟩
  rw [h3] at h6
  exact mul_right_cancel₀ (by positivity) h6

set_option maxHeartbeats 1000000 in
/-- The chain: all steps are roots. -/
theorem exists_root_chain (h : IsLabelled b a datE8) (hss : IsSemisimpleGroup I hred hT) (hγ : ∀ s, ptHom ψ (tor s) = cocharEval (k := k) γ s)
    (hψ : (kPointsPullHom (k := k) ψ).range ≤ leviSubgroup k k c) (hca : ∀ j, 0 ≤ cocharLatticeOf I c hc (a j).1) (hγa : ∀ j, cocharLatticeOf I c hc (a j).1 = 0 → 0 ≤ cocharLatticeOf I γ hγI (a j).1)
    (hpar : ∀ (j : Fin 8) (θ : Cocharacter k (Spec[k] A)) (hθ : CocharFactorsThrough I θ), cocharLatticeOf I θ hθ = cw hred hT a datE8 j → ptHom ψ (upper 1) ∈ parSubgroup k k θ)
    {n : ℤ} (hn0 : 0 < n) (hlink : HasLink 11 i (mat (adAct ψ)) (lev c n)) :
    ∃ β₀ β₁ β₂ : rootSet I hT.isTorus, cocharLatticeOf I c hc β₀.1 = n ∧ cocharLatticeOf I γ hγI β₀.1 = -20 * (11 ^ i : ℕ) ∧ Reach (RSt hT (cocharLatticeOf I c hc) (cocharLatticeOf I γ hγI) i) 9 β₀ β₁ ∧
      cocharLatticeOf I c hc β₂.1 = cocharLatticeOf I c hc β₁.1 ∧ cocharLatticeOf I γ hγI β₂.1 = cocharLatticeOf I γ hγI β₁.1 + 22 * (11 ^ i : ℕ) ∧
      ∀ s, cw hred hT a datE8 s β₁.1 ≤ cw hred hT a datE8 s β₂.1 := by
  set C := cocharLatticeOf I c hc with hC
  set Γ := cocharLatticeOf I γ hγI with hΓ
  have hq : (0 : ℤ) < (11 ^ i : ℕ) := by positivity
  obtain ⟨β₀, β₁, β₂, -, h1, h2, h3, ⟨h4, h5, h6⟩, -⟩ := exists_chain_proj (p := 11) hred hT hc hγI hγ hψ hn0.ne' hlink (s := 9) (s' := 0) (by norm_num)
    (Q := fun m β β' => C β'.1 = C β.1 ∧ Γ β'.1 = Γ β.1 + 2 * m ∧ (∀ s, cw hred hT a datE8 s β.1 ≤ cw hred hT a datE8 s β'.1) ∧ β'.1 - β.1 ∈ AddSubmonoid.closure (Gen hT C Γ 11 m))
    fun m β β' g1 g2 ⟨v, g3, g4⟩ => ⟨g1, g2, fun s => by
      obtain ⟨θ, hθ, hθj⟩ := exists_cocharLatticeOf_eq I hT.isTorus (cw hred hT a datE8 s)
      rw [← hθj]
      exact le_of_proj_ne_zero (hT := hT) hθ (hpar s θ hθ hθj) g3 g4, support h hss hc hγI hγ hψ g3 g4 g2⟩
  have h2' : Γ β₀.1 = -20 * (11 ^ i : ℕ) := by rw [h2]; push_cast; ring
  have h3' : Reach (SSt hT C Γ i) 9 β₀ β₁ := h3.map id (fun _ _ ⟨g1, g2, _, g4⟩ => ⟨g1, g2, g4⟩) 9
  have h5' : Γ β₂.1 = Γ β₁.1 + 22 * (11 ^ i : ℕ) := by rw [h5, pow_succ]; push_cast; ring
  obtain ⟨g1, g2, -, g4⟩ := chain_split (hred := hred) h hca hγa 9 h3'
  refine ⟨β₀, β₁, β₂, h1, h2', g4.resolve_right ?_, h4, h5', h6.1⟩
  rintro ⟨g5, μ, g6, g7⟩
  -- the first root is positive
  have hC₁ : C β₁.1 = C β₀.1 := by
    have : ∀ m {β β'}, Reach (SSt hT C Γ i) m β β' → C β'.1 = C β.1 := fun m => by
      induction m with
      | zero => rintro β _ rfl; rfl
      | succ m ih => rintro β β' ⟨δ, k1, k2⟩; exact k2.1.trans (ih k1)
    exact this 9 h3'
  have hΓ₁ : Γ β₁.1 = Γ β₀.1 + 18 * (11 ^ i : ℕ) := by
    have : ∀ m {β β'}, Reach (SSt hT C Γ i) m β β' → Γ β'.1 = Γ β.1 + 2 * m * (11 ^ i : ℕ) := fun m => by
      induction m with
      | zero => rintro β _ rfl; simp
      | succ m ih => rintro β β' ⟨δ, k1, k2⟩; rw [k2.2.1, ih k1]; push_cast; ring
    rw [this 9 h3']; norm_num
  have e0 : ∀ (y : CharLattice k I →+ ℤ) (β : rootSet I hT.isTorus), y β.1 = ∑ s : Fin 8, cw hred hT a datE8 s β.1 * y (a s).1 := fun y β => by
    rw [← apply_vec (hred := hred) h y (fun _ => β.2), val]
    exact Finset.sum_congr rfl fun s _ => by rw [vec_getD]
  obtain ⟨j, hj, hj'⟩ : ∃ j, 0 < C (a j).1 ∧ 0 < cw hred hT a datE8 j β₀.1 := by
    by_contra! hcon
    refine absurd (hn0.trans_eq (h1.symm.trans (e0 C β₀))) (not_lt.2 (Finset.sum_nonpos fun j _ => ?_))
    rcases (hca j).eq_or_lt with h8 | h8
    · rw [← h8, mul_zero]
    · exact mul_nonpos_of_nonpos_of_nonneg (hcon j h8) h8.le
  have hl0 : ∀ s : Fin 8, 0 ≤ (vec hred hT a β₀.1).getD s 0 := by
    rcases sign_Z8 _ (vec_mem (hred := hred) h β₀) with h8 | h8
    · exact h8
    · have := h8 j; rw [vec_getD] at this; omega
  have hdj : cw hred hT a datE8 j (β₁.1 - β₀.1) = 0 := by by_contra h8; exact hj.ne' (g2 j h8).1
  have hsm : ∀ s, s ≠ j → C (a s).1 = 0 ∧ Γ (a s).1 ≤ 2 * (11 ^ i : ℕ) := fun s hs => g2 s fun h8 => by
    have h9 := (height_bound (l := vec hred hT a β₀.1) (l' := vec hred hT a β₁.1) (vec_mem h _) (vec_mem h _) hl0 (fun s => by
      rw [vec_getD, vec_getD]; have := g1 s; rw [map_sub] at this; linarith) (j := j) (by rw [vec_getD, vec_getD]; rw [map_sub] at hdj; linarith) (by rwa [vec_getD])).2 s hs
      (by rw [vec_getD, vec_getD]; rw [map_sub] at h8; linarith)
    simp only [vec_getD, ← map_sub] at h9
    push_cast at g5; linarith
  have hdj2 : cw hred hT a datE8 j β₂.1 = cw hred hT a datE8 j β₁.1 := by
    have h8 : C β₂.1 - C β₁.1 = 0 := by rw [h4, sub_self]
    rw [e0 C β₂, e0 C β₁, ← Finset.sum_sub_distrib, Finset.sum_eq_single j (fun s _ hs => by rw [(hsm s hs).1]; ring) (by simp), ← sub_mul] at h8
    exact sub_eq_zero.1 ((mul_eq_zero.1 h8).resolve_right hj.ne')
  have h27 := (height_bound (l := vec hred hT a β₀.1) (l' := vec hred hT a β₂.1) (vec_mem h _) (vec_mem h _) hl0 (fun s => by
      rw [vec_getD, vec_getD]; have := g1 s; rw [map_sub] at this; have := h6.1 s; linarith) (j := j) (by rw [vec_getD, vec_getD]; rw [map_sub] at hdj; linarith) (by rwa [vec_getD])).1
  simp only [vec_getD] at h27
  have h40 : ∑ s : Fin 8, (cw hred hT a datE8 s β₂.1 - cw hred hT a datE8 s β₀.1) * Γ (a s).1 = 40 * (11 ^ i : ℕ) := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [← e0 Γ β₂, ← e0 Γ β₀, h5', hΓ₁, h2']; ring
  have hbd : ∀ s ∈ Finset.univ, 11 * ((cw hred hT a datE8 s β₂.1 - cw hred hT a datE8 s β₀.1) * Γ (a s).1) ≤
      22 * (11 ^ i : ℕ) * (cw hred hT a datE8 s β₂.1 - cw hred hT a datE8 s β₀.1) - 20 * (11 ^ i : ℕ) * cw hred hT a datE8 s μ := fun s _ => by
    obtain ⟨m1, m2, m3⟩ := g7 s
    have m4 := h6.1 s
    have m5 := g1 s
    rw [map_sub] at m2 m5
    set D := cw hred hT a datE8 s β₂.1 - cw hred hT a datE8 s β₀.1 with hD
    have m6 : cw hred hT a datE8 s μ ≤ D := by linarith
    have m7 : 0 ≤ D := m1.trans m6
    by_cases hs : s = j
    · subst hs
      have h8 : D = 0 := by rw [hD, hdj2]; rwa [map_sub] at hdj
      have h9 : cw hred hT a datE8 s μ = 0 := by linarith
      rw [h8, h9]; simp
    · by_cases h8 : cw hred hT a datE8 s μ = 0
      · rw [h8]
        have := mul_le_mul_of_nonneg_left (hsm s hs).2 m7
        linarith
      · have h9 := mul_le_mul_of_nonneg_left (m3 h8) m7
        have h10 := mul_le_mul_of_nonneg_left m6 hq.le
        linarith
  have hfin := Finset.sum_le_sum hbd
  rw [← Finset.mul_sum, h40, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hfin
  have h12 := mul_le_mul_of_nonneg_left h27 hq.le
  have h13 := mul_le_mul_of_nonneg_left g6 hq.le
  linarith

end Cases

end Eleven
end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
