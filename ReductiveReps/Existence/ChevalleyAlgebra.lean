/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.Existence.UnimodularForm

/-!
# The Chevalley algebra of an even unimodular root lattice

Let `F` be a `UnimodularForm r` and `Φ` its set of roots. For a commutative ring `R` let `V` be the free module of functions on `Fin r ⊕ Φ`, with vectors
`H x` (`x ∈ ℤ^r`) and `E a` (`a ∈ Φ`; `E a = 0` if `a` is not a root).

* `UnimodularForm.br R`: the bilinear product with `[H x, H y] = 0`, `[H x, E a] = B(x, a) E a`, `[E a, E b] = eps(a, b) E (a + b)` if `a + b ≠ 0` and
  `[E a, E (-a)] = -H a`. (This is the construction of I. Frenkel and V. Kac for simply laced types; no table of structure constants is needed.)
* `UnimodularForm.ad_br`: `ad (E a)` is a derivation, over `ℤ`.
* `UnimodularForm.adTwo`: the map `(ad E_a)^2 / 2`.
* `UnimodularForm.xMap_br`: `x_a(t) = 1 + t ad E_a + t^2 (ad E_a)^2 / 2` is an automorphism of the product over every commutative ring.
-/

open scoped Matrix

namespace UnimodularForm

variable {r : ℕ} (F : UnimodularForm r)

/-- The type of roots. -/
abbrev Root : Type := {x : Fin r → ℤ // F.IsRoot x}

noncomputable instance : Fintype F.Root := have := F.finite_root; Fintype.ofFinite _

/-- The index set of the basis. -/
abbrev Ix : Type := Fin r ⊕ F.Root

variable (R : Type*) [CommRing R]

/-- The vector `E x`, zero if `x` is not a root. -/
def Ev (x : Fin r → ℤ) : F.Ix → R := Sum.elim (fun _ => 0) fun a => if a.1 = x then 1 else 0

/-- The vector `H x`. -/
def Hv (x : Fin r → ℤ) : F.Ix → R := Sum.elim (fun i => (x i : R)) fun _ => 0

/-- The products of the basis vectors, over `ℤ`. -/
def sc : F.Ix → F.Ix → F.Ix → ℤ
  | .inl _, .inl _ => 0
  | .inl i, .inr b => F.B (Pi.single i 1) b.1 • F.Ev ℤ b.1
  | .inr a, .inl j => -F.B a.1 (Pi.single j 1) • F.Ev ℤ a.1
  | .inr a, .inr b => if a.1 + b.1 = 0 then -F.Hv ℤ a.1 else F.eps a.1 b.1 • F.Ev ℤ (a.1 + b.1)

/-- The product. -/
noncomputable def br : (F.Ix → R) →ₗ[R] (F.Ix → R) →ₗ[R] (F.Ix → R) :=
  LinearMap.mk₂ R (fun u v l => ∑ i, ∑ j, u i * v j * (F.sc i j l : R))
    (fun u u' v => by funext l; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun c u v => by funext l; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc])
    (fun u v v' => by funext l; simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun c u v => by
      funext l; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)

lemma br_apply (u v : F.Ix → R) (l) : F.br R u v l = ∑ i, ∑ j, u i * v j * (F.sc i j l : R) := rfl

variable {F R}

lemma Ev_eq (b : F.Root) : F.Ev R b.1 = Pi.single (.inr b) 1 := by
  funext l
  rcases l with i | a
  · simp [Ev]
  · simp [Ev, Pi.single_apply, Subtype.ext_iff]

lemma Hv_single (i : Fin r) : F.Hv R (Pi.single i 1) = Pi.single (.inl i) 1 := by
  funext l
  rcases l with j | a
  · simp [Hv, Pi.single_apply]
  · simp [Hv]

lemma Ev_of_not {x} (h : ¬F.IsRoot x) : F.Ev R x = 0 := by
  funext l
  rcases l with j | a
  · rfl
  · exact ite_eq_right fun h1 : a.1 = x => h (h1 ▸ a.2)

lemma Hv_add (x y) : F.Hv R (x + y) = F.Hv R x + F.Hv R y := by funext l; rcases l with i | a <;> simp [Hv]
lemma Hv_neg (x) : F.Hv R (-x) = -F.Hv R x := by funext l; rcases l with i | a <;> simp [Hv]

lemma cast_Ev (x) : (fun l => ((F.Ev ℤ x l : ℤ) : R)) = F.Ev R x := by
  funext l; rcases l with i | a <;> simp [Ev]
lemma cast_Hv (x) : (fun l => ((F.Hv ℤ x l : ℤ) : R)) = F.Hv R x := by
  funext l; rcases l with i | a <;> simp [Hv]

/-- Compatibility with the reduction from `ℤ`. -/
lemma cast_br (u v : F.Ix → ℤ) : (fun l => ((F.br ℤ u v l : ℤ) : R)) = F.br R (fun l => (u l : R)) fun l => (v l : R) := by
  funext l; simp [br_apply]

lemma br_single (i j : F.Ix) : F.br R (Pi.single i 1) (Pi.single j 1) = fun l => (F.sc i j l : R) := by
  classical
  funext l
  rw [br_apply, Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp),
    Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- Decomposition of `H x`. -/
lemma Hv_eq_sum (x : Fin r → ℤ) : F.Hv ℤ x = ∑ i, x i • F.Hv ℤ (Pi.single i 1) := by
  funext l
  rw [Finset.sum_apply]
  rcases l with j | a
  · simp [Hv, Pi.single_apply]
  · simp [Hv]

lemma B_eq_sum (x y : Fin r → ℤ) : F.B x y = ∑ i, x i * F.B (Pi.single i 1) y := by
  simp only [B_single]; rw [B_eq]; rfl

lemma br_H_H (x y) : F.br ℤ (F.Hv ℤ x) (F.Hv ℤ y) = 0 := by
  rw [Hv_eq_sum x, Hv_eq_sum y]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Hv_single, br_single]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h : (fun l => (Int.cast (F.sc (.inl i) (.inl j) l) : ℤ)) = 0 := rfl
  rw [h, smul_zero, smul_zero]

lemma br_H_E (x b) : F.br ℤ (F.Hv ℤ x) (F.Ev ℤ b) = F.B x b • F.Ev ℤ b := by
  by_cases hb : F.IsRoot b
  swap
  · rw [Ev_of_not hb]; simp
  rw [Hv_eq_sum x, B_eq_sum, Finset.sum_smul]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Hv_single]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Ev_eq ⟨b, hb⟩, br_single, mul_smul, ← Ev_eq]; rfl

lemma br_E_H (x b) : F.br ℤ (F.Ev ℤ b) (F.Hv ℤ x) = -F.B b x • F.Ev ℤ b := by
  by_cases hb : F.IsRoot b
  swap
  · rw [Ev_of_not hb]; simp
  rw [Hv_eq_sum x, B_comm, B_eq_sum, ← Finset.sum_neg_distrib, Finset.sum_smul]
  simp only [map_sum, map_smul, Hv_single]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Ev_eq ⟨b, hb⟩, br_single, ← mul_neg, mul_smul, ← Ev_eq, B_comm]; rfl

lemma br_E_neg {a} (ha : F.IsRoot a) : F.br ℤ (F.Ev ℤ a) (F.Ev ℤ (-a)) = -F.Hv ℤ a := by
  rw [Ev_eq ⟨a, ha⟩, Ev_eq ⟨-a, ha.neg⟩, br_single]
  exact ite_eq_left (add_neg_cancel a)

lemma br_E_E {a b} (ha : F.IsRoot a) (hb : F.IsRoot b) (h : F.B a b ≠ -2) :
    F.br ℤ (F.Ev ℤ a) (F.Ev ℤ b) = F.eps a b • F.Ev ℤ (a + b) := by
  rw [Ev_eq ⟨a, ha⟩, Ev_eq ⟨b, hb⟩, br_single]
  refine ite_eq_right fun h1 => h ?_
  rw [show b = -a from eq_neg_of_add_eq_zero_right h1, B_neg_right, ha.B_self]

lemma br_E_E_zero {a b} (ha : F.IsRoot a) (hb : F.IsRoot b) (h : 0 ≤ F.B a b) : F.br ℤ (F.Ev ℤ a) (F.Ev ℤ b) = 0 := by
  rw [br_E_E ha hb (by omega), Ev_of_not fun h1 => ?_, smul_zero]
  have := (isRoot_add_iff ha hb).1 h1; omega

/-- `ad (E a)` is a derivation: the case of two root vectors. -/
lemma jacobi_E {a b c} (ha : F.IsRoot a) (hb : F.IsRoot b) (hc : F.IsRoot c) :
    F.br ℤ (F.Ev ℤ a) (F.br ℤ (F.Ev ℤ b) (F.Ev ℤ c)) =
      F.br ℤ (F.br ℤ (F.Ev ℤ a) (F.Ev ℤ b)) (F.Ev ℤ c) + F.br ℤ (F.Ev ℤ b) (F.br ℤ (F.Ev ℤ a) (F.Ev ℤ c)) := by
  have hab := neg_two_le_B ha hb
  have hac := neg_two_le_B ha hc
  have hbc := neg_two_le_B hb hc
  have hab2 := B_le_two ha hb
  have hac2 := B_le_two ha hc
  have hbc2 := B_le_two hb hc
  have hq := F.β_nonneg (a + b + c)
  rw [β_add_self, β_add_self, B_add_left, show F.β a a = 1 from ha, show F.β b b = 1 from hb, show F.β c c = 1 from hc] at hq
  -- the cases where two of the roots are opposite
  by_cases h1 : F.B a b = -2
  · obtain rfl := eq_neg_of_B ha hb h1
    rw [br_E_neg ha, map_neg, LinearMap.neg_apply, br_H_E]
    rw [B_neg_left] at hbc hbc2 hq
    rcases (by omega : F.B a c = -2 ∨ F.B a c = -1 ∨ F.B a c = 0 ∨ F.B a c = 1 ∨ F.B a c = 2) with h | h | h | h | h
    · obtain rfl := eq_neg_of_B ha hc h
      rw [br_E_E_zero hb hb (by rw [hb.B_self]; norm_num), br_E_neg ha, map_neg, br_E_H, h, map_zero, B_neg_left, ha.B_self]
      module
    · have hr := (isRoot_add_iff ha hc).2 h
      rw [br_E_E_zero hb hc (by rw [B_neg_left, h]; norm_num), br_E_E ha hc (by omega), map_smul,
        br_E_E hb hr (by rw [B_neg_left, B_add_right, ha.B_self, h]; norm_num), neg_add_cancel_left, map_zero, h, smul_smul, eps_add_right, eps_neg_left,
        eps_neg_left, eps_self ha]
      have := eps_mul_self (F := F) a c
      rw [show F.eps a c * (-1 * F.eps a c) = -1 by linear_combination -this]; module
    · rw [br_E_E_zero hb hc (by rw [B_neg_left, h]; norm_num), br_E_E_zero ha hc h.ge, h]; simp
    · have hr : F.IsRoot (-a + c) := (isRoot_add_iff hb hc).2 (by rw [B_neg_left, h])
      rw [br_E_E_zero ha hc (by omega), br_E_E hb hc (by rw [B_neg_left, h]; norm_num), map_smul,
        br_E_E ha hr (by rw [B_add_right, B_neg_right, ha.B_self, h]; norm_num), add_neg_cancel_left, map_zero, h, smul_smul, eps_add_right, eps_neg_left,
        eps_neg_right, eps_self ha]
      have := eps_mul_self (F := F) a c
      rw [show F.eps a c * (-1 * F.eps a c) = -1 by linear_combination -this]; module
    · obtain rfl := eq_of_B ha hc h
      have h2 : F.br ℤ (F.Ev ℤ (-c)) (F.Ev ℤ c) = F.Hv ℤ c := by
        have := br_E_neg hb; rwa [neg_neg, Hv_neg, neg_neg] at this
      rw [br_E_E_zero ha ha (by rw [ha.B_self]; norm_num), h2, br_E_H, ha.B_self, map_zero]; module
  by_cases h2 : F.B a c = -2
  · obtain rfl := eq_neg_of_B ha hc h2
    rw [br_E_neg ha, map_neg, br_E_H]
    rw [B_neg_right] at hbc hbc2 hq
    rw [F.B_comm b a] at hbc hbc2 ⊢
    rcases (by omega : F.B a b = -1 ∨ F.B a b = 0 ∨ F.B a b = 1 ∨ F.B a b = 2) with h | h | h | h
    · have hr := (isRoot_add_iff ha hb).2 h
      rw [br_E_E_zero hb hc (by rw [B_neg_right, B_comm, h]; norm_num), br_E_E ha hb (by omega), map_smul, LinearMap.smul_apply,
        br_E_E hr hc (by rw [B_neg_right, B_add_left, ha.B_self, F.B_comm b, h]; norm_num), map_zero, h, smul_smul, eps_add_left, eps_neg_right,
        eps_neg_right, eps_self ha, eps_swap' h, show a + b + -a = b by abel]
      have := eps_mul_self (F := F) a b
      rw [show F.eps a b * (-1 * -F.eps a b) = 1 by linear_combination this]; module
    · rw [br_E_E_zero hb hc (by rw [B_neg_right, B_comm, h]; norm_num), br_E_E_zero ha hb h.ge, h]; simp
    · have hr : F.IsRoot (b + -a) := (isRoot_add_iff hb hc).2 (by rw [B_neg_right, B_comm, h])
      have h3 : F.eps b a = -F.eps a b := by
        have h4 := eps_swap' (F := F) (x := a) (y := -b) (by rw [B_neg_right, h])
        rwa [eps_neg_left, eps_neg_right] at h4
      rw [br_E_E_zero ha hb (by omega), br_E_E hb hc (by rw [B_neg_right, B_comm, h]; norm_num), map_smul,
        br_E_E ha hr (by rw [B_add_right, B_neg_right, ha.B_self, h]; norm_num), show a + (b + -a) = b by abel, map_zero, h, smul_smul, eps_add_right,
        eps_neg_right, eps_neg_right, eps_self ha, h3]
      have := eps_mul_self (F := F) a b
      rw [show -F.eps a b * (F.eps a b * -1) = 1 by linear_combination this]; simp
    · obtain rfl := eq_of_B ha hb h
      rw [br_E_E_zero ha ha (by rw [ha.B_self]; norm_num), br_E_neg ha, map_neg, br_E_H, ha.B_self, map_zero]; simp
  by_cases h3 : F.B b c = -2
  · obtain rfl := eq_neg_of_B hb hc h3
    rw [br_E_neg hb, map_neg, br_E_H]
    rw [B_neg_right] at hac hac2 hq h2
    rcases (by omega : F.B a b = -1 ∨ F.B a b = 0 ∨ F.B a b = 1) with h | h | h
    · have hr := (isRoot_add_iff ha hb).2 h
      rw [br_E_E_zero ha hc (by rw [B_neg_right, h]; norm_num), br_E_E ha hb h1, map_smul, LinearMap.smul_apply,
        br_E_E hr hc (by rw [B_neg_right, B_add_left, hb.B_self, h]; norm_num), map_zero, h, smul_smul, eps_add_left, eps_neg_right,
        eps_neg_right, eps_self hb, add_neg_cancel_right]
      have := eps_mul_self (F := F) a b
      rw [show F.eps a b * (F.eps a b * -1) = -1 by linear_combination -this]; module
    · rw [br_E_E_zero ha hc (by rw [B_neg_right, h]; norm_num), br_E_E_zero ha hb h.ge, h]; simp
    · have hr : F.IsRoot (a + -b) := (isRoot_add_iff ha hc).2 (by rw [B_neg_right, h])
      have h4 : F.eps b a = -F.eps a b := by
        have h4 := eps_swap' (F := F) (x := a) (y := -b) (by rw [B_neg_right, h])
        rwa [eps_neg_left, eps_neg_right] at h4
      rw [br_E_E_zero ha hb (by omega), br_E_E ha hc (by rw [B_neg_right, h]; norm_num), map_smul,
        br_E_E hb hr (by rw [B_add_right, B_neg_right, hb.B_self, B_comm, h]; norm_num), show b + (a + -b) = a by abel, map_zero, h, smul_smul,
        eps_add_right, eps_neg_right, eps_neg_right, eps_self hb, h4]
      have := eps_mul_self (F := F) a b
      rw [show F.eps a b * (-F.eps a b * -1) = 1 by linear_combination this]; simp
  -- no two of the roots are opposite
  have e1 := br_E_E ha hb h1
  have e2 := br_E_E ha hc h2
  have e3 := br_E_E hb hc h3
  have z : ∀ {x y : Fin r → ℤ}, F.IsRoot x → ¬F.IsRoot y → F.br ℤ (F.Ev ℤ x) (F.Ev ℤ y) = 0 := fun _ hy => by rw [Ev_of_not hy, map_zero]
  have z' : ∀ {x y : Fin r → ℤ}, F.IsRoot x → ¬F.IsRoot y → F.br ℤ (F.Ev ℤ y) (F.Ev ℤ x) = 0 := fun _ hy => by
    rw [Ev_of_not hy, map_zero, LinearMap.zero_apply]
  rw [e1, e2, e3, map_smul, map_smul, map_smul, LinearMap.smul_apply]
  have rab := isRoot_add_iff ha hb
  have rac := isRoot_add_iff ha hc
  have rbc := isRoot_add_iff hb hc
  by_cases hsum : F.B a b + F.B a c + F.B b c = -3
  · have h4 : F.B a b = -1 := by omega
    have h5 : F.B a c = -1 := by omega
    have h6 : F.B b c = -1 := by omega
    have hz : a + b + c = 0 := F.eq_zero_of_β (by
      rw [β_add_self, β_add_self, B_add_left, show F.β a a = 1 from ha, show F.β b b = 1 from hb, show F.β c c = 1 from hc]; omega)
    have e4 : b + c = -a := by rw [eq_neg_iff_add_eq_zero, ← hz]; abel
    have e5 : a + c = -b := by rw [eq_neg_iff_add_eq_zero, ← hz]; abel
    have e6 : a + b = -c := by rw [eq_neg_iff_add_eq_zero, ← hz]
    have e7 : F.br ℤ (F.Ev ℤ (-c)) (F.Ev ℤ c) = F.Hv ℤ c := by
      have := br_E_neg hc.neg; rwa [neg_neg, Hv_neg, neg_neg] at this
    rw [e4, e5, e6, br_E_neg ha, br_E_neg hb, e7]
    have hc' : c = -a - b := by rw [← sub_eq_zero, ← hz]; abel
    have e8 : F.eps b c = -F.eps b a := by
      rw [hc', sub_eq_add_neg, eps_add_right, eps_neg_right, eps_neg_right, eps_self hb]; ring
    have e9 : F.eps a c = -F.eps a b := by
      rw [hc', sub_eq_add_neg, eps_add_right, eps_neg_right, eps_neg_right, eps_self ha]; ring
    rw [e8, e9, eps_swap' h4, hc', sub_eq_add_neg, Hv_add, Hv_neg, Hv_neg]
    module
  · by_cases h4 : F.B a b = -1 <;> by_cases h5 : F.B a c = -1 <;> by_cases h6 : F.B b c = -1
    · omega
    · have h7 : F.B b c = 0 ∨ 0 < F.B b c := by omega
      rw [z ha (by rw [rbc]; exact h6), smul_zero]
      rw [br_E_E (rab.2 h4) hc (by rw [B_add_left]; omega), br_E_E hb (rac.2 h5) (by rw [B_add_right, F.B_comm b a]; omega)]
      rcases h7 with h7 | h7
      · rw [smul_smul, smul_smul, eps_add_left, eps_add_right, eps_swap' h4, show b + (a + c) = a + b + c by abel]
        module
      · have : ¬F.IsRoot (a + b + c) := by rw [isRoot_add_iff (rab.2 h4) hc, B_add_left]; omega
        rw [show b + (a + c) = a + b + c by abel, Ev_of_not this]; simp
    · have h7 : F.B a c = 0 ∨ 0 < F.B a c := by omega
      rw [z hb (by rw [rac]; exact h5), smul_zero]
      rw [br_E_E (rab.2 h4) hc (by rw [B_add_left]; omega), br_E_E ha (rbc.2 h6) (by rw [B_add_right]; omega)]
      rcases h7 with h7 | h7
      · rw [smul_smul, smul_smul, eps_add_left, eps_add_right, show a + (b + c) = a + b + c by abel, add_zero]
        congr 1; ring
      · have : ¬F.IsRoot (a + b + c) := by rw [isRoot_add_iff (rab.2 h4) hc, B_add_left]; omega
        rw [show a + (b + c) = a + b + c by abel, Ev_of_not this]; simp
    · rw [z ha (by rw [rbc]; exact h6), z hb (by rw [rac]; exact h5), br_E_E_zero (rab.2 h4) hc (by rw [B_add_left]; omega)]; simp
    · have h7 : F.B a b = 0 ∨ 0 < F.B a b := by omega
      rw [z' hc (by rw [rab]; exact h4), smul_zero]
      rw [br_E_E ha (rbc.2 h6) (by rw [B_add_right]; omega), br_E_E hb (rac.2 h5) (by rw [B_add_right, F.B_comm b a]; omega)]
      rcases h7 with h7 | h7
      · rw [smul_smul, smul_smul, eps_add_right, eps_add_right, eps_swap h7, show b + (a + c) = a + (b + c) by abel, zero_add]
        congr 1; ring
      · have : ¬F.IsRoot (a + (b + c)) := by rw [isRoot_add_iff ha (rbc.2 h6), B_add_right]; omega
        rw [show b + (a + c) = a + (b + c) by abel, Ev_of_not this]; simp
    · rw [z ha (by rw [rbc]; exact h6), z' hc (by rw [rab]; exact h4), br_E_E_zero hb (rac.2 h5) (by rw [B_add_right, F.B_comm b a]; omega)]; simp
    · rw [z' hc (by rw [rab]; exact h4), z hb (by rw [rac]; exact h5), br_E_E_zero ha (rbc.2 h6) (by rw [B_add_right]; omega)]; simp
    · rw [z ha (by rw [rbc]; exact h6), z hb (by rw [rac]; exact h5), z' hc (by rw [rab]; exact h4)]; simp

/-- Induction over the basis vectors. -/
lemma hom_ext_basis {M : Type*} [AddCommGroup M] [Module R M] {f g : (F.Ix → R) →ₗ[R] M} (h1 : ∀ i, f (F.Hv R (Pi.single i 1)) = g (F.Hv R (Pi.single i 1)))
    (h2 : ∀ b, F.IsRoot b → f (F.Ev R b) = g (F.Ev R b)) : f = g := by
  classical
  refine LinearMap.pi_ext' fun l => LinearMap.ext_ring ?_
  rcases l with i | b
  · simpa [Hv_single] using h1 i
  · simpa [Ev_eq] using h2 b.1 b.2

/-- `ad (E a)` is a derivation. -/
theorem ad_br {a} (ha : F.IsRoot a) (u v : F.Ix → ℤ) :
    F.br ℤ (F.Ev ℤ a) (F.br ℤ u v) = F.br ℤ (F.br ℤ (F.Ev ℤ a) u) v + F.br ℤ u (F.br ℤ (F.Ev ℤ a) v) := by
  let D := F.br ℤ (F.Ev ℤ a)
  let P : (F.Ix → ℤ) →ₗ[ℤ] (F.Ix → ℤ) →ₗ[ℤ] (F.Ix → ℤ) := (F.br ℤ).compr₂ D
  let Q : (F.Ix → ℤ) →ₗ[ℤ] (F.Ix → ℤ) →ₗ[ℤ] (F.Ix → ℤ) := (F.br ℤ).comp D + (F.br ℤ).compl₂ D
  suffices h : P = Q from LinearMap.congr_fun (LinearMap.congr_fun h u) v
  refine hom_ext_basis (fun i => hom_ext_basis (fun j => ?_) fun c hc => ?_) fun b hb => hom_ext_basis (fun j => ?_) fun c hc => ?_
  · change F.br ℤ (F.Ev ℤ a) (F.br ℤ _ _) = F.br ℤ (F.br ℤ (F.Ev ℤ a) _) _ + F.br ℤ _ (F.br ℤ (F.Ev ℤ a) _)
    rw [br_H_H, br_E_H, br_E_H, map_zero, map_smul, map_smul, LinearMap.smul_apply, br_E_H, br_H_E, F.B_comm a (Pi.single i 1)]
    module
  · change F.br ℤ (F.Ev ℤ a) (F.br ℤ _ _) = F.br ℤ (F.br ℤ (F.Ev ℤ a) _) _ + F.br ℤ _ (F.br ℤ (F.Ev ℤ a) _)
    rw [br_H_E, br_E_H, map_smul, map_smul, LinearMap.smul_apply]
    by_cases h : F.B a c = -2
    · obtain rfl := eq_neg_of_B ha hc h
      rw [br_E_neg ha, map_neg, br_H_H, B_neg_right, F.B_comm a]; module
    · rw [br_E_E ha hc h, map_smul, br_H_E, B_add_right, F.B_comm a (Pi.single i 1)]; module
  · change F.br ℤ (F.Ev ℤ a) (F.br ℤ _ _) = F.br ℤ (F.br ℤ (F.Ev ℤ a) _) _ + F.br ℤ _ (F.br ℤ (F.Ev ℤ a) _)
    rw [br_E_H, br_E_H, map_smul, map_smul]
    by_cases h : F.B a b = -2
    · obtain rfl := eq_neg_of_B ha hb h
      have h2 : F.br ℤ (F.Ev ℤ (-a)) (F.Ev ℤ a) = F.Hv ℤ a := by
        have := br_E_neg hb; rwa [neg_neg, Hv_neg, neg_neg] at this
      rw [br_E_neg ha, h2, map_neg, LinearMap.neg_apply, br_H_H, B_neg_left]; module
    · have h' : F.br ℤ (F.Ev ℤ b) (F.Ev ℤ a) = -F.br ℤ (F.Ev ℤ a) (F.Ev ℤ b) := by
        rw [br_E_E ha hb h, br_E_E hb ha (by rwa [B_comm]), add_comm b a]
        by_cases h3 : F.IsRoot (a + b)
        · rw [eps_swap' ((isRoot_add_iff ha hb).1 h3)]; module
        · rw [Ev_of_not h3]; simp
      rw [h', br_E_E ha hb h, map_smul, LinearMap.smul_apply, br_E_H, B_add_left]; module
  · exact jacobi_E ha hb hc

variable (F R) in
/-- `(ad E_a)^2 / 2`. -/
def adTwo (a : F.Root) : (F.Ix → R) →ₗ[R] (F.Ix → R) where
  toFun v := v (.inr ⟨-a.1, a.2.neg⟩) • F.Ev R a.1
  map_add' u v := by simp [add_smul]
  map_smul' c v := by simp [mul_smul]

lemma adTwo_apply (a : F.Root) (v : F.Ix → R) : F.adTwo R a v = v (.inr ⟨-a.1, a.2.neg⟩) • F.Ev R a.1 := rfl

lemma adTwo_H (a : F.Root) (x) : F.adTwo R a (F.Hv R x) = 0 := by rw [adTwo_apply]; simp [Hv]

lemma adTwo_E (a : F.Root) {b} (h : b ≠ -a.1) : F.adTwo R a (F.Ev R b) = 0 := by
  rw [adTwo_apply]; simp [Ev, Ne.symm h]

lemma adTwo_E_neg (a : F.Root) : F.adTwo R a (F.Ev R (-a.1)) = F.Ev R a.1 := by
  rw [adTwo_apply]; simp [Ev]

lemma br_self (a : F.Root) : F.br ℤ (F.Ev ℤ a.1) (F.Ev ℤ a.1) = 0 := br_E_E_zero a.2 a.2 (by rw [a.2.B_self]; norm_num)

lemma ad_ad (a : F.Root) (v : F.Ix → ℤ) : F.br ℤ (F.Ev ℤ a.1) (F.br ℤ (F.Ev ℤ a.1) v) = (2 : ℤ) • F.adTwo ℤ a v := by
  let D := F.br ℤ (F.Ev ℤ a.1)
  suffices h : D.comp D = (2 : ℤ) • F.adTwo ℤ a from LinearMap.congr_fun h v
  refine hom_ext_basis (fun i => ?_) fun b hb => ?_
  · change F.br ℤ (F.Ev ℤ a.1) (F.br ℤ (F.Ev ℤ a.1) _) = (2 : ℤ) • F.adTwo ℤ a _
    rw [br_E_H, map_smul, br_self, adTwo_H, smul_zero, smul_zero]
  · change F.br ℤ (F.Ev ℤ a.1) (F.br ℤ (F.Ev ℤ a.1) _) = (2 : ℤ) • F.adTwo ℤ a _
    by_cases h : F.B a.1 b = -2
    · obtain rfl := eq_neg_of_B a.2 hb h
      rw [br_E_neg a.2, map_neg, br_E_H, a.2.B_self, adTwo_E_neg]; module
    · rw [adTwo_E a (fun h1 => h (by rw [h1, B_neg_right, a.2.B_self])), br_E_E a.2 hb h, map_smul, smul_zero]
      by_cases h2 : F.IsRoot (a.1 + b)
      · rw [br_E_E_zero a.2 h2, smul_zero]
        rw [B_add_right, a.2.B_self]; have := (isRoot_add_iff a.2 hb).1 h2; omega
      · rw [Ev_of_not h2, map_zero, smul_zero]

lemma ad_adTwo (a : F.Root) (v : F.Ix → ℤ) : F.br ℤ (F.Ev ℤ a.1) (F.adTwo ℤ a v) = 0 := by rw [adTwo_apply, map_smul, br_self, smul_zero]

lemma two_cancel {v w : F.Ix → ℤ} (h : (2 : ℤ) • v = (2 : ℤ) • w) : v = w := smul_right_injective _ two_ne_zero h

lemma adTwo_ad (a : F.Root) (v : F.Ix → ℤ) : F.adTwo ℤ a (F.br ℤ (F.Ev ℤ a.1) v) = 0 :=
  two_cancel (by rw [← ad_ad, ad_ad a v, map_smul, ad_adTwo])

lemma adTwo_adTwo (a : F.Root) (v : F.Ix → R) : F.adTwo R a (F.adTwo R a v) = 0 := by
  rw [adTwo_apply a v, map_smul, adTwo_E a, smul_zero]
  intro h
  have h1 := a.2.B_self
  have h2 := congrArg (F.B a.1) h
  rw [B_neg_right, h1] at h2; omega

lemma adTwo_br (a : F.Root) (u v : F.Ix → ℤ) : F.adTwo ℤ a (F.br ℤ u v) =
    F.br ℤ (F.adTwo ℤ a u) v + F.br ℤ (F.br ℤ (F.Ev ℤ a.1) u) (F.br ℤ (F.Ev ℤ a.1) v) + F.br ℤ u (F.adTwo ℤ a v) := by
  refine two_cancel ?_
  rw [← ad_ad, ad_br a.2 u v, map_add, ad_br a.2 _ v, ad_br a.2 u, ad_ad, ad_ad]
  simp only [map_smul, LinearMap.smul_apply]; module

lemma adTwo_ad_br (a : F.Root) (u v : F.Ix → ℤ) :
    F.br ℤ (F.adTwo ℤ a u) (F.br ℤ (F.Ev ℤ a.1) v) + F.br ℤ (F.br ℤ (F.Ev ℤ a.1) u) (F.adTwo ℤ a v) = 0 := by
  have h1 := congrArg (F.br ℤ (F.Ev ℤ a.1)) (adTwo_br a u v)
  rw [ad_adTwo, map_add, map_add, ad_br a.2 (F.adTwo ℤ a u) v, ad_br a.2 _ (F.br ℤ (F.Ev ℤ a.1) v), ad_br a.2 u (F.adTwo ℤ a v), ad_adTwo, ad_adTwo,
    ad_ad, ad_ad] at h1
  simp only [map_smul, LinearMap.smul_apply, map_zero, LinearMap.zero_apply] at h1
  refine smul_right_injective _ (show (3 : ℤ) ≠ 0 by norm_num) ?_
  change (3 : ℤ) • _ = (3 : ℤ) • _
  rw [smul_zero, h1]; module

lemma adTwo_adTwo_br (a : F.Root) (u v : F.Ix → ℤ) : F.br ℤ (F.adTwo ℤ a u) (F.adTwo ℤ a v) = 0 := by
  rw [adTwo_apply, adTwo_apply, map_smul, map_smul, LinearMap.smul_apply, br_self, smul_zero, smul_zero]

/-! ### Reduction to an arbitrary ring -/

/-- The base change of an integral vector. -/
def bc (R : Type*) [CommRing R] (v : F.Ix → ℤ) : F.Ix → R := fun l => (v l : R)

lemma bc_add (u v : F.Ix → ℤ) : bc R (u + v) = bc R u + bc R v := by funext l; simp [bc]
lemma bc_smul (m : ℤ) (v : F.Ix → ℤ) : bc R (m • v) = (m : R) • bc R v := by funext l; simp [bc]
lemma bc_zero : bc R (0 : F.Ix → ℤ) = 0 := by funext l; simp [bc]
lemma bc_neg (v : F.Ix → ℤ) : bc R (-v) = -bc R v := by funext l; simp [bc]
lemma bc_Ev (x) : bc R (F.Ev ℤ x) = F.Ev R x := cast_Ev x
lemma bc_Hv (x) : bc R (F.Hv ℤ x) = F.Hv R x := cast_Hv x
lemma bc_br (u v : F.Ix → ℤ) : bc R (F.br ℤ u v) = F.br R (bc R u) (bc R v) := cast_br u v
lemma bc_ad (a) (v : F.Ix → ℤ) : bc R (F.br ℤ (F.Ev ℤ a) v) = F.br R (F.Ev R a) (bc R v) := by rw [bc_br, bc_Ev]
lemma bc_adTwo (a : F.Root) (v : F.Ix → ℤ) : bc R (F.adTwo ℤ a v) = F.adTwo R a (bc R v) := by
  rw [adTwo_apply, adTwo_apply, bc_smul, bc_Ev]; rfl

/-- Two linear maps which agree on the reductions of integral vectors are equal. -/
lemma hom_ext_bc {M : Type*} [AddCommGroup M] [Module R M] {f g : (F.Ix → R) →ₗ[R] M} (h : ∀ v : F.Ix → ℤ, f (bc R v) = g (bc R v)) : f = g :=
  hom_ext_basis (fun i => by rw [← bc_Hv, h]) fun b _ => by rw [← bc_Ev, h]

variable (F R) in
/-- The root element `x_a(t) = 1 + t ad E_a + t^2 (ad E_a)^2 / 2`. -/
noncomputable def xMap (a : F.Root) (t : R) : (F.Ix → R) →ₗ[R] (F.Ix → R) :=
  LinearMap.id + t • F.br R (F.Ev R a.1) + t ^ 2 • F.adTwo R a

lemma xMap_apply (a : F.Root) (t : R) (v) : F.xMap R a t v = v + t • F.br R (F.Ev R a.1) v + t ^ 2 • F.adTwo R a v := rfl

/-- **`x_a(t)` is an automorphism.** -/
theorem xMap_br (a : F.Root) (t : R) (u v : F.Ix → R) : F.xMap R a t (F.br R u v) = F.br R (F.xMap R a t u) (F.xMap R a t v) := by
  let P : (F.Ix → R) →ₗ[R] (F.Ix → R) →ₗ[R] (F.Ix → R) := (F.br R).compr₂ (F.xMap R a t)
  let Q : (F.Ix → R) →ₗ[R] (F.Ix → R) →ₗ[R] (F.Ix → R) := (F.br R).compl₁₂ (F.xMap R a t) (F.xMap R a t)
  suffices h : P = Q from LinearMap.congr_fun (LinearMap.congr_fun h u) v
  refine hom_ext_bc fun u => hom_ext_bc fun v => ?_
  change F.xMap R a t (F.br R _ _) = F.br R (F.xMap R a t _) (F.xMap R a t _)
  have h1 := congrArg (bc R) (ad_br a.2 u v)
  have h2 := congrArg (bc R) (adTwo_br a u v)
  have h3 := congrArg (bc R) (adTwo_ad_br a u v)
  have h4 := congrArg (bc R) (adTwo_adTwo_br a u v)
  simp only [bc_add, bc_adTwo, bc_br, bc_zero, bc_Ev] at h1 h2 h3 h4
  simp only [xMap_apply, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply]
  rw [h1, h2, h4]
  linear_combination (norm := module) (-t ^ 3) • h3

lemma xMap_comp (a : F.Root) (s t : R) (v : F.Ix → R) : F.xMap R a s (F.xMap R a t v) = F.xMap R a (s + t) v := by
  suffices h : (F.xMap R a s).comp (F.xMap R a t) = F.xMap R a (s + t) from LinearMap.congr_fun h v
  refine hom_ext_bc fun v => ?_
  change F.xMap R a s (F.xMap R a t _) = _
  have h1 := congrArg (bc R) (ad_ad a v)
  have h2 := congrArg (bc R) (ad_adTwo a v)
  have h3 := congrArg (bc R) (adTwo_ad a v)
  have h4 := adTwo_adTwo a (bc R v)
  simp only [bc_ad, bc_adTwo, bc_zero, bc_smul] at h1 h2 h3
  simp only [xMap_apply, map_add, map_smul]
  rw [h1, h2, h3, h4]
  push_cast
  module

lemma xMap_zero (a : F.Root) : F.xMap R a 0 = LinearMap.id := by ext; simp [xMap]

end UnimodularForm
