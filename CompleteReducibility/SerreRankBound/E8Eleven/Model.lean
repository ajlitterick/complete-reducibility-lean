/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.Bracket.E8
import CompleteReducibility.SerreRankBound.Char.Lists

/-!
# Representations of `SL₂` with a basis of vectors of coefficients

Let `σ` be a rational representation of `SL₂` with a basis of weight vectors which are labelled by the roots of type `E₈`, and by the zero vector. Here a root is the vector of its coefficients.

* `Model`: the weights of the vectors in the set `U` are `q` times the values at `X`, and the steps of weight `2 q` which begin or end in `U` satisfy the relation `R`.
* `Model.tr`, `Model.up`, `Model.down`, `Model.eig`: the trace, strings, and several strings, on a subset of `U` which is closed under `R`.
* `Model.sym`, `Model.sum`: the values on an invariant set are symmetric, and their sum is zero.
-/

open CategoryTheory AlgebraicGeometry WithConv SL2Poly SL2Restricted SL2Restricted.IsRestricted SL2Ext Module.End
open scoped TensorProduct

universe u

set_option linter.unusedSectionVars false

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1
namespace Eleven

/-- The roots of type `E₈`. -/
abbrev Z8 : List (List ℤ) := signed posE8

theorem nodup_Z8 : Z8.Nodup := full_E8.nodup

theorem zer_not_mem : zer 8 ∉ Z8 := by decide +kernel

theorem val_zer (X : Fin 8 → ℤ) : val X (zer 8) = 0 := Finset.sum_eq_zero fun s _ => by
  rw [show (zer 8).getD s 0 = 0 by revert s; decide, zero_mul]

variable {k : Type u} [Field k] [IsAlgClosed k] {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : Matrix.SpecialLinearGroup (Fin 2) k →* Module.End k (ι → k)} {w : ι → ℤ}

open LeviProjection in
/-- Weights are symmetric on an invariant set. -/
theorem card_symm (hd : Diag σ w) (S : Finset ι) (hS : ∀ g, ∀ t ∈ S, ∀ t', σ g (Pi.single t 1) t' ≠ 0 → t' ∈ S) (m : ℤ) :
    (S.filter fun t => w t = m).card ≤ (S.filter fun t => w t = -m).card := by
  have : Infinite k := IsAlgClosed.instInfinite
  let v : {t // t ∈ S.filter fun t => w t = m} → ({t // t ∈ S.filter fun t => w t = -m} → k) := fun t t' => σ (wy k) (Pi.single t.1 1) t'.1
  -- the entries of the Weyl element
  have hwt : ∀ t t', σ (wy k) (Pi.single t 1) t' ≠ 0 → w t' = -w t := fun t t' h => by
    by_contra hne
    obtain ⟨r, hr⟩ := exists_unit_zpow_ne k hne
    refine hr ?_
    have h1 : tor r * wy k = wy k * tor r⁻¹ := (tor_wy r)
    have h2 := congrFun (LinearMap.congr_fun (congrArg σ h1) (Pi.single t 1)) t'
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hd] at h2
    have h3 : σ (tor r⁻¹) (Pi.single t 1) = (((r⁻¹) ^ w t : kˣ) : k) • (Pi.single t 1 : ι → k) := funext fun x => by
      rw [hd, Pi.smul_apply, smul_eq_mul]
      by_cases hx : x = t
      · rw [hx]
      · rw [Pi.single_eq_of_ne hx, mul_zero, mul_zero]
    rw [h3, map_smul, Pi.smul_apply, smul_eq_mul] at h2
    have h4 := mul_right_cancel₀ h h2
    rw [inv_zpow, ← _root_.zpow_neg] at h4
    exact h4
  have hli : LinearIndependent k v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg t
    let z : ι → k := ∑ t, g t • Pi.single t.1 1
    have h1 : σ (wy k) z = 0 := by
      funext t'
      rw [show σ (wy k) z = ∑ t, g t • σ (wy k) (Pi.single t.1 1) by rw [map_sum]; exact Finset.sum_congr rfl fun t _ => map_smul _ _ _, Finset.sum_apply]
      by_cases ht' : t' ∈ S.filter fun t => w t = -m
      · have h2 := congrFun hg ⟨t', ht'⟩
        rwa [Finset.sum_apply] at h2
      · refine Finset.sum_eq_zero fun t _ => ?_
        rw [Pi.smul_apply, smul_eq_mul]
        by_contra h2
        have h3 := right_ne_zero_of_mul h2
        have h4 := Finset.mem_filter.1 t.2
        exact ht' (Finset.mem_filter.2 ⟨hS _ _ h4.1 _ h3, by rw [hwt _ _ h3, h4.2]⟩)
    have h2 : z = 0 := by
      have h3 := congrArg (σ (wy k)⁻¹) h1
      rwa [map_zero, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] at h3
    have h3 := congrFun h2 t.1
    simp only [z, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h3
    rwa [Finset.sum_eq_single t (fun t' _ hne => by rw [Pi.single_eq_of_ne fun h => hne (Subtype.ext h.symm), mul_zero]) (by simp), Pi.single_eq_same, mul_one] at h3
  have h := hli.fintype_card_le_finrank
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_coe] at h

variable {p : ℕ} [Fact p.Prime] [CharP k p]

/-- A representation with a basis of vectors of coefficients. -/
structure Model (σ : Matrix.SpecialLinearGroup (Fin 2) k →* Module.End k (ι → k)) (w : ι → ℤ) (V : ι → List ℤ) (q : ℕ) (X : Fin 8 → ℤ) (U : List ℤ → Prop) (R : List ℤ → List ℤ → Prop) : Prop where
  diag : Diag σ w
  poly : ∃ D, PolyLE D (fun t => σ (upper t)) ∧ PolyLE D fun t => σ (lower t)
  mem : ∀ t, V t ∈ Z8 ∨ V t = zer 8
  inj : ∀ t t', V t ∈ Z8 → V t = V t' → t = t'
  sur : ∀ l ∈ Z8, ∃ t, V t = l
  wt : ∀ t, U (V t) → w t = val X (V t) * q
  step : ∀ t t', ent σ t' t ≠ 0 → w t' = w t + 2 * q → (U (V t) ↔ U (V t')) ∧ (U (V t) → R (V t) (V t'))
  zero : ∀ t, V t = zer 8 → w t = 0

namespace Model
variable {V : ι → List ℤ} {i : ℕ} {X : Fin 8 → ℤ} {U : List ℤ → Prop} {R : List ℤ → List ℤ → Prop} (M : Model σ w V (p ^ i) X U R)

theorem sum_eq {σ : Matrix.SpecialLinearGroup (Fin 2) k →* Module.End k (ι → k)} {q : ℕ} (M : Model σ w V q X U R) (C : List ℤ → Prop) [DecidablePred C] (f : List ℤ → ℤ) (h0 : C (zer 8) → f (zer 8) = 0) :
    ((Z8.filter C).map f).sum = ∑ t with C (V t), f (V t) := by
  classical
  rw [← List.sum_toFinset _ (nodup_Z8.filter _), ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun t => C (V t)) (fun t => V t ∈ Z8)]
  rw [Finset.sum_eq_zero (s := (Finset.univ.filter fun t => C (V t)).filter fun t => ¬ V t ∈ Z8), add_zero]
  · refine (Finset.sum_bij (fun t _ => V t) (fun t ht => ?_) (fun t ht t' _ e => M.inj t t' (Finset.mem_filter.1 ht).2 e) (fun l hl => ?_) fun t _ => rfl).symm
    · obtain ⟨h5, h6⟩ := Finset.mem_filter.1 ht
      exact List.mem_toFinset.2 (List.mem_filter.2 ⟨h6, decide_eq_true (Finset.mem_filter.1 h5).2⟩)
    · obtain ⟨h5, h6⟩ := List.mem_filter.1 (List.mem_toFinset.1 hl)
      obtain ⟨t, rfl⟩ := M.sur l h5
      exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, of_decide_eq_true h6⟩, h5⟩, rfl⟩
  · intro t ht
    obtain ⟨h5, h6⟩ := Finset.mem_filter.1 ht
    have h7 := (M.mem t).resolve_left h6
    have h8 := (Finset.mem_filter.1 h5).2
    rw [h7] at h8 ⊢; exact h0 h8

theorem card_eq {σ : Matrix.SpecialLinearGroup (Fin 2) k →* Module.End k (ι → k)} {q : ℕ} (M : Model σ w V q X U R) (C : List ℤ → Prop) [DecidablePred C] (h0 : ¬ C (zer 8)) :
    (Z8.filter C).length = (Finset.univ.filter fun t => C (V t)).card := by
  have h5 := M.sum_eq C (fun _ => 1) fun h => absurd h h0
  rw [Finset.sum_const, nsmul_one, List.map_const', List.sum_replicate, nsmul_one] at h5
  exact_mod_cast h5

theorem num {σ : Matrix.SpecialLinearGroup (Fin 2) k →* Module.End k (ι → k)} {q : ℕ} (M : Model σ w V q X U R) (C : List ℤ → Prop) [DecidablePred C] (e : ℤ) (he : C (zer 8) → e ≠ 0) :
    (Z8.filter fun l => C l ∧ val X l = e).length = ((Finset.univ.filter fun t => C (V t)).filter fun t => val X (V t) = e).card := by
  rw [M.card_eq (fun l => C l ∧ val X l = e) fun ⟨h5, h6⟩ => he h5 (h6.symm.trans (val_zer X)), Finset.filter_filter]

/-- A set which is closed under steps. -/
def Clo (U : List ℤ → Prop) (R : List ℤ → List ℤ → Prop) (C : List ℤ → Prop) : Prop :=
  (∀ l, C l → U l) ∧ ∀ l l', (l ∈ Z8 ∨ l = zer 8) → (l' ∈ Z8 ∨ l' = zer 8) → R l l' → (C l ↔ C l')

section Closed
variable {C : List ℤ → Prop} [DecidablePred C] (hC : Clo U R C)
include M hC

theorem clo : (∀ t ∈ Finset.univ.filter (fun t => C (V t)), w t = val X (V t) * (p ^ i : ℕ)) ∧
    (∀ t ∈ Finset.univ.filter (fun t => C (V t)), ∀ y, ent σ y t ≠ 0 → w y = w t + 2 * (p ^ i : ℕ) → y ∈ Finset.univ.filter (fun t => C (V t))) ∧
    (∀ t ∈ Finset.univ.filter (fun t => C (V t)), ∀ y, ent σ t y ≠ 0 → w t = w y + 2 * (p ^ i : ℕ) → y ∈ Finset.univ.filter (fun t => C (V t))) := by
  refine ⟨fun t ht => M.wt t (hC.1 _ (Finset.mem_filter.1 ht).2), fun t ht y h5 h6 => ?_, fun t ht y h5 h6 => ?_⟩
  · have h7 := (Finset.mem_filter.1 ht).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hC.2 _ _ (M.mem t) (M.mem y) ((M.step _ _ h5 h6).2 (hC.1 _ h7))).1 h7⟩
  · have h7 := (Finset.mem_filter.1 ht).2
    have h8 := M.step _ _ h5 h6
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hC.2 _ _ (M.mem y) (M.mem t) (h8.2 (h8.1.2 (hC.1 _ h7)))).2 h7⟩

/-- The trace on a closed set. -/
theorem tr : (p : ℤ) ∣ ((Z8.filter C).map (val X)).sum := by
  obtain ⟨_, hx', hy'⟩ := M.poly
  obtain ⟨h5, h6, h7⟩ := M.clo hC
  rw [M.sum_eq C _ fun _ => val_zer X]
  exact dvd_sum_closed (p := p) (i := i) (a := fun t => val X (V t)) M.diag hx' hy' h5 h6 h7

/-- Strings upwards. -/
theorem up {m : ℤ} (hm : ¬ (p : ℤ) ∣ m) (hm2 : C (zer 8) → m ≠ 2) (hlt : (Z8.filter fun l => C l ∧ val X l = m - 2).length < (Z8.filter fun l => C l ∧ val X l = m).length) {n : ℕ} (hn : n + m % p ≤ p) :
    ∃ l, (l ∈ Z8 ∨ l = zer 8) ∧ C l ∧ val X l = m + 2 * n := by
  obtain ⟨_, hx', hy'⟩ := M.poly
  obtain ⟨h5, h6, h7⟩ := M.clo hC
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero _)
  obtain ⟨t, ht, ht'⟩ := exists_string_up (p := p) (i := i) (a := fun t => val X (V t)) M.diag hx' hy' h5 h6 h7 hm (by
    rw [← M.num C _ fun h => sub_ne_zero.2 (hm2 h), ← M.num C _ fun _ => hm0]; exact hlt) n hn
  exact ⟨V t, M.mem t, (Finset.mem_filter.1 ht).2, ht'⟩

/-- Strings downwards. -/
theorem down {m : ℤ} (hm : ¬ (p : ℤ) ∣ m) (hm2 : C (zer 8) → m ≠ 2) (hlt : (Z8.filter fun l => C l ∧ val X l = -(m - 2)).length < (Z8.filter fun l => C l ∧ val X l = -m).length) {n : ℕ} (hn : n + m % p ≤ p) :
    ∃ l, (l ∈ Z8 ∨ l = zer 8) ∧ C l ∧ val X l = -(m + 2 * n) := by
  obtain ⟨_, hx', hy'⟩ := M.poly
  obtain ⟨h5, h6, h7⟩ := M.clo hC
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero _)
  obtain ⟨t, ht, ht'⟩ := exists_string_down (p := p) (i := i) (a := fun t => val X (V t)) M.diag hx' hy' h5 h6 h7 hm (by
    rw [← M.num C _ fun h => neg_ne_zero.2 (sub_ne_zero.2 (hm2 h)), ← M.num C _ fun _ => neg_ne_zero.2 hm0]; exact hlt) n hn
  exact ⟨V t, M.mem t, (Finset.mem_filter.1 ht).2, ht'⟩

/-- Several strings downwards. -/
theorem eig (t : ℤ) (ks : List ℕ) (ht : C (zer 8) → 0 < t)
    (hks : ∀ k ∈ ks, 0 < k ∧ ¬ (p : ℤ) ∣ -t - 2 * k ∧ k + (-t - 2 * k) % p ≤ p ∧ (Z8.filter fun l => C l ∧ val X l = t + 2 * k + 2).length < (Z8.filter fun l => C l ∧ val X l = t + 2 * k).length)
    (hnd : (ks.map fun k : ℕ => (k * (-t - k - 1)) % (p : ℤ)).Nodup) : ks.length ≤ (Z8.filter fun l => C l ∧ val X l = t).length := by
  obtain ⟨_, hx', hy'⟩ := M.poly
  obtain ⟨h5, h6, h7⟩ := M.clo hC
  rw [M.num C _ fun h => (ht h).ne']
  refine length_le_of_strings_down (p := p) (i := i) (S := Finset.univ.filter fun t => C (V t)) (a := fun t => val X (V t)) M.diag hx' hy' h5 h6 h7 t ks (fun k hk => ?_) hnd
  obtain ⟨g5, g6, g7, g8⟩ := hks k hk
  refine ⟨g5, g6, g7, ?_⟩
  rw [← M.num C _ fun h => by have := ht h; omega, ← M.num C _ fun h => by have := ht h; omega]
  exact g8

end Closed

section Sym
variable {L : List ℤ → Prop} [DecidablePred L] [DecidablePred U] (hq : 0 < p ^ i) (hU : ∀ t, w t = 0 ∨ True → ((p ^ i : ℕ) : ℤ) ∣ w t → U (V t))
  (hL : ∀ g t t', σ g (Pi.single t 1) t' ≠ 0 → (L (V t) ↔ L (V t'))) (h0 : ¬ L (zer 8))
include M hq hU hL h0

/-- The values are symmetric. -/
theorem sym (v : ℤ) : (Z8.filter fun l => (U l ∧ L l) ∧ val X l = v).length = (Z8.filter fun l => (U l ∧ L l) ∧ val X l = -v).length := by
  have hq' : ((p ^ i : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have h1 : ∀ v : ℤ, ((Finset.univ.filter fun t => U (V t) ∧ L (V t)).filter fun t => val X (V t) = v) = (Finset.univ.filter fun t => L (V t)).filter fun t => w t = v * (p ^ i : ℕ) := fun v => by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h2, h3⟩, rfl⟩; exact ⟨h3, M.wt t h2⟩
    · rintro ⟨h2, h3⟩
      have h4 := hU t (.inr trivial) ⟨v, by rw [h3, mul_comm]⟩
      exact ⟨⟨h4, h2⟩, mul_right_cancel₀ hq' ((M.wt t h4).symm.trans h3)⟩
  have h2 : ∀ v : ℤ, ((Finset.univ.filter fun t => L (V t)).filter fun t => w t = v * (p ^ i : ℕ)).card ≤ ((Finset.univ.filter fun t => L (V t)).filter fun t => w t = -v * (p ^ i : ℕ)).card := fun v => by
    rw [neg_mul]
    exact card_symm M.diag _ (fun g t ht t' h => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact (hL g t t' h).1 ht) _
  rw [M.num (fun l => U l ∧ L l) v fun h => absurd h.2 h0, M.num (fun l => U l ∧ L l) (-v) fun h => absurd h.2 h0, h1, h1]
  refine le_antisymm (h2 v) ?_
  have := h2 (-v)
  rwa [neg_neg] at this

end Sym

/-- A symmetric list has the sum zero. -/
theorem sum_of_sym {S : List ℤ} (h : ∀ v, S.count v = S.count (-v)) : S.sum = 0 := by
  have h1 : S.Perm (S.map Neg.neg) := by
    rw [List.perm_iff_count]
    intro v
    rw [h v, ← List.count_map_of_injective S Neg.neg neg_injective (-v), neg_neg]
  have h2 := h1.sum_eq
  rw [show (S.map Neg.neg).sum = -S.sum from (List.sum_neg S).symm] at h2
  omega

theorem sum_zero {X : Fin 8 → ℤ} {L : List ℤ → Prop} [DecidablePred L] (h : ∀ v, (Z8.filter fun l => L l ∧ val X l = v).length = (Z8.filter fun l => L l ∧ val X l = -v).length) :
    ((Z8.filter L).map (val X)).sum = 0 := by
  refine sum_of_sym fun v => ?_
  have h1 : ∀ v, ((Z8.filter L).map (val X)).count v = (Z8.filter fun l => L l ∧ val X l = v).length := fun v => by
    rw [List.count, List.countP_map, List.countP_eq_length_filter, List.filter_filter]
    congr 1
    refine List.filter_congr fun l _ => ?_
    by_cases h1 : val X l = v <;> by_cases h2 : L l <;> simp [h1, h2]
  rw [h1, h1, h]

end Model

end Eleven
end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
