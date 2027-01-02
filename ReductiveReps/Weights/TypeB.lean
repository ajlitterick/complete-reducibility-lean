/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.RootData.ClassicalRoots
import AlgGroups.RootData.DynkinType
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.GroupTheory.Perm.Sign

/-!
# Coordinates for root data of type `B_r`

Let `P` be a semisimple root datum with roots in `X` and coroots in `X →+ ℤ`, with a base of type `B_r`, `r = n + 1`. Then there are coordinates
`m : X →+ (Fin r → ℤ)` (`TypeB.coord`), the values of the coroots of the short roots `e_1, ..., e_r`. In these coordinates:

* `coord_injective`; `coord_parity`: `m x i ≡ m x j` modulo `2`;
* `exists_smul_coord`: the Weyl group acts by all signed permutations;
* `coord_root`: `m α = 2 v` for a root `α`, with `v ∈ PhiB r`, and `(v ⬝ v) ⟨x, α^∨⟩ = m x ⬝ v`.
-/

namespace RootPairing
namespace TypeB

open _root_.ClassicalRoots Matrix

variable {ι X W : Type*} [Finite ι] [AddCommGroup X] [Group W] [DistribMulAction W X] {P : RootPairing ι ℤ X (X →+ ℤ)} [P.IsReduced] {n : ℕ}

/-- The simple roots `α 0, ..., α n` form a base of type `B_{n + 1}`, no nonzero element of `X` is orthogonal to all coroots, and `W` contains the reflections. -/
structure IsTypeB (W : Type*) [Group W] [DistribMulAction W X] (P : RootPairing ι ℤ X (X →+ ℤ)) (b : P.Base) (α : Fin (n + 1) → ι) : Prop where
  pair : ∀ (x : X) (y : X →+ ℤ), P.toLinearMap x y = y x
  supp : ∀ i, i ∈ b.support ↔ i ∈ Set.range α
  cartan : ∀ i j, P.coroot (α j) (P.root (α i)) = CartanMatrix.B (n + 1) i j
  ss : ∀ x : X, (∀ i, P.coroot i x = 0) → x = 0
  refl : ∀ i, ∃ w : W, ∀ x, w • x = x - P.coroot i x • P.root i

/-- The coordinates: `m x i = 2 ∑_{i ≤ j < n} ⟨x, α_j^∨⟩ + ⟨x, α_n^∨⟩`. -/
def coord (P : RootPairing ι ℤ X (X →+ ℤ)) (α : Fin (n + 1) → ι) : X →+ (Fin (n + 1) → ℤ) where
  toFun x i := ∑ j, (if i ≤ j then (if j = Fin.last n then 1 else 2) else 0) * P.coroot (α j) x
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp [mul_add, Finset.sum_add_distrib]

omit [Finite ι] [P.IsReduced] in
theorem coord_apply (α : Fin (n + 1) → ι) (x : X) (i : Fin (n + 1)) :
    coord P α x i = ∑ j, (if i ≤ j then (if j = Fin.last n then 1 else 2) else 0) * P.coroot (α j) x := rfl

-- The two coordinate formulas keep the original finiteness and reducedness arguments.
theorem coord_last {ι X : Type*} [Finite ι] [AddCommGroup X]
    {P : RootPairing ι ℤ X (X →+ ℤ)} [P.IsReduced] {n : ℕ} (α : Fin (n + 1) → ι) (x : X) :
    coord P α x (Fin.last n) = P.coroot (α (Fin.last n)) x := by
  rw [coord_apply, Finset.sum_eq_single (Fin.last n)]
  · simp
  · intro j _ hj
    have : ¬ Fin.last n ≤ j := fun h => hj (le_antisymm (Fin.le_last j) h)
    simp [this]
  · simp

theorem coord_sub {ι X : Type*} [Finite ι] [AddCommGroup X]
    {P : RootPairing ι ℤ X (X →+ ℤ)} [P.IsReduced] {n : ℕ} (α : Fin (n + 1) → ι) (x : X) (j : Fin n) :
    coord P α x j.castSucc - coord P α x j.succ = 2 * P.coroot (α j.castSucc) x := by
  rw [coord_apply, coord_apply, ← Finset.sum_sub_distrib, Finset.sum_eq_single j.castSucc]
  · have h1 : ¬ j.succ ≤ j.castSucc := by simp [Fin.le_def]
    have h2 : j.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last j).ne
    simp [h1, h2]
  · intro i _ hi
    have h1 : j.castSucc ≤ i ↔ j.succ ≤ i := by
      have : (i : ℕ) ≠ j := fun h => hi (Fin.ext h)
      simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega
    simp only [h1, sub_self]
  · simp

theorem eq_of_diffs {v w : Fin (n + 1) → ℤ} (h1 : v (Fin.last n) = w (Fin.last n)) (h2 : ∀ j : Fin n, v j.castSucc - v j.succ = w j.castSucc - w j.succ) : v = w := by
  funext i
  induction i using Fin.reverseInduction with
  | last => exact h1
  | cast j ih => have := h2 j; omega

/-- The model of the simple roots. -/
def sB (n : ℕ) (i : Fin (n + 1)) : Fin (n + 1) → ℤ := simpleB (n + 1) i

theorem sB_last : sB n (Fin.last n) = eps (Fin.last n) := by
  funext i
  simp [sB, simpleB, epsN, eps, Pi.single_apply, Fin.ext_iff]

theorem sB_castSucc (j : Fin n) : sB n j.castSucc = eps j.castSucc - eps j.succ := by
  funext i
  have : (j : ℕ) + 1 < n + 1 := by omega
  simp [sB, simpleB, epsN, eps, Pi.single_apply, Fin.ext_iff, this]

variable {b : P.Base} {α : Fin (n + 1) → ι} (h : IsTypeB W P b α)
include h

theorem coord_simple (i : Fin (n + 1)) : coord P α (P.root (α i)) = (2 : ℤ) • sB n i := by
  refine eq_of_diffs ?_ fun j => ?_
  · rw [coord_last, h.cartan]
    have := i.2
    induction i using Fin.lastCases with
    | last => rw [sB_last]; simp [CartanMatrix.B, eps]
    | cast i =>
      have := i.2
      rw [sB_castSucc]
      simp only [CartanMatrix.B, Matrix.of_apply, Pi.smul_apply, Pi.sub_apply, eps, Pi.single_apply, Fin.ext_iff, Fin.val_last, Fin.val_castSucc, Fin.val_succ,
        smul_eq_mul]
      split_ifs <;> omega
  · rw [coord_sub, h.cartan]
    simp only [CartanMatrix.B, Matrix.of_apply, Pi.smul_apply, sB, simpleB, Fin.ext_iff, Fin.val_castSucc, smul_eq_mul]
    have := i.2
    have := j.2
    split_ifs <;> simp_all [Pi.sub_apply, epsN] <;> (try split_ifs) <;> omega

omit [Finite ι] [P.IsReduced] in
theorem coroot_eq_zero (x : X) (hx : ∀ j, P.coroot (α j) x = 0) : x = 0 := by
  refine h.ss x fun i => ?_
  suffices h' : ∀ z ∈ Submodule.span ℤ (P.coroot '' b.support), z x = 0 from h' _ (b.coroot_mem_span_int i)
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨j, hj, rfl⟩ := hz
    obtain ⟨j, rfl⟩ := (h.supp j).1 hj
    exact hx j
  | zero => rfl
  | add a c _ _ ha hc => rw [AddMonoidHom.add_apply, ha, hc, add_zero]
  | smul n a _ ha => rw [AddMonoidHom.smul_apply, ha, smul_zero]

theorem coord_injective : Function.Injective (coord P α) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine coroot_eq_zero h x fun j => ?_
  induction j using Fin.lastCases with
  | last => rw [← coord_last, hx]; rfl
  | cast j =>
    have h1 := coord_sub (P := P) α x j
    rw [hx] at h1
    simp only [Pi.zero_apply] at h1
    omega

omit h in
theorem coord_parity (x : X) (i j : Fin (n + 1)) : (2 : ℤ) ∣ coord P α x i - coord P α x j := by
  have key : ∀ i, (2 : ℤ) ∣ coord P α x i - coord P α x (Fin.last n) := fun i => by
    induction i using Fin.reverseInduction with
    | last => simp
    | cast j ih =>
      have h1 := coord_sub (P := P) α x j
      have h2 : coord P α x j.castSucc - coord P α x (Fin.last n) = 2 * P.coroot (α j.castSucc) x + (coord P α x j.succ - coord P α x (Fin.last n)) := by
        rw [← h1]; ring
      rw [h2]; exact dvd_add (dvd_mul_right _ _) ih
  have := dvd_sub (key i) (key j)
  rwa [sub_sub_sub_cancel_right] at this

/-! ### The Weyl group -/

/-- The simple reflections in coordinates. -/
theorem coord_refl_last (x : X) : coord P α (x - P.coroot (α (Fin.last n)) x • P.root (α (Fin.last n))) =
    sp (fun i => if i = Fin.last n then -1 else 1) 1 (coord P α x) := by
  rw [map_sub, map_zsmul, coord_simple h, sB_last, ← coord_last]
  funext i
  by_cases hi : i = Fin.last n
  · subst hi; simp [sp, eps]; ring
  · simp [sp, eps, hi]

theorem coord_refl_castSucc (x : X) (j : Fin n) : coord P α (x - P.coroot (α j.castSucc) x • P.root (α j.castSucc)) =
    sp (fun _ => 1) (Equiv.swap j.castSucc j.succ) (coord P α x) := by
  rw [map_sub, map_zsmul, coord_simple h, sB_castSucc]
  have h1 := coord_sub (P := P) α x j
  have hne : j.castSucc ≠ j.succ := (Fin.castSucc_lt_succ).ne
  funext i
  by_cases hi : i = j.castSucc
  · subst hi; simp [sp, eps, hne]; linarith
  · by_cases hi' : i = j.succ
    · subst hi'; simp [sp, eps, hne.symm]; linarith
    · simp [sp, eps, hi, hi', Equiv.swap_apply_of_ne_of_ne hi hi']

omit h in
theorem sp_sp (c c' : Fin n → ℤ) (σ σ' : Equiv.Perm (Fin n)) (x : Fin n → ℤ) : sp c σ (sp c' σ' x) = sp (fun i => c i * c' (σ i)) (σ' * σ) x := by
  funext i; simp [sp, mul_assoc]

theorem exists_smul_perm (σ : Equiv.Perm (Fin (n + 1))) : ∃ w : W, ∀ x, coord P α (w • x) = sp (fun _ => 1) σ (coord P α x) := by
  have h1 : σ ∈ Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
  induction h1 using Submonoid.closure_induction with
  | mem σ hσ =>
    obtain ⟨j, rfl⟩ := hσ
    obtain ⟨w, hw⟩ := h.refl (α j.castSucc)
    exact ⟨w, fun x => by rw [hw, coord_refl_castSucc h]⟩
  | one => exact ⟨1, fun x => by rw [one_smul]; funext i; simp [sp]⟩
  | mul σ τ _ _ hσ hτ =>
    obtain ⟨w, hw⟩ := hσ
    obtain ⟨w', hw'⟩ := hτ
    exact ⟨w' * w, fun x => by rw [mul_smul, hw', hw, sp_sp]; simp⟩

theorem exists_smul_flip (i : Fin (n + 1)) : ∃ w : W, ∀ x, coord P α (w • x) = sp (fun j => if j = i then -1 else 1) 1 (coord P α x) := by
  obtain ⟨w, hw⟩ := h.refl (α (Fin.last n))
  obtain ⟨u, hu⟩ := exists_smul_perm h (Equiv.swap i (Fin.last n))
  refine ⟨u * w * u, fun x => ?_⟩
  rw [mul_smul, mul_smul, hu, hw, coord_refl_last h, hu, sp_sp, sp_sp]
  congr 1
  · funext j
    have : Equiv.swap i (Fin.last n) j = Fin.last n ↔ j = i := by
      rw [← Equiv.eq_symm_apply, Equiv.symm_swap, Equiv.swap_apply_right]
    simp [this]
  · simp

/-- The Weyl group acts by all signed permutations. -/
theorem exists_smul_coord {c : Fin (n + 1) → ℤ} (hc : ∀ i, IsSign (c i)) (σ : Equiv.Perm (Fin (n + 1))) :
    ∃ w : W, ∀ x, coord P α (w • x) = sp c σ (coord P α x) := by
  classical
  have key : ∀ S : Finset (Fin (n + 1)), ∃ w : W, ∀ x, coord P α (w • x) = sp (fun j => if j ∈ S then -1 else 1) 1 (coord P α x) := fun S => by
    induction S using Finset.induction_on with
    | empty => exact ⟨1, fun x => by rw [one_smul]; funext i; simp [sp]⟩
    | insert i S hi ih =>
      obtain ⟨w, hw⟩ := ih
      obtain ⟨u, hu⟩ := exists_smul_flip h i
      refine ⟨u * w, fun x => ?_⟩
      rw [mul_smul, hu, hw, sp_sp]
      congr 1
      funext j
      by_cases hj : j = i
      · subst hj; simp [hi]
      · by_cases hjs : j ∈ S <;> simp [hj, hjs]
  obtain ⟨w, hw⟩ := key (Finset.univ.filter fun i => c i = -1)
  obtain ⟨u, hu⟩ := exists_smul_perm h σ
  refine ⟨w * u, fun x => ?_⟩
  rw [mul_smul, hw, hu, sp_sp]
  congr 1
  funext j
  rcases hc j with h1 | h1 <;> simp [h1]

omit h in
theorem sp_dot_sp {c : Fin n → ℤ} (hc : ∀ i, IsSign (c i)) (σ : Equiv.Perm (Fin n)) (x y : Fin n → ℤ) : sp c σ x ⬝ᵥ sp c σ y = x ⬝ᵥ y := by
  rw [dotProduct, dotProduct, ← Equiv.sum_comp σ fun i => x i * y i]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := sq_of_isSign (hc i)
  simp only [sp]
  linear_combination (x (σ i) * y (σ i)) * this

omit h in
theorem dot_eps_sub (x : Fin n → ℤ) (i j : Fin n) : x ⬝ᵥ (eps i - eps j) = x i - x j := by rw [dotProduct_sub, dot_eps, dot_eps]

theorem coord_root (i : ι) : ∃ v ∈ PhiB (n + 1), coord P α (P.root i) = (2 : ℤ) • v ∧ ∀ x, (v ⬝ᵥ v) * P.coroot i x = coord P α x ⬝ᵥ v := by
  refine b.induction_reflect i (p := fun i => ∃ v ∈ PhiB (n + 1), coord P α (P.root i) = (2 : ℤ) • v ∧
    ∀ x, (v ⬝ᵥ v) * P.coroot i x = coord P α x ⬝ᵥ v) (fun i => ?_) (fun i hi => ?_) (fun i j => ?_)
  · rintro ⟨v, hv, h1, h2⟩
    refine ⟨-v, ?_, ?_, fun x => ?_⟩
    · have h3 := sp_long (n := n + 1) (c := fun _ => -1) (fun _ => .inr rfl) 1 (v := v)
      have h4 := sp_short (n := n + 1) (c := fun _ => -1) (fun _ => .inr rfl) 1 (v := v)
      have h5 : sp (fun _ => -1) 1 v = -v := by funext i; simp [sp]
      rw [h5] at h3 h4
      rw [mem_PhiB] at hv ⊢
      exact hv.imp h3 h4
    · rw [root_reflectionPerm, reflection_apply_self, map_neg, h1, smul_neg]
    · rw [coroot_reflectionPerm, coreflection_apply_self, AddMonoidHom.neg_apply, neg_dotProduct_neg, dotProduct_neg, ← h2]; ring
  · obtain ⟨j, rfl⟩ := (h.supp i).1 hi
    refine ⟨sB n j, ?_, coord_simple h j, fun x => ?_⟩
    · rw [mem_PhiB]
      induction j using Fin.lastCases with
      | last => rw [sB_last]; exact .inr ⟨_, 1, .inl rfl, by rw [one_smul]⟩
      | cast j => rw [sB_castSucc]; exact .inl ⟨_, _, (Fin.castSucc_lt_succ).ne, 1, -1, .inl rfl, .inr rfl, by rw [one_smul, neg_one_smul, sub_eq_add_neg]⟩
    · induction j using Fin.lastCases with
      | last => rw [sB_last, dot_eps, dot_eps, coord_last]; simp [eps]
      | cast j =>
        have hne : j.castSucc ≠ j.succ := (Fin.castSucc_lt_succ).ne
        rw [sB_castSucc, dot_eps_sub, dot_eps_sub, coord_sub]
        simp [eps, hne, hne.symm]
  · rintro ⟨v, hv, h1, h2⟩ hj
    -- the simple reflection is a signed permutation
    obtain ⟨c, σ, hc, hσ⟩ : ∃ (c : Fin (n + 1) → ℤ) (σ : Equiv.Perm (Fin (n + 1))), (∀ i, IsSign (c i)) ∧
        ∀ x, coord P α (x - P.coroot j x • P.root j) = sp c σ (coord P α x) := by
      obtain ⟨j, rfl⟩ := (h.supp j).1 hj
      induction j using Fin.lastCases with
      | last => exact ⟨_, _, fun i => by split_ifs <;> simp [IsSign], coord_refl_last h⟩
      | cast j => exact ⟨_, _, fun i => .inl rfl, fun x => coord_refl_castSucc h x j⟩
    have hr : ∀ x, P.reflection j x = x - P.coroot j x • P.root j := fun x => by rw [reflection_apply]; congr 2; exact h.pair _ _
    refine ⟨sp c σ v, ?_, ?_, fun x => ?_⟩
    · rw [mem_PhiB] at hv ⊢
      exact hv.imp (sp_long hc σ) (sp_short hc σ)
    · rw [root_reflectionPerm, hr, hσ, h1, sp_smul]
    · have h3 : P.coroot (P.reflectionPerm j i) x = P.coroot i (P.reflection j x) := by
        rw [coroot_reflectionPerm, ← h.pair, ← h.pair, coreflection_apply, reflection_apply, map_sub, map_sub, map_smul, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]
        simp only [smul_eq_mul]
        change _ - P.toLinearMap (P.root j) (P.coroot i) * _ = _ - P.toLinearMap x (P.coroot j) * _
        ring
      have h4 := sp_dot_sp hc σ (coord P α (P.reflection j x)) v
      have h5 : sp c σ (coord P α (P.reflection j x)) = coord P α x := by
        rw [← hσ, ← hr, reflection_same]
      rw [h3, sp_dot_sp hc, h2, ← h4, h5]

/-- Every element of `PhiB r` comes from a root. -/
theorem exists_root_of_flip_perm {c : Fin (n + 1) → ℤ} (hc : ∀ i, IsSign (c i)) (σ : Equiv.Perm (Fin (n + 1))) (hW : ∀ (w : W) i, ∃ j, w • P.root i = P.root j)
    (i : Fin (n + 1)) : ∃ j, coord P α (P.root j) = (2 : ℤ) • sp c σ (sB n i) := by
  obtain ⟨w, hw⟩ := exists_smul_coord h hc σ
  obtain ⟨j, hj⟩ := hW w (α i)
  exact ⟨j, by rw [← hj, hw, coord_simple h, sp_smul]⟩

end TypeB
end RootPairing
