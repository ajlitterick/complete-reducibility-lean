/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Int.Interval

/-!
# Even positive definite unimodular lattices with a base of roots

* `UnimodularForm r`: an integral bilinear form `β` on `ℤ^r` with `β(e_i, e_i) = 1`, positive definite, such that the symmetric form
  `B(x, y) = β(x, y) + β(y, x)` is unimodular, `B(e_i, e_j) ≤ 0` for `i ≠ j`, and the graph of the `e_i` is connected. (The only example with `r > 0` is
  the root lattice of type `E₈`.)
* `UnimodularForm.IsRoot`: the vectors with `β(x, x) = 1`, i.e. `B(x, x) = 2`. There are finitely many (`UnimodularForm.finite_root`), and
  `x + y` is a root for roots `x`, `y` if and only if `B(x, y) = -1`.
* `UnimodularForm.root_nonneg_or_nonpos`: the coordinates of a root have the same sign, so the `e_i` are a base.
* `UnimodularForm.eps`: the sign `(-1)^β(x, y)`, which is bilinear with `eps x y * eps y x = (-1)^B(x, y)`.
-/

open scoped Matrix

/-- A positive definite integral form with a connected base of vectors of norm `2`, unimodular after symmetrisation. -/
structure UnimodularForm (r : ℕ) where
  /-- The matrix of `β`. -/
  E : Matrix (Fin r) (Fin r) ℤ
  /-- The inverse of the matrix of `B`. -/
  D : Matrix (Fin r) (Fin r) ℤ
  diag : ∀ i, E i i = 1
  pos : ∀ x : Fin r → ℤ, x ≠ 0 → 0 < x ⬝ᵥ (E *ᵥ x)
  le_zero : ∀ i j, i ≠ j → E i j + E j i ≤ 0
  mul_inv : (E + Eᵀ) * D = 1
  conn : ∀ s : Finset (Fin r), s.Nonempty → (∀ i ∈ s, ∀ j, E i j + E j i ≠ 0 → j ∈ s) → s = Finset.univ
  exists_adj : ∀ i, ∃ j, E i j + E j i = -1

namespace UnimodularForm

variable {r : ℕ} (F : UnimodularForm r)

/-- The bilinear form `β`. -/
def β (x y : Fin r → ℤ) : ℤ := x ⬝ᵥ (F.E *ᵥ y)

/-- The symmetric form `B`. -/
def B (x y : Fin r → ℤ) : ℤ := F.β x y + F.β y x

@[simp] lemma β_add_left (x y z) : F.β (x + y) z = F.β x z + F.β y z := by simp [β, add_dotProduct]
@[simp] lemma β_add_right (x y z) : F.β x (y + z) = F.β x y + F.β x z := by simp [β, Matrix.mulVec_add, dotProduct_add]
@[simp] lemma β_neg_left (x z) : F.β (-x) z = -F.β x z := by simp [β]
@[simp] lemma β_neg_right (x z) : F.β x (-z) = -F.β x z := by simp [β, Matrix.mulVec_neg]
@[simp] lemma β_sub_left (x y z) : F.β (x - y) z = F.β x z - F.β y z := by simp [β, sub_dotProduct]
@[simp] lemma β_sub_right (x y z) : F.β x (y - z) = F.β x y - F.β x z := by simp [β, Matrix.mulVec_sub, dotProduct_sub]
@[simp] lemma β_smul_left (m : ℤ) (x z) : F.β (m • x) z = m * F.β x z := by rw [β, smul_dotProduct]; rfl
@[simp] lemma β_smul_right (m : ℤ) (x z) : F.β x (m • z) = m * F.β x z := by rw [β, Matrix.mulVec_smul, dotProduct_smul]; rfl
@[simp] lemma β_zero_left (x) : F.β 0 x = 0 := by simp [β]
@[simp] lemma β_zero_right (x) : F.β x 0 = 0 := by simp [β]

lemma β_single (i j : Fin r) : F.β (Pi.single i 1) (Pi.single j 1) = F.E i j := by simp [β]

lemma B_comm (x y) : F.B x y = F.B y x := add_comm _ _
@[simp] lemma B_add_left (x y z) : F.B (x + y) z = F.B x z + F.B y z := by simp [B]; ring
@[simp] lemma B_add_right (x y z) : F.B x (y + z) = F.B x y + F.B x z := by simp [B]; ring
@[simp] lemma B_neg_left (x z) : F.B (-x) z = -F.B x z := by simp [B]; ring
@[simp] lemma B_neg_right (x z) : F.B x (-z) = -F.B x z := by simp [B]; ring
@[simp] lemma B_sub_left (x y z) : F.B (x - y) z = F.B x z - F.B y z := by simp [B]; ring
@[simp] lemma B_sub_right (x y z) : F.B x (y - z) = F.B x y - F.B x z := by simp [B]; ring
@[simp] lemma B_smul_left (m : ℤ) (x z) : F.B (m • x) z = m * F.B x z := by rw [B, B, β_smul_left, β_smul_right]; ring
@[simp] lemma B_smul_right (m : ℤ) (x z) : F.B x (m • z) = m * F.B x z := by rw [B, B, β_smul_left, β_smul_right]; ring
@[simp] lemma B_zero_left (x) : F.B 0 x = 0 := by simp [B]
@[simp] lemma B_zero_right (x) : F.B x 0 = 0 := by simp [B]

/-- The matrix of `B`. -/
def C : Matrix (Fin r) (Fin r) ℤ := F.E + F.Eᵀ

lemma B_eq (x y : Fin r → ℤ) : F.B x y = x ⬝ᵥ (F.C *ᵥ y) := by
  rw [B, β, β, C, Matrix.add_mulVec, dotProduct_add, Matrix.mulVec_transpose, dotProduct_comm x (y ᵥ* F.E), ← Matrix.dotProduct_mulVec]

lemma C_transpose : F.Cᵀ = F.C := by simp [C, add_comm]

lemma D_mul_C : F.D * F.C = 1 := mul_eq_one_comm.1 F.mul_inv

lemma B_single (x : Fin r → ℤ) (i : Fin r) : F.B (Pi.single i 1) x = (F.C *ᵥ x) i := by rw [B_eq]; simp

lemma β_nonneg (x : Fin r → ℤ) : 0 ≤ F.β x x := by
  by_cases h : x = 0
  · simp [h]
  · exact (F.pos x h).le

lemma eq_zero_of_β {x : Fin r → ℤ} (h : F.β x x ≤ 0) : x = 0 := by
  by_contra hx
  exact absurd (F.pos x hx) (not_lt.2 h)

/-- The roots: the vectors with `B(x, x) = 2`. -/
def IsRoot (x : Fin r → ℤ) : Prop := F.β x x = 1

instance (x) : Decidable (F.IsRoot x) := inferInstanceAs (Decidable (_ = _))

variable {F}

lemma IsRoot.neg {x} (h : F.IsRoot x) : F.IsRoot (-x) := by simpa [IsRoot] using h
lemma IsRoot.B_self {x} (h : F.IsRoot x) : F.B x x = 2 := by unfold B; rw [show F.β x x = 1 from h]; rfl
lemma IsRoot.ne_zero {x} (h : F.IsRoot x) : x ≠ 0 := by rintro rfl; simp [IsRoot] at h

lemma β_add_self (x y : Fin r → ℤ) : F.β (x + y) (x + y) = F.β x x + F.β y y + F.B x y := by simp [B]; ring
lemma β_sub_self (x y : Fin r → ℤ) : F.β (x - y) (x - y) = F.β x x + F.β y y - F.B x y := by simp [B]; ring

variable {x y : Fin r → ℤ}

lemma B_le_two (hx : F.IsRoot x) (hy : F.IsRoot y) : F.B x y ≤ 2 := by
  have := F.β_nonneg (x - y); rw [β_sub_self, hx, hy] at this; omega
lemma neg_two_le_B (hx : F.IsRoot x) (hy : F.IsRoot y) : -2 ≤ F.B x y := by
  have := F.β_nonneg (x + y); rw [β_add_self, hx, hy] at this; omega
lemma eq_neg_of_B (hx : F.IsRoot x) (hy : F.IsRoot y) (h : F.B x y = -2) : y = -x := by
  have := F.eq_zero_of_β (x := x + y) (by rw [β_add_self, hx, hy, h]; rfl)
  exact (neg_eq_of_add_eq_zero_right this).symm
lemma eq_of_B (hx : F.IsRoot x) (hy : F.IsRoot y) (h : F.B x y = 2) : y = x := by
  have := F.eq_zero_of_β (x := x - y) (by rw [β_sub_self, hx, hy, h]; rfl)
  exact (sub_eq_zero.1 this).symm
lemma isRoot_add_iff (hx : F.IsRoot x) (hy : F.IsRoot y) : F.IsRoot (x + y) ↔ F.B x y = -1 := by
  unfold IsRoot; rw [β_add_self, hx, hy]; omega
lemma isRoot_sub_iff (hx : F.IsRoot x) (hy : F.IsRoot y) : F.IsRoot (x - y) ↔ F.B x y = 1 := by
  unfold IsRoot; rw [β_sub_self, hx, hy]; omega

/-- Reflections preserve the roots. -/
lemma isRoot_reflect (hx : F.IsRoot x) (hy : F.IsRoot y) : F.IsRoot (x - F.B x y • y) := by
  have h : F.β x y + F.β y x = F.B x y := rfl
  simp only [IsRoot, β_sub_left, β_sub_right, β_smul_left, β_smul_right] at *
  rw [hx, hy]; linear_combination (-F.B x y) * h

lemma isRoot_single (i : Fin r) : F.IsRoot (Pi.single i 1) := by rw [IsRoot, β_single, F.diag]

/-- `B` is non-degenerate, even modulo a prime. -/
lemma dvd_of_forall_B (m : ℤ) (h : ∀ i, m ∣ F.B (Pi.single i 1) x) : ∃ z : Fin r → ℤ, x = m • z := by
  choose u hu using h
  refine ⟨F.D *ᵥ u, ?_⟩
  have h1 : F.C *ᵥ x = m • u := by funext i; rw [← B_single, hu]; rfl
  rw [← Matrix.mulVec_smul, ← h1, Matrix.mulVec_mulVec, F.D_mul_C, Matrix.one_mulVec]

lemma cauchy (x y : Fin r → ℤ) : F.B x y ^ 2 ≤ 4 * F.β x x * F.β y y := by
  by_cases hy : y = 0
  · simp [hy]
  have hy' : 0 < F.β y y := F.pos y hy
  have h := F.β_nonneg ((2 * F.β y y) • x - F.B x y • y)
  have hB : F.β x y + F.β y x = F.B x y := rfl
  simp only [β_sub_left, β_sub_right, β_smul_left, β_smul_right] at h
  have h2 : 0 ≤ F.β y y * (4 * F.β x x * F.β y y - F.B x y ^ 2) := by
    refine h.trans (le_of_eq ?_); linear_combination (-2 * F.β y y * F.B x y) * hB
  linarith [nonneg_of_mul_nonneg_right h2 hy']

variable (F) in
/-- There are finitely many roots. -/
theorem finite_root : Finite {x : Fin r → ℤ // F.IsRoot x} := by
  let N : Fin r → ℤ := fun i => 4 * F.β (F.D *ᵥ Pi.single i 1) (F.D *ᵥ Pi.single i 1)
  have hf : (Set.pi Set.univ fun i => Set.Icc (-(N i)) (N i)).Finite := Set.Finite.pi fun i => Set.finite_Icc _ _
  refine Set.Finite.to_subtype (s := {x | F.IsRoot x}) (Set.Finite.subset hf fun x hx i _ => ?_)
  have h := cauchy (F := F) x (F.D *ᵥ Pi.single i 1)
  have h1 : F.B x (F.D *ᵥ Pi.single i 1) = x i := by
    rw [B_eq, Matrix.mulVec_mulVec, show F.C * F.D = 1 from F.mul_inv, Matrix.one_mulVec]; simp
  rw [h1, show F.β x x = 1 from hx] at h
  have h2 : x i ^ 2 ≤ N i := by simpa [N] using h
  constructor <;> nlinarith

/-- The coordinates of a root have the same sign. -/
theorem root_nonneg_or_nonpos (hx : F.IsRoot x) : (∀ i, 0 ≤ x i) ∨ ∀ i, x i ≤ 0 := by
  let p : Fin r → ℤ := fun i => max (x i) 0
  let m : Fin r → ℤ := fun i => max (-x i) 0
  have hpm : x = p - m := by funext i; simp only [p, m, Pi.sub_apply]; omega
  have hB : F.B p m ≤ 0 := by
    rw [B_eq]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      have : p i * m i = 0 := by
        rcases le_total (x i) 0 with h | h
        · simp [p, h]
        · simp [m, h]
      rw [show p i * (F.C i i * m i) = F.C i i * (p i * m i) by ring, this, mul_zero]
    · have h1 : F.C i j ≤ 0 := F.le_zero i j hij
      exact mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _) (mul_nonpos_of_nonpos_of_nonneg h1 (le_max_right _ _))
  have h1 : F.β x x = F.β p p + F.β m m - F.B p m := by rw [← β_sub_self, ← hpm]
  rw [show F.β x x = 1 from hx] at h1
  have hp := F.β_nonneg p
  have hm := F.β_nonneg m
  rcases (by omega : F.β p p ≤ 0 ∨ F.β m m ≤ 0) with h | h
  · right; intro i
    have := congrFun (F.eq_zero_of_β h) i
    simp only [p, Pi.zero_apply] at this; omega
  · left; intro i
    have := congrFun (F.eq_zero_of_β h) i
    simp only [m, Pi.zero_apply] at this; omega

/-- For every root `x` some root `y` has `B(x, y) = -1`. -/
theorem exists_B_eq_neg_one (hx : F.IsRoot x) : ∃ y, F.IsRoot y ∧ F.B x y = -1 := by
  obtain ⟨i, hi⟩ : ∃ i, F.B (Pi.single i 1) x ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨z, hz⟩ := dvd_of_forall_B (F := F) (x := x) 0 fun i => by rw [h i]
    exact hx.ne_zero (by simpa using hz)
  have h1 := B_le_two (isRoot_single (F := F) i) hx
  have h2 := neg_two_le_B (isRoot_single (F := F) i) hx
  obtain ⟨j, hj⟩ := F.exists_adj i
  have hj' : F.B (Pi.single i 1) (Pi.single j 1) = -1 := by rw [B, β_single, β_single, hj]
  rcases (by omega : F.B (Pi.single i 1) x = -2 ∨ F.B (Pi.single i 1) x = -1 ∨ F.B (Pi.single i 1) x = 1 ∨ F.B (Pi.single i 1) x = 2) with h | h | h | h
  · refine ⟨-Pi.single j 1, (isRoot_single j).neg, ?_⟩
    rw [eq_neg_of_B (isRoot_single i) hx h]; simpa using hj'
  · exact ⟨_, isRoot_single i, by rw [B_comm, h]⟩
  · exact ⟨_, (isRoot_single i).neg, by rw [B_comm, B_neg_left, h]⟩
  · refine ⟨Pi.single j 1, isRoot_single j, ?_⟩
    rw [eq_of_B (isRoot_single i) hx h]; exact hj'

/-- **Connectedness.** A set of roots which contains every root `y` with `B(x, y) = ±1` for one of its members `x` is empty or everything. -/
theorem mem_of_closed (R : Set (Fin r → ℤ)) (hR : ∀ x ∈ R, F.IsRoot x) (hcl : ∀ x ∈ R, ∀ y, F.IsRoot y → (F.B x y = -1 ∨ F.B x y = 1) → y ∈ R)
    (hne : R.Nonempty) (hy : F.IsRoot y) : y ∈ R := by
  classical
  have hneg : ∀ x ∈ R, -x ∈ R := by
    intro x hx
    obtain ⟨z, hz, hxz⟩ := exists_B_eq_neg_one (hR x hx)
    exact hcl z (hcl x hx z hz (Or.inl hxz)) _ (hR x hx).neg (Or.inr (by rw [B_neg_right, B_comm, hxz]; rfl))
  have hclB : ∀ x ∈ R, ∀ y, F.IsRoot y → F.B x y ≠ 0 → y ∈ R := by
    intro x hx y hy h
    have h1 := B_le_two (hR x hx) hy
    have h2 := neg_two_le_B (hR x hx) hy
    rcases (by omega : F.B x y = -2 ∨ F.B x y = -1 ∨ F.B x y = 1 ∨ F.B x y = 2) with h | h | h | h
    · rw [eq_neg_of_B (hR x hx) hy h]; exact hneg x hx
    · exact hcl x hx y hy (Or.inl h)
    · exact hcl x hx y hy (Or.inr h)
    · rw [eq_of_B (hR x hx) hy h]; exact hx
  have hex : ∀ x, F.IsRoot x → ∃ i, F.B x (Pi.single i 1) ≠ 0 := by
    intro x hx
    by_contra h
    push Not at h
    obtain ⟨z, hz⟩ := dvd_of_forall_B (F := F) (x := x) 0 fun i => by rw [B_comm, h i]
    exact hx.ne_zero (by simpa using hz)
  let s : Finset (Fin r) := Finset.univ.filter fun i => Pi.single i 1 ∈ R
  have hs : s = Finset.univ := by
    refine F.conn s ?_ fun i hi j hij => ?_
    · obtain ⟨x, hx⟩ := hne
      obtain ⟨i, hi⟩ := hex x (hR x hx)
      exact ⟨i, by simpa [s] using hclB x hx _ (isRoot_single i) hi⟩
    · simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hclB _ hi _ (isRoot_single j) (by rwa [B, β_single, β_single])
  obtain ⟨i, hi⟩ := hex y hy
  have h1 : i ∈ s := hs ▸ Finset.mem_univ i
  simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at h1
  exact hclB _ h1 y hy (by rwa [B_comm])

/-- Induction over the positive roots, by adding simple roots. -/
theorem root_induction {P : (Fin r → ℤ) → Prop} (h1 : ∀ i, P (Pi.single i 1))
    (h2 : ∀ a, F.IsRoot a → P a → ∀ i, F.B a (Pi.single i 1) = -1 → P (a + Pi.single i 1)) {a} (ha : F.IsRoot a) (hpos : ∀ i, 0 ≤ a i) : P a := by
  suffices h : ∀ m : ℕ, ∀ a, F.IsRoot a → (∀ i, 0 ≤ a i) → ∑ i, a i ≤ m → P a from h (∑ i, a i).toNat a ha hpos (Int.self_le_toNat _)
  intro m
  induction m with
  | zero =>
    intro a ha hpos hs
    refine absurd (funext fun i => ?_) ha.ne_zero
    exact le_antisymm ((Finset.single_le_sum (fun j _ => hpos j) (Finset.mem_univ i)).trans hs) (hpos i)
  | succ m ih =>
    intro a ha hpos hs
    have h3 : 0 < ∑ i, a i * F.B a (Pi.single i 1) := by
      have : ∑ i, a i * F.B a (Pi.single i 1) = F.B a a := by
        simp only [F.B_comm a (Pi.single _ 1), B_single]; rw [B_eq]; rfl
      rw [this, ha.B_self]; norm_num
    obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ : Fin r => (0 : ℤ)) (by simpa using h3)
    have hi1 : 0 < a i := lt_of_le_of_ne (hpos i) fun h => by rw [← h] at hi; simp at hi
    have hi2 : 0 < F.B a (Pi.single i 1) := pos_of_mul_pos_right hi hi1.le
    have hi3 := B_le_two ha (isRoot_single (F := F) i)
    rcases (by omega : F.B a (Pi.single i 1) = 1 ∨ F.B a (Pi.single i 1) = 2) with h | h
    · have hr := (isRoot_sub_iff ha (isRoot_single i)).2 h
      have h4 := h2 _ hr (ih _ hr (fun j => ?_) ?_) i (by rw [B_sub_left, h, (isRoot_single i).B_self]; norm_num)
      · rwa [sub_add_cancel] at h4
      · by_cases hj : j = i
        · subst hj; simp only [Pi.sub_apply, Pi.single_eq_same]; omega
        · simpa [Pi.single_eq_of_ne hj] using hpos j
      · simp only [Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_pi_single', Finset.mem_univ, ite_true]
        push_cast at hs; omega
    · rw [← eq_of_B ha (isRoot_single i) h]; exact h1 i

/-! ### The sign cocycle -/

variable (F) in
/-- The sign `(-1)^β(x, y)`. -/
def eps (x y : Fin r → ℤ) : ℤ := ((F.β x y).negOnePow : ℤˣ)

lemma eps_add_left (x y z) : F.eps (x + y) z = F.eps x z * F.eps y z := by simp [eps, Int.negOnePow_add]
lemma eps_add_right (x y z) : F.eps x (y + z) = F.eps x y * F.eps x z := by simp [eps, Int.negOnePow_add]
lemma eps_neg_left (x z) : F.eps (-x) z = F.eps x z := by simp [eps, Int.negOnePow_neg]
lemma eps_neg_right (x z) : F.eps x (-z) = F.eps x z := by simp [eps, Int.negOnePow_neg]
lemma eps_mul_self (x y) : F.eps x y * F.eps x y = 1 := by
  rw [eps, ← Units.val_mul, ← Int.negOnePow_add, Int.negOnePow_even _ ⟨_, rfl⟩]; rfl
lemma eps_self (hx : F.IsRoot x) : F.eps x x = -1 := by rw [eps, show F.β x x = 1 from hx]; rfl
lemma eps_mul_swap (x y) : F.eps x y * F.eps y x = ((F.B x y).negOnePow : ℤˣ) := by
  rw [eps, eps, ← Units.val_mul, ← Int.negOnePow_add]; rfl
lemma eps_swap (h : F.B x y = 0) : F.eps y x = F.eps x y := by
  have h1 := eps_mul_swap (F := F) x y
  rw [h] at h1
  have h2 := eps_mul_self (F := F) x y
  have h3 : F.eps x y * F.eps y x = 1 := by simpa using h1
  linear_combination F.eps x y * h3 - F.eps y x * h2
lemma eps_swap' (h : F.B x y = -1) : F.eps y x = -F.eps x y := by
  have h1 := eps_mul_swap (F := F) x y
  rw [h] at h1
  have h2 := eps_mul_self (F := F) x y
  have h3 : F.eps x y * F.eps y x = -1 := by simpa using h1
  linear_combination F.eps x y * h3 - F.eps y x * h2

end UnimodularForm
