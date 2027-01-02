/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Module.Submodule.Invariant
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Divided power operators for `SL₂`

Let `k` be a field of characteristic `p`. A module for `SL₂`, or for one of its Frobenius kernels, gives operators `Xₙ`, `Yₙ` for
`n ≥ 0`: the divided powers of the two root elements. Here we study such families on their own.

* `Lev p q F`: the relations between `Xₙ`, `Y₁` and between `X₁`, `Yₙ` for `n < q`, and `h ^ p = h` for `h = [X₁, Y₁]`;
* `OperatorFamily.hw F p c`: the vectors which generate the simple module of highest weight `c < p` for the first Frobenius kernel. It is
  stable under the operators `X_{pn}`, `Y_{pn}`;
* `OperatorFamily.HasStableComplements F q`: semisimplicity, for the operators with `n < q`;
* `OperatorFamily.shift F p c`: the operators `X_{pn}`, `Y_{pn}` on `hw F p c`;
* `Lev.span_eq_top`, `Lev.ss_shift`, `Lev.ss_of_shift`: a family is semisimple iff it is spanned by the vectors `Yᵢ v`, with `v` in
  some `hw F p c`, and each `shift F p c` is semisimple.
-/

open TensorProduct

namespace SL2Family

variable {k : Type*} [Field k]

/-- Two sequences of operators. -/
structure OperatorFamily (k V : Type*) [Field k] [AddCommGroup V] [Module k V] where
  /-- The operators for the positive root. -/
  X : ℕ → V →ₗ[k] V
  /-- The operators for the negative root. -/
  Y : ℕ → V →ₗ[k] V

namespace OperatorFamily
variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The operator `h = [X₁, Y₁]`. -/
def h (F : OperatorFamily k V) : V →ₗ[k] V := F.X 1 ∘ₗ F.Y 1 - F.Y 1 ∘ₗ F.X 1

theorem h_apply (F : OperatorFamily k V) (v : V) : F.h v = F.X 1 (F.Y 1 v) - F.Y 1 (F.X 1 v) := rfl

/-- Subspaces stable under `Xₙ` and `Yₙ` for `n < q`. -/
def Stab (F : OperatorFamily k V) (q : ℕ) (W : Submodule k V) : Prop := ∀ n < q, ∀ v ∈ W, F.X n v ∈ W ∧ F.Y n v ∈ W

/-- Semisimplicity: stable subspaces have stable complements. -/
def HasStableComplements (F : OperatorFamily k V) (q : ℕ) : Prop := ∀ W, F.Stab q W → ∃ W', F.Stab q W' ∧ IsCompl W W'

/-- Linear maps which commute with the operators. -/
def Hom (F : OperatorFamily k V) (q : ℕ) (G : OperatorFamily k W) (φ : V →ₗ[k] W) : Prop := ∀ n < q, ∀ v, φ (F.X n v) = G.X n (φ v) ∧ φ (F.Y n v) = G.Y n (φ v)

theorem HasStableComplements.exists_proj {F : OperatorFamily k V} {q : ℕ} (hF : F.HasStableComplements q) {W : Submodule k V} (hW : F.Stab q W) :
    ∃ π : V →ₗ[k] V, F.Hom q F π ∧ (∀ v, π v ∈ W) ∧ ∀ v ∈ W, π v = v := by
  obtain ⟨W', hW', hc⟩ := hF W hW
  obtain ⟨π, hπ, hπ'⟩ : ∃ π : V →ₗ[k] V, (∀ a ∈ W, π a = a) ∧ ∀ b ∈ W', π b = 0 := by
    exact ⟨W.projection W' hc, fun a ha => Submodule.projection_apply_left hc ⟨a, ha⟩,
      fun b hb => Submodule.projection_apply_right hc ⟨b, hb⟩⟩
  have key : ∀ a ∈ W, ∀ b ∈ W', π (a + b) = a := fun a ha b hb => by rw [map_add, hπ a ha, hπ' b hb, add_zero]
  refine ⟨π, fun n hn v => ?_, fun v => ?_, fun v hv => ?_⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top : v ∈ W ⊔ W')
    rw [map_add (F.X n), map_add (F.Y n), key a ha b hb, key _ (hW n hn a ha).1 _ (hW' n hn b hb).1, key _ (hW n hn a ha).2 _ (hW' n hn b hb).2]
    exact ⟨rfl, rfl⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top : v ∈ W ⊔ W')
    rw [key a ha b hb]; exact ha
  · simpa using key v hv 0 (zero_mem _)

theorem ss_of_proj {F : OperatorFamily k V} {q : ℕ} (hF : ∀ W, F.Stab q W → ∃ π : V →ₗ[k] V, F.Hom q F π ∧ (∀ v, π v ∈ W) ∧ ∀ v ∈ W, π v = v) :
    F.HasStableComplements q := by
  intro W hW
  obtain ⟨π, h1, h2, h3⟩ := hF W hW
  refine ⟨LinearMap.ker π, fun n hn v hv => ?_, ?_⟩
  · rw [LinearMap.mem_ker] at hv
    simp only [LinearMap.mem_ker, (h1 n hn v).1, (h1 n hn v).2, hv, map_zero, and_self]
  · constructor
    · rw [Submodule.disjoint_def]
      intro x hx hx'
      rw [← h3 x hx]; exact hx'
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      refine Submodule.mem_sup.2 ⟨π x, h2 x, x - π x, ?_, by abel⟩
      rw [LinearMap.mem_ker, map_sub, h3 _ (h2 x), sub_self]

theorem HasStableComplements.pull {F : OperatorFamily k V} {G : OperatorFamily k W} {q : ℕ} (hF : F.HasStableComplements q) (φ : W →ₗ[k] V) (hφ : G.Hom q F φ) (hi : Function.Injective φ) :
    G.HasStableComplements q := by
  refine ss_of_proj fun U hU => ?_
  obtain ⟨π, h1, h2, h3⟩ := hF.exists_proj (W := U.map φ) (by
    rintro n hn _ ⟨u, hu, rfl⟩
    exact ⟨⟨_, (hU n hn u hu).1, (hφ n hn u).1⟩, ⟨_, (hU n hn u hu).2, (hφ n hn u).2⟩⟩)
  obtain ⟨ψ, hψ⟩ := φ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
  have hψ' : ∀ w, ψ (φ w) = w := fun w => LinearMap.congr_fun hψ w
  have key : ∀ w, φ (ψ (π (φ w))) = π (φ w) := fun w => by
    obtain ⟨u, -, hu⟩ := h2 (φ w); rw [← hu, hψ']
  refine ⟨ψ ∘ₗ π ∘ₗ φ, fun n hn w => ⟨hi ?_, hi ?_⟩, fun w => ?_, fun w hw => ?_⟩
  · simp only [LinearMap.comp_apply]; rw [key, (hφ n hn _).1, (hφ n hn _).1, key, (h1 n hn _).1]
  · simp only [LinearMap.comp_apply]; rw [key, (hφ n hn _).2, (hφ n hn _).2, key, (h1 n hn _).2]
  · obtain ⟨u, hu, h⟩ := h2 (φ w)
    simp only [LinearMap.comp_apply]; rw [← h, hψ']; exact hu
  · simp only [LinearMap.comp_apply]; rw [h3 _ ⟨w, hw, rfl⟩, hψ']

/-- The vectors of highest weight `c` for the first Frobenius kernel. -/
def hw (F : OperatorFamily k V) (p c : ℕ) : Submodule k V where
  carrier := {v | F.X 1 v = 0 ∧ F.h v = (c : k) • v ∧ ∀ i, c < i → i < p → F.Y i v = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
    exact ⟨by rw [map_add, h1, h1', add_zero], by rw [map_add, h2, h2', smul_add],
      fun i hi hi' => by rw [map_add, h3 i hi hi', h3' i hi hi', add_zero]⟩
  smul_mem' := by
    rintro a v ⟨h1, h2, h3⟩
    exact ⟨by rw [map_smul, h1, smul_zero], by rw [map_smul, h2, smul_comm],
      fun i hi hi' => by rw [map_smul, h3 i hi hi', smul_zero]⟩

/-- The space of all sums of vectors `Yᵢ v`, with `v` in `A c` and `i ≤ c < p`. -/
def gen (F : OperatorFamily k V) (p : ℕ) (A : ℕ → Submodule k V) : Submodule k V where
  carrier := {q | ∃ v : ℕ → ℕ → V, (∀ c i, v c i ∈ A c) ∧ (∀ c i, c < i → v c i = 0) ∧
    q = ∑ z ∈ Finset.range p ×ˢ Finset.range p, F.Y z.2 (v z.1 z.2)}
  zero_mem' := ⟨fun _ _ => 0, fun _ _ => zero_mem _, fun _ _ _ => rfl, by simp⟩
  add_mem' := by
    rintro _ _ ⟨v, h1, h2, rfl⟩ ⟨w, h1', h2', rfl⟩
    exact ⟨fun c i => v c i + w c i, fun c i => add_mem (h1 c i) (h1' c i), fun c i h => by dsimp only; rw [h2 c i h, h2' c i h, add_zero],
      by simp only [map_add, Finset.sum_add_distrib]⟩
  smul_mem' := by
    rintro a _ ⟨v, h1, h2, rfl⟩
    exact ⟨fun c i => a • v c i, fun c i => Submodule.smul_mem _ _ (h1 c i), fun c i h => by dsimp only; rw [h2 c i h, smul_zero],
      by simp only [map_smul, Finset.smul_sum]⟩

theorem mem_gen {F : OperatorFamily k V} {p : ℕ} {A : ℕ → Submodule k V} {c i : ℕ} (hc : c < p) (hi : i ≤ c) {a : V} (ha : a ∈ A c) :
    F.Y i a ∈ F.gen p A := by
  classical
  refine ⟨fun c' i' => if c' = c ∧ i' = i then a else 0, fun c' i' => ?_, fun c' i' h => ?_, ?_⟩
  · dsimp only; split_ifs with h
    · rw [h.1]; exact ha
    · exact zero_mem _
  · dsimp only; rw [ite_eq_right]; rintro ⟨rfl, rfl⟩; omega
  · rw [Finset.sum_eq_single (c, i)]
    · simp
    · rintro ⟨c', i'⟩ - h
      have : ¬ (c' = c ∧ i' = i) := fun h' => h (Prod.ext h'.1 h'.2)
      dsimp only
      rw [ite_eq_right this, map_zero]
    · intro h; simp only [Finset.mem_product, Finset.mem_range] at h; omega

/-- `gen` is contained in every subspace which contains the generators. -/
theorem gen_le {F : OperatorFamily k V} {p : ℕ} {A : ℕ → Submodule k V} {U : Submodule k V}
    (h : ∀ c < p, ∀ i ≤ c, ∀ a ∈ A c, F.Y i a ∈ U) : F.gen p A ≤ U := by
  rintro _ ⟨v, h1, h2, rfl⟩
  refine Submodule.sum_mem _ fun z hz => ?_
  simp only [Finset.mem_product, Finset.mem_range] at hz
  rcases le_or_gt z.2 z.1 with h' | h'
  · exact h _ hz.1 _ h' _ (h1 _ _)
  · rw [h2 _ _ h', map_zero]; exact zero_mem _

end OperatorFamily

/-- The relations satisfied by the operators. For a module of the Frobenius kernel of height `s` we have `q = p ^ s`, and the
relations `relX`, `relY` hold only for `n + 1 < q`. -/
structure Lev (p q : ℕ) {V : Type*} [AddCommGroup V] [Module k V] (F : OperatorFamily k V) : Prop where
  X_zero : ∀ v, F.X 0 v = v
  Y_zero : ∀ v, F.Y 0 v = v
  X_mul : ∀ a b v, F.X a (F.X b v) = ((a + b).choose a : k) • F.X (a + b) v
  Y_mul : ∀ a b v, F.Y a (F.Y b v) = ((a + b).choose a : k) • F.Y (a + b) v
  le : p ≤ q
  h_X : ∀ n v, F.h (F.X n v) = F.X n (F.h v) + (2 * n : k) • F.X n v
  h_Y : ∀ n v, F.h (F.Y n v) = F.Y n (F.h v) - (2 * n : k) • F.Y n v
  relX : ∀ n, n + 1 < q → ∀ v, F.X (n + 1) (F.Y 1 v) = F.Y 1 (F.X (n + 1) v) + F.h (F.X n v) - (n : k) • F.X n v
  relY : ∀ n, n + 1 < q → ∀ v, F.X 1 (F.Y (n + 1) v) = F.Y (n + 1) (F.X 1 v) + F.Y n (F.h v) - (n : k) • F.Y n v
  h_pow : ∀ v, (F.h ^ p) v = F.h v

/-! ### Binomial coefficients modulo `p` -/

theorem choose_split (k : Type*) [Field k] (p : ℕ) [CharP k p] (hp : p.Prime) (m r : ℕ) (hr : r < p) :
    ((p * m + r).choose r : k) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := p * m + r) (k := r) (p := p)
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.choose_self, Nat.div_eq_of_lt hr, Nat.choose_zero_right] at h
  simpa using (CharP.natCast_eq_natCast' k p h)

theorem choose_ne_zero (k : Type*) [Field k] (p : ℕ) [CharP k p] (hp : p.Prime) {n i : ℕ} (hn : n < p) (hi : i ≤ n) :
    ((n.choose i : ℕ) : k) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff k p]
  intro h
  have h1 : p ∣ n.factorial := h.trans ⟨i.factorial * (n - i).factorial, by rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hi]⟩
  exact absurd ((Nat.Prime.dvd_factorial hp).1 h1) (by omega)

theorem cast_ne_zero_of_lt (k : Type*) [Field k] (p : ℕ) [CharP k p] {n : ℕ} (h0 : n ≠ 0) (hn : n < p) : (n : k) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff k p]
  exact fun h => absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) h) (by omega)

theorem cast_inj_of_lt (k : Type*) [Field k] (p : ℕ) [CharP k p] {n m : ℕ} (hn : n < p) (hm : m < p) (h : (n : k) = m) : n = m := by
  have := (CharP.natCast_eq_natCast k p).1 h
  rwa [Nat.ModEq, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hm] at this

namespace Lev
variable {V : Type*} [AddCommGroup V] [Module k V] {p q : ℕ} {F : OperatorFamily k V}

section relations
variable (hF : Lev p q F)
include hF

theorem X_comm (a b : ℕ) (v : V) : F.X a (F.X b v) = F.X b (F.X a v) := by
  rw [hF.X_mul, hF.X_mul, add_comm b a, ← Nat.choose_symm_add]

theorem Y_comm (a b : ℕ) (v : V) : F.Y a (F.Y b v) = F.Y b (F.Y a v) := by
  rw [hF.Y_mul, hF.Y_mul, add_comm b a, ← Nat.choose_symm_add]

theorem X_one_X (n : ℕ) (v : V) : F.X n (F.X 1 v) = ((n : k) + 1) • F.X (n + 1) v := by
  rw [hF.X_mul, Nat.choose_succ_self_right]; push_cast; rfl

theorem Y_one_Y (n : ℕ) (v : V) : F.Y 1 (F.Y n v) = ((n : k) + 1) • F.Y (n + 1) v := by
  rw [hF.Y_comm, hF.Y_mul, Nat.choose_succ_self_right]; push_cast; rfl

variable [CharP k p] (hp : p.Prime)
include hp

theorem X_split (m r : ℕ) (hr : r < p) (v : V) : F.X (p * m + r) v = F.X r (F.X (p * m) v) := by
  rw [hF.X_mul, add_comm r, choose_split k p hp m r hr, one_smul]

theorem Y_split (m r : ℕ) (hr : r < p) (v : V) : F.Y (p * m + r) v = F.Y r (F.Y (p * m) v) := by
  rw [hF.Y_mul, add_comm r, choose_split k p hp m r hr, one_smul]

omit hp in
/-- `Xᵢ` is a multiple of `Xᵢ₋₁ X₁` for `0 < i < p`. -/
theorem X_eq_zero {i : ℕ} (h0 : i ≠ 0) (hi : i < p) {v : V} (hv : F.X 1 v = 0) : F.X i v = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have h := hF.X_one_X j v
  rw [hv, map_zero] at h
  refine (smul_eq_zero.1 h.symm).resolve_left ?_
  exact_mod_cast cast_ne_zero_of_lt k p h0 hi

omit hp in
theorem Y_eq_zero {i : ℕ} (h0 : i ≠ 0) (hi : i < p) {v : V} (hv : F.Y 1 v = 0) : F.Y i v = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have h := hF.Y_one_Y j v
  rw [hF.Y_comm, hv, map_zero] at h
  refine (smul_eq_zero.1 h.symm).resolve_left ?_
  exact_mod_cast cast_ne_zero_of_lt k p h0 hi

omit [CharP k p] hp in
theorem X_one_Y {c : k} {v : V} (h1 : F.X 1 v = 0) (h2 : F.h v = c • v) (i : ℕ) (hi : i + 1 < q) :
    F.X 1 (F.Y (i + 1) v) = (c - i) • F.Y i v := by
  rw [hF.relY i hi, h1, h2, map_zero, map_smul]; module

omit hp in
theorem X_Y_eq_zero {c : k} {v : V} (h1 : F.X 1 v = 0) (h2 : F.h v = c • v) :
    ∀ i j : ℕ, i < j → j < p → F.X j (F.Y i v) = 0
  | 0, j, hij, hj => by rw [hF.Y_zero]; exact hF.X_eq_zero (by omega) hj h1
  | i + 1, j, hij, hj => by
    have hle := hF.le
    obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
    have h := hF.X_one_X l (F.Y (i + 1) v)
    rw [hF.X_one_Y h1 h2 i (by omega), map_smul, X_Y_eq_zero h1 h2 i l (by omega) (by omega), smul_zero] at h
    refine (smul_eq_zero.1 h.symm).resolve_left ?_
    exact_mod_cast cast_ne_zero_of_lt k p (by omega : l + 1 ≠ 0) hj

omit hp in
theorem X_Y_self {c : ℕ} {v : V} (h1 : F.X 1 v = 0) (h2 : F.h v = (c : k) • v) :
    ∀ i : ℕ, i ≤ c → i < p → F.X i (F.Y i v) = (c.choose i : k) • v
  | 0, _, _ => by rw [hF.Y_zero, hF.X_zero]; simp
  | i + 1, hi, hj => by
    have hle := hF.le
    have h := hF.X_one_X i (F.Y (i + 1) v)
    rw [hF.X_one_Y h1 h2 i (by omega), map_smul, X_Y_self h1 h2 i (by omega) (by omega)] at h
    have h0 : ((i : k) + 1) ≠ 0 := by exact_mod_cast cast_ne_zero_of_lt k p (by omega : i + 1 ≠ 0) hj
    have e : ((c.choose (i + 1) : ℕ) : k) * (i + 1) = c.choose i * (c - i) := by
      have := Nat.choose_succ_right_eq c i
      have h3 : ((c - i : ℕ) : k) = c - i := by rw [Nat.cast_sub (by omega)]
      rw [← h3]; exact_mod_cast congrArg (Nat.cast (R := k)) this
    refine smul_right_injective V h0 ?_
    dsimp only
    rw [← h, smul_smul, smul_smul, mul_comm (c - i : k), ← e, mul_comm]

theorem X_mul_p_Y {c : k} {v : V} (h1 : F.X 1 v = 0) (h2 : F.h v = c • v) (n : ℕ) (hn : p * n < q) :
    ∀ i < p, F.X (p * n) (F.Y i v) = F.Y i (F.X (p * n) v) := by
  rcases n with _ | n
  · intro i _; rw [mul_zero, hF.X_zero, hF.X_zero]
  -- the case of `X_{pn}` is used for `v` first; induct on `i`
  induction n with
  | zero =>
    intro i
    induction i with
    | zero => intro _; rw [hF.Y_zero, hF.Y_zero]
    | succ i ih =>
      intro hi
      have h0 : ((i : k) + 1) ≠ 0 := by exact_mod_cast cast_ne_zero_of_lt k p (by omega : i + 1 ≠ 0) hi
      refine smul_right_injective V h0 ?_
      dsimp only
      rw [← map_smul, ← hF.Y_one_Y, ← hF.Y_one_Y, ← ih (by omega)]
      obtain ⟨m, hm⟩ : ∃ m, p * (0 + 1) = m + 1 := ⟨p - 1, by have := hp.pos; omega⟩
      rw [hm, hF.relX m (by omega), hF.X_Y_eq_zero h1 h2 i m (by omega) (by omega)]
      simp
  | succ n ihn =>
    have ihn := ihn (by rw [mul_add p (n + 1) 1] at hn; omega)
    intro i
    induction i with
    | zero => intro _; rw [hF.Y_zero, hF.Y_zero]
    | succ i ih =>
      intro hi
      have h0 : ((i : k) + 1) ≠ 0 := by exact_mod_cast cast_ne_zero_of_lt k p (by omega : i + 1 ≠ 0) hi
      refine smul_right_injective V h0 ?_
      dsimp only
      rw [← map_smul, ← hF.Y_one_Y, ← hF.Y_one_Y, ← ih (by omega)]
      obtain ⟨m, hm⟩ : ∃ m, p * (n + 1 + 1) = m + 1 := ⟨p * (n + 1) + (p - 1), by have := hp.pos; rw [mul_add p (n + 1) 1]; omega⟩
      have hz : F.X m (F.Y i v) = 0 := by
        have hm' : m = p * (n + 1) + (p - 1) := by have := hp.pos; rw [mul_add p (n + 1) 1] at hm; omega
        rw [hm', hF.X_split hp _ _ (by have := hp.pos; omega), ihn i (by omega), ← ihn i (by omega), hF.X_comm,
          hF.X_Y_eq_zero h1 h2 i (p - 1) (by omega) (by have := hp.pos; omega), map_zero]
      rw [hm, hF.relX m (by omega), hz]
      simp

/-! ### The spaces `hw` -/

theorem X_mem_hw {c n : ℕ} (hn : p * n < q) {v : V} (hv : v ∈ F.hw p c) : F.X (p * n) v ∈ F.hw p c := by
  refine ⟨by rw [hF.X_comm, hv.1, map_zero], ?_, fun i hi hi' => ?_⟩
  · rw [hF.h_X, hv.2.1, map_smul]; push_cast; rw [CharP.cast_eq_zero k p]; simp
  · rw [← hF.X_mul_p_Y hp hv.1 hv.2.1 n hn i hi', hv.2.2 i hi hi', map_zero]

theorem Y_mem_hw {c n : ℕ} (hc : c < p) (hn : p * n < q) {v : V} (hv : v ∈ F.hw p c) : F.Y (p * n) v ∈ F.hw p c := by
  refine ⟨?_, ?_, fun i hi hi' => by rw [hF.Y_comm, hv.2.2 i hi hi', map_zero]⟩
  · rcases n with _ | n
    · rw [mul_zero, hF.Y_zero]; exact hv.1
    have hpos := hp.pos
    have hq : p * (n + 1) = (p * n + (p - 1)) + 1 := by rw [mul_add]; omega
    rw [hq, hF.X_one_Y hv.1 hv.2.1 _ (by omega)]
    rcases (by omega : c < p - 1 ∨ c = p - 1) with h | h
    · rw [hF.Y_split hp _ _ (by omega), hF.Y_comm, hv.2.2 _ h (by omega), map_zero, smul_zero]
    · have : (c : k) - ((p * n + (p - 1) : ℕ) : k) = 0 := by
        rw [h]; push_cast; rw [CharP.cast_eq_zero k p]; ring
      rw [this, zero_smul]
  · rw [hF.h_Y, hv.2.1, map_smul]; push_cast; rw [CharP.cast_eq_zero k p]; simp

/-- If the spaces `A c` are stable under `X_{pn}` and `Y_{pn}` then `gen` is stable. -/
theorem stab_gen {A : ℕ → Submodule k V} (hA : ∀ c < p, A c ≤ F.hw p c)
    (hX : ∀ c < p, ∀ n, p * n < q → ∀ v ∈ A c, F.X (p * n) v ∈ A c ∧ F.Y (p * n) v ∈ A c) : F.Stab q (F.gen p A) := by
  have hpos := hp.pos
  have hle := hF.le
  have one : ∀ c < p, ∀ i < p, ∀ a ∈ A c, F.Y i a ∈ F.gen p A := fun c hc i hi a ha => by
    rcases le_or_gt i c with h | h
    · exact OperatorFamily.mem_gen hc h ha
    · rw [(hA c hc ha).2.2 i h hi]; exact zero_mem _
  have two : ∀ c < p, ∀ j < p, ∀ i ≤ c, ∀ a ∈ A c, F.X j (F.Y i a) ∈ F.gen p A := by
    intro c hc j
    induction j with
    | zero => intro _ i hi a ha; rw [hF.X_zero]; exact OperatorFamily.mem_gen hc hi ha
    | succ j ih =>
      intro hj i hi a ha
      have h0 : ((j : k) + 1) ≠ 0 := by exact_mod_cast cast_ne_zero_of_lt k p (by omega : j + 1 ≠ 0) hj
      have h := hF.X_one_X j (F.Y i a)
      have h' : F.X j (F.X 1 (F.Y i a)) ∈ F.gen p A := by
        rcases i with _ | i
        · rw [hF.Y_zero, (hA c hc ha).1, map_zero]; exact zero_mem _
        · rw [hF.X_one_Y (hA c hc ha).1 (hA c hc ha).2.1 i (by omega), map_smul]
          exact Submodule.smul_mem _ _ (ih (by omega) i (by omega) a ha)
      rw [h] at h'
      exact (Submodule.smul_mem_iff _ h0).1 h'
  intro n hn v hv
  have hnp : p * (n / p) < q := (Nat.mul_div_le n p).trans_lt hn
  refine ⟨?_, ?_⟩
  · suffices h : F.gen p A ≤ (F.gen p A).comap (F.X n) from h hv
    refine OperatorFamily.gen_le fun c hc i hi a ha => ?_
    rw [Submodule.mem_comap, ← Nat.div_add_mod n p, hF.X_split hp _ _ (Nat.mod_lt _ hpos),
      hF.X_mul_p_Y hp (hA c hc ha).1 (hA c hc ha).2.1 _ hnp i (by omega)]
    exact two c hc _ (Nat.mod_lt _ hpos) i hi _ (hX c hc _ hnp a ha).1
  · suffices h : F.gen p A ≤ (F.gen p A).comap (F.Y n) from h hv
    refine OperatorFamily.gen_le fun c hc i hi a ha => ?_
    rw [Submodule.mem_comap, ← Nat.div_add_mod n p, hF.Y_split hp _ _ (Nat.mod_lt _ hpos), hF.Y_comm (p * (n / p)), hF.Y_mul]
    rcases lt_or_ge (n % p + i) p with h | h
    · exact Submodule.smul_mem _ _ (one c hc _ h _ (hX c hc (n / p) hnp a ha).2)
    · rw [(CharP.cast_eq_zero_iff k p _).2 (Nat.Prime.dvd_choose_add hp (Nat.mod_lt _ hpos) (by omega : i < p) h), zero_smul]
      exact zero_mem _

end relations

/-! ### Independence -/

/-- Eigenvectors for distinct integers modulo `p` can be separated. -/
theorem mem_of_sum_mem [CharP k p] (T : V →ₗ[k] V) (U : Submodule k V) (hU : ∀ u ∈ U, T u ∈ U) :
    ∀ (S : Finset ℕ), (∀ c ∈ S, c < p) → ∀ u : ℕ → V, (∀ c ∈ S, T (u c) = (c : k) • u c) → ∑ c ∈ S, u c ∈ U → ∀ c ∈ S, u c ∈ U := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro _ _ _ _ c hc; simp at hc
  | insert a S ha ih =>
    intro hS u hu hsum
    have h1 : ∑ c ∈ S, ((c : k) - a) • u c ∈ U := by
      have h := sub_mem (hU _ hsum) (U.smul_mem (a : k) hsum)
      rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert ha, hu a (Finset.mem_insert_self _ _), sub_self,
        zero_add] at h
      refine (congrArg (· ∈ U) (Finset.sum_congr rfl fun c hc => ?_)).mp h
      rw [hu c (Finset.mem_insert_of_mem hc), sub_smul]
    have h2 := ih (fun c hc => hS c (Finset.mem_insert_of_mem hc)) (fun c => ((c : k) - a) • u c)
      (fun c hc => by rw [map_smul, hu c (Finset.mem_insert_of_mem hc), smul_comm]) h1
    have h3 : ∀ c ∈ S, u c ∈ U := fun c hc => by
      refine (U.smul_mem_iff ?_).1 (h2 c hc)
      rw [sub_ne_zero]
      intro h
      have := cast_inj_of_lt k p (hS c (Finset.mem_insert_of_mem hc)) (hS a (Finset.mem_insert_self _ _)) h
      exact ha (this ▸ hc)
    intro c hc
    rcases Finset.mem_insert.1 hc with rfl | hc
    · rw [Finset.sum_insert ha] at hsum
      exact (U.add_mem_iff_left (U.sum_mem h3)).1 hsum
    · exact h3 c hc

/-- If a sum of vectors `Yᵢ v_{c,i}` lies in a stable subspace, then so does each `v_{c,i}`. -/
theorem mem_of_gen_mem (hF : Lev p q F) [CharP k p] (hp : p.Prime) (U : Submodule k V)
    (hU : ∀ u ∈ U, ∀ n < p, F.X n u ∈ U ∧ F.Y n u ∈ U) (v : ℕ → ℕ → V) (h1 : ∀ c < p, ∀ i, v c i ∈ F.hw p c) (h2 : ∀ c i, c < i → v c i = 0)
    (h : ∑ z ∈ Finset.range p ×ˢ Finset.range p, F.Y z.2 (v z.1 z.2) ∈ U) : ∀ c < p, ∀ i < p, v c i ∈ U := by
  have hp1 := hp.one_lt
  have hUh : ∀ u ∈ U, F.h u ∈ U := fun u hu =>
    sub_mem (hU _ (hU u hu 1 hp1).2 1 hp1).1 (hU _ (hU u hu 1 hp1).1 1 hp1).2
  -- induction from the top
  suffices key : ∀ m ≤ p, ∀ c < p, ∀ i, p - m ≤ i → i < p → v c i ∈ U from
    fun c hc i hi => key p le_rfl c hc i (by omega) hi
  intro m
  induction m with
  | zero => intro _ c _ i h3 h4; omega
  | succ m ih =>
    intro hm c hc i h3 h4
    rcases (by omega : p - m ≤ i ∨ i = p - (m + 1)) with h5 | h5
    · exact ih (by omega) c hc i h5 h4
    have ih' := ih (by omega)
    have hlow : ∑ z ∈ Finset.range p ×ˢ Finset.range p, F.X i (F.Y z.2 (v z.1 z.2)) ∈ U := by
      rw [← map_sum]; exact (hU _ h i h4).1
    rw [Finset.sum_product] at hlow
    have h6 : ∑ c ∈ Finset.range p, F.X i (F.Y i (v c i)) ∈ U := by
      have : ∑ c ∈ Finset.range p, ∑ j ∈ (Finset.range p).erase i, F.X i (F.Y j (v c j)) ∈ U := by
        refine U.sum_mem fun c' hc' => U.sum_mem fun j hj => ?_
        rw [Finset.mem_erase, Finset.mem_range] at hj
        rw [Finset.mem_range] at hc'
        rcases lt_or_gt_of_ne hj.1 with h7 | h7
        · rw [hF.X_Y_eq_zero (h1 c' hc' j).1 (h1 c' hc' j).2.1 j i h7 h4]; exact zero_mem _
        · exact (hU _ (hU _ (ih' c' hc' j (by omega) hj.2) j hj.2).2 i h4).1
      have h8 := sub_mem hlow this
      rw [← Finset.sum_sub_distrib] at h8
      refine (congrArg (· ∈ U) (Finset.sum_congr rfl fun c' _ => ?_)).mp h8
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 h4), add_sub_cancel_right]
    have h9 : ∑ c ∈ Finset.range p, ((c.choose i : ℕ) : k) • v c i ∈ U := by
      refine (congrArg (· ∈ U) (Finset.sum_congr rfl fun c' hc' => ?_)).mp h6
      rw [Finset.mem_range] at hc'
      rcases le_or_gt i c' with h7 | h7
      · exact hF.X_Y_self (h1 c' hc' i).1 (h1 c' hc' i).2.1 i h7 h4
      · rw [h2 c' i h7]; simp
    have h10 := mem_of_sum_mem (p := p) F.h U hUh _ (fun c hc => Finset.mem_range.1 hc) (fun c => ((c.choose i : ℕ) : k) • v c i)
      (fun c' hc' => by rw [map_smul, (h1 c' (Finset.mem_range.1 hc') i).2.1, smul_comm]) h9 c (Finset.mem_range.2 hc)
    rcases le_or_gt i c with h7 | h7
    · exact (U.smul_mem_iff (choose_ne_zero k p hp hc h7)).1 h10
    · rw [h2 c i h7]; exact zero_mem _

/-! ### Existence of highest weight vectors -/

theorem prod_sub_cast [CharP k p] (hp : p.Prime) :
    ∏ i ∈ Finset.range p, (Polynomial.X - Polynomial.C ((i : ℕ) : k)) = Polynomial.X ^ p - Polynomial.X := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : ∏ a : ZMod p, (Polynomial.X - Polynomial.C a) = Polynomial.X ^ p - Polynomial.X := by
    have hd := Polynomial.natDegree_X_pow_sub_X (R := ZMod p) hp.one_lt
    have hr := FiniteField.roots_X_pow_card_sub_X (ZMod p)
    rw [ZMod.card] at hr
    have := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq
      (Polynomial.monic_X_pow_sub (n := p) (p := (Polynomial.X : Polynomial (ZMod p))) (by
        rw [Polynomial.degree_X]; exact_mod_cast hp.one_lt)) (by rw [hr, hd]; simp [ZMod.card])
    rw [hr] at this
    exact this
  have h2 := congrArg (Polynomial.map (ZMod.castHom (dvd_refl p) k)) h1
  rw [Polynomial.map_prod] at h2
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.map_pow] at h2
  rw [← h2]
  refine Finset.prod_bij (fun i _ => (i : ZMod p)) (fun _ _ => Finset.mem_univ _) (fun a ha b hb hab => ?_) (fun b _ => ?_)
    (fun i _ => by simp)
  · exact cast_inj_of_lt (ZMod p) p (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) hab
  · exact ⟨b.val, Finset.mem_range.2 (ZMod.val_lt b), ZMod.natCast_zmod_val b⟩

/-- An operator with `T ^ p = T` has an eigenvector with eigenvalue in the prime field, in each nonzero stable subspace. -/
theorem exists_eigen [CharP k p] (hp : p.Prime) {M : Type*} [AddCommGroup M] [Module k M] (T : M →ₗ[k] M) (hT : ∀ v, (T ^ p) v = T v)
    (K : Submodule k M) (hK : ∀ v ∈ K, T v ∈ K) (h0 : K ≠ ⊥) : ∃ c < p, ∃ v ∈ K, v ≠ 0 ∧ T v = (c : k) • v := by
  obtain ⟨w, hw, hw0⟩ := K.ne_bot_iff.1 h0
  let u : ℕ → M := fun n => Nat.rec w (fun i x => T x - (i : k) • x) n
  have hu : ∀ n, u (n + 1) = T (u n) - (n : k) • u n := fun _ => rfl
  have huK : ∀ n, u n ∈ K := fun n => by
    induction n with
    | zero => exact hw
    | succ n ih => rw [hu]; exact sub_mem (hK _ ih) (K.smul_mem _ ih)
  have hup : ∀ n, u n = Polynomial.aeval (R := k) T (∏ i ∈ Finset.range n, (Polynomial.X - Polynomial.C ((i : ℕ) : k))) w := fun n => by
    induction n with
    | zero => simp [u]
    | succ n ih =>
      rw [hu, Finset.prod_range_succ, mul_comm, map_mul, mul_apply_eq_comp, ← ih, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        LinearMap.sub_apply, Module.algebraMap_end_apply]
  have hend : u p = 0 := by
    rw [hup, prod_sub_cast hp, map_sub, map_pow, Polynomial.aeval_X, LinearMap.sub_apply, hT, sub_self]
  obtain ⟨c, hc, h1, h2⟩ : ∃ c < p, u c ≠ 0 ∧ u (c + 1) = 0 := by
    by_contra hcon
    push Not at hcon
    have : ∀ n ≤ p, u n ≠ 0 := fun n => by
      induction n with
      | zero => intro _; exact hw0
      | succ n ih => intro hn; exact hcon n (by omega) (ih (by omega))
    exact this p le_rfl hend
  exact ⟨c, hc, u c, huK c, h1, sub_eq_zero.1 h2⟩

/-- A nonzero family modulo a stable subspace `Z` has a highest weight vector. -/
theorem exists_hwv_mod (hF : Lev p q F) [CharP k p] (hp : p.Prime) (Z : Submodule k V) (hZ : F.Stab q Z) (hne : Z ≠ ⊤) :
    ∃ c < p, ∃ e ∉ Z, F.X 1 e ∈ Z ∧ F.h e - (c : k) • e ∈ Z := by
  have h1q : 1 < q := lt_of_lt_of_le hp.one_lt hF.le
  have hZh : ∀ u ∈ Z, F.h u ∈ Z := fun u hu => sub_mem (hZ 1 h1q _ (hZ 1 h1q u hu).2).1 (hZ 1 h1q _ (hZ 1 h1q u hu).1).2
  let T : (V ⧸ Z) →ₗ[k] (V ⧸ Z) := Z.mapQ Z F.h hZh
  let x : (V ⧸ Z) →ₗ[k] (V ⧸ Z) := Z.mapQ Z (F.X 1) fun u hu => (hZ 1 h1q u hu).1
  have hT : ∀ v, (T ^ p) v = T v := by
    have hpow : ∀ n (v : V), (T ^ n) (Z.mkQ v) = Z.mkQ ((F.h ^ n) v) := fun n => by
      induction n with
      | zero => intro v; simp
      | succ n ih =>
        intro v
        rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ← ih]; rfl
    intro v
    obtain ⟨v, rfl⟩ := Z.mkQ_surjective v
    rw [hpow, hF.h_pow]; rfl
  have hker : LinearMap.ker x ≠ ⊥ := by
    intro hb
    have hinj := LinearMap.ker_eq_bot.1 hb
    refine hne (eq_top_iff.2 fun v _ => ?_)
    have h2 : ∀ n < p, F.X n v ∈ Z → v ∈ Z := fun n => by
      induction n with
      | zero => intro _ h; rwa [hF.X_zero] at h
      | succ n ih =>
        intro hn h
        refine ih (by omega) ?_
        have h3 : x (Z.mkQ (F.X n v)) = 0 := by
          change Z.mkQ (F.X 1 (F.X n v)) = 0
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hF.X_comm, hF.X_one_X]
          exact Z.smul_mem _ h
        have := hinj (h3.trans (map_zero x).symm)
        rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
    refine h2 (p - 1) (by have := hp.pos; omega) ?_
    have h3 : x (Z.mkQ (F.X (p - 1) v)) = 0 := by
      change Z.mkQ (F.X 1 (F.X (p - 1) v)) = 0
      have h4 : (((p - 1 : ℕ) : k) + 1) = 0 := by
        have : ((p - 1 + 1 : ℕ) : k) = 0 := by rw [Nat.sub_add_cancel hp.pos, CharP.cast_eq_zero]
        exact_mod_cast this
      rw [hF.X_comm, hF.X_one_X, h4, zero_smul, map_zero]
    have := hinj (h3.trans (map_zero x).symm)
    rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
  obtain ⟨c, hc, v, hv, hv0, hTv⟩ := exists_eigen hp T hT (LinearMap.ker x) (fun v hv => by
    obtain ⟨v, rfl⟩ := Z.mkQ_surjective v
    have hv' : F.X 1 v ∈ Z := by
      have : Z.mkQ (F.X 1 v) = 0 := hv
      rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
    change Z.mkQ (F.X 1 (F.h v)) = 0
    have h3 := hF.h_X 1 v
    have h4 : F.X 1 (F.h v) = F.h (F.X 1 v) - (2 * (1 : ℕ) : k) • F.X 1 v := by rw [h3]; abel
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, h4]
    exact sub_mem (hZh _ hv') (Z.smul_mem _ hv')) hker
  obtain ⟨e, rfl⟩ := Z.mkQ_surjective v
  refine ⟨c, hc, e, fun h => hv0 ((Submodule.Quotient.mk_eq_zero Z).2 h), (Submodule.Quotient.mk_eq_zero Z).1 hv, ?_⟩
  have h5 : Z.mkQ (F.h e) = Z.mkQ ((c : k) • e) := by rw [map_smul]; exact hTv
  exact (Submodule.Quotient.eq Z).1 h5

theorem exists_hw (hF : Lev p q F) [CharP k p] (hp : p.Prime) (U : Submodule k V) (hU : F.Stab q U) (hne : U ≠ ⊥) :
    ∃ c < p, ∃ v ∈ U, v ≠ 0 ∧ v ∈ F.hw p c := by
  have hle := hF.le
  have h1q : 1 < q := lt_of_lt_of_le hp.one_lt hF.le
  -- a vector of `U` killed by `X₁`
  have h1 : U ⊓ LinearMap.ker (F.X 1) ≠ ⊥ := by
    obtain ⟨u, hu, hu0⟩ := U.ne_bot_iff.1 hne
    classical
    have hp0 : ((p - 1 : ℕ) : k) + 1 = 0 := by
      have : ((p - 1 + 1 : ℕ) : k) = 0 := by rw [Nat.sub_add_cancel hp.pos, CharP.cast_eq_zero]
      exact_mod_cast this
    by_contra hb
    have hstep : ∀ n < p, F.X n u ≠ 0 := fun n => by
      induction n with
      | zero => intro _; rwa [hF.X_zero]
      | succ n ih =>
        intro hn h
        refine ih (by omega) ?_
        have : F.X n u ∈ U ⊓ LinearMap.ker (F.X 1) := ⟨(hU n (by omega) u hu).1, by
          change F.X 1 (F.X n u) = 0; rw [hF.X_comm, hF.X_one_X, h, smul_zero]⟩
        rw [hb] at this; exact this
    refine hstep (p - 1) (by have := hp.pos; omega) ?_
    have : F.X (p - 1) u ∈ U ⊓ LinearMap.ker (F.X 1) := ⟨(hU _ (by have := hp.pos; omega) u hu).1, by
      change F.X 1 (F.X (p - 1) u) = 0; rw [hF.X_comm, hF.X_one_X, hp0, zero_smul]⟩
    rw [hb] at this; exact this
  obtain ⟨c, hc, w, ⟨hwU, hwx⟩, hw0, hwh⟩ := exists_eigen hp F.h hF.h_pow _ (fun v hv => by
    refine ⟨sub_mem (hU 1 h1q _ (hU 1 h1q v hv.1).2).1 (hU 1 h1q _ (hU 1 h1q v hv.1).1).2, ?_⟩
    have h3 := hF.h_X 1 v
    rw [show F.X 1 v = 0 from hv.2, map_zero, smul_zero, add_zero] at h3
    exact h3.symm) h1
  have hwx' : F.X 1 w = 0 := hwx
  -- vectors killed by `Y_{c+1}` lie in `hw`
  have hY : ∀ c < p, ∀ w, F.X 1 w = 0 → F.h w = (c : k) • w → F.Y (c + 1) w = 0 → w ∈ F.hw p c := by
    intro c _ w h1 h2 h3
    refine ⟨h1, h2, fun i hi hi' => ?_⟩
    have h := hF.Y_mul (i - (c + 1)) (c + 1) w
    rw [h3, map_zero, Nat.sub_add_cancel hi] at h
    exact (smul_eq_zero.1 h.symm).resolve_left (choose_ne_zero k p hp hi' (by omega))
  by_cases h3 : F.Y (c + 1) w = 0
  · exact ⟨c, hc, w, hwU, hw0, hY c hc w hwx' hwh h3⟩
  by_cases h4 : c + 1 = p
  · exact ⟨c, hc, w, hwU, hw0, hwx', hwh, fun i hi hi' => by omega⟩
  refine ⟨p - 2 - c, by omega, F.Y (c + 1) w, (hU _ (by omega) w hwU).2, h3, hY _ (by omega) _ ?_ ?_ ?_⟩
  · rw [hF.X_one_Y hwx' hwh c (by omega), sub_self, zero_smul]
  · rw [hF.h_Y, hwh, map_smul, ← sub_smul]
    congr 1
    have : ((p - 2 - c + (c + 2) : ℕ) : k) = 0 := by
      rw [show p - 2 - c + (c + 2) = p by omega, CharP.cast_eq_zero]
    push_cast at this ⊢
    linear_combination -this
  · rw [hF.Y_mul, show p - 2 - c + 1 + (c + 1) = p by omega,
      (CharP.cast_eq_zero_iff k p _).2 (Nat.Prime.dvd_choose_self hp (by omega) (by omega)), zero_smul]

/-! ### Semisimple families -/

section semisimple
variable (hF : Lev p q F) [CharP k p] (hp : p.Prime)
include hF hp

theorem stab_gen_hw : F.Stab q (F.gen p (F.hw p)) :=
  hF.stab_gen hp (fun _ _ => le_rfl) fun _ hc _ hn _ hv => ⟨hF.X_mem_hw hp hn hv, hF.Y_mem_hw hp hc hn hv⟩

theorem span_eq_top (hS : F.HasStableComplements q) : F.gen p (F.hw p) = ⊤ := by
  obtain ⟨W', hW', hc⟩ := hS _ (hF.stab_gen_hw hp)
  by_cases h : W' = ⊥
  · have := hc.sup_eq_top; rwa [h, sup_bot_eq] at this
  obtain ⟨c, hc', v, hv, hv0, hv'⟩ := hF.exists_hw hp W' hW' h
  have : v ∈ F.gen p (F.hw p) := by
    have := OperatorFamily.mem_gen (F := F) hc' (Nat.zero_le c) hv'
    rwa [hF.Y_zero] at this
  exact absurd (Submodule.disjoint_def.1 hc.disjoint v this hv) hv0

/-- In a semisimple family, `ker X₁` meets the image of `Y₁` in zero. -/
theorem ker_inf_range (hS : F.HasStableComplements q) (r : V) (hr : F.X 1 (F.Y 1 r) = 0) : F.Y 1 r = 0 := by
  have hr' : r ∈ F.gen p (F.hw p) := hF.span_eq_top hp hS ▸ Submodule.mem_top
  obtain ⟨v, h1, h2, rfl⟩ := hr'
  have hp0 : ((p - 1 : ℕ) : k) + 1 = 0 := by
    have : ((p - 1 + 1 : ℕ) : k) = 0 := by rw [Nat.sub_add_cancel hp.pos, CharP.cast_eq_zero]
    exact_mod_cast this
  -- `X₁ Y₁ Yᵢ v = (i + 1) (c - i) Yᵢ v`
  have e1 : F.X 1 (F.Y 1 (∑ z ∈ Finset.range p ×ˢ Finset.range p, F.Y z.2 (v z.1 z.2))) =
      ∑ z ∈ Finset.range p ×ˢ Finset.range p, F.Y z.2 ((fun c i : ℕ => (((i : k) + 1) * (c - i)) • v c i) z.1 z.2) := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    simp only [Finset.mem_product, Finset.mem_range] at hz
    have hle := hF.le
    rw [hF.Y_one_Y, map_smul, map_smul]
    rcases (by omega : z.2 + 1 < p ∨ z.2 = p - 1) with h6 | h6
    · rw [hF.X_one_Y (h1 z.1 z.2).1 (h1 z.1 z.2).2.1 _ (by omega), smul_smul]
    · rw [h6, hp0, zero_mul, zero_smul, zero_smul]
  rw [e1] at hr
  have h3 := hF.mem_of_gen_mem hp ⊥ (by intro u hu; simp_all) (fun c i : ℕ => (((i : k) + 1) * (c - i)) • v c i)
    (fun c _ i => Submodule.smul_mem _ _ (h1 c i)) (fun c i h => by rw [h2 c i h, smul_zero])
    (by rw [hr]; exact zero_mem _)
  rw [map_sum]
  refine Finset.sum_eq_zero fun z hz => ?_
  simp only [Finset.mem_product, Finset.mem_range] at hz
  rw [hF.Y_one_Y]
  have h4 := h3 z.1 hz.1 z.2 hz.2
  rw [Submodule.mem_bot, smul_eq_zero, mul_eq_zero] at h4
  rcases h4 with (h4 | h4) | h4
  · rw [h4, zero_smul]
  · have h5 : z.1 = z.2 := cast_inj_of_lt k p hz.1 hz.2 (sub_eq_zero.1 h4)
    rcases (by omega : z.2 + 1 < p ∨ z.2 = p - 1) with h6 | h6
    · rw [(h1 z.1 z.2).2.2 (z.2 + 1) (by omega) h6, smul_zero]
    · rw [h6, hp0, zero_smul]
  · rw [h4, map_zero, smul_zero]

end semisimple

end Lev

/-! ### The operators on the highest weight vectors -/

/-- The restriction of an operator to a subspace, and zero if the subspace is not stable. -/
noncomputable def rest {V : Type*} [AddCommGroup V] [Module k V] (M : Submodule k V) (T : V →ₗ[k] V) : M →ₗ[k] M :=
  open Classical in if h : ∀ v ∈ M, T v ∈ M then T.restrict h else 0

theorem coe_rest {V : Type*} [AddCommGroup V] [Module k V] {M : Submodule k V} {T : V →ₗ[k] V} (h : ∀ v ∈ M, T v ∈ M) (v : M) :
    (rest M T v : V) = T v := by
  rw [rest, dite_eq_left h]; rfl

/-- The operators `X_{pn}`, `Y_{pn}` on `hw F p c`. -/
noncomputable def OperatorFamily.shift {V : Type*} [AddCommGroup V] [Module k V] (F : OperatorFamily k V) (p c : ℕ) : OperatorFamily k (F.hw p c) where
  X n := rest _ (F.X (p * n))
  Y n := rest _ (F.Y (p * n))

namespace Lev
variable {V : Type*} [AddCommGroup V] [Module k V] {p q : ℕ} {F : OperatorFamily k V} (hF : Lev p (p * q) F) [CharP k p] (hp : p.Prime)
include hF hp

theorem coe_shift_X (c : ℕ) {n : ℕ} (hn : n < q) (v : F.hw p c) : ((F.shift p c).X n v : V) = F.X (p * n) v :=
  coe_rest (fun _ hv => hF.X_mem_hw hp (Nat.mul_lt_mul_of_pos_left hn hp.pos) hv) v

theorem coe_shift_Y {c : ℕ} (hc : c < p) {n : ℕ} (hn : n < q) (v : F.hw p c) : ((F.shift p c).Y n v : V) = F.Y (p * n) v :=
  coe_rest (fun _ hv => hF.Y_mem_hw hp hc (Nat.mul_lt_mul_of_pos_left hn hp.pos) hv) v

/-- If `F` is semisimple then so are the families of highest weight vectors. -/
theorem ss_shift (hS : F.HasStableComplements (p * q)) {c : ℕ} (hc : c < p) : (F.shift p c).HasStableComplements q := by
  refine OperatorFamily.ss_of_proj fun U hU => ?_
  classical
  let A : ℕ → Submodule k V := fun c' => if c' = c then U.map (F.hw p c).subtype else ⊥
  have hAc : A c = U.map (F.hw p c).subtype := ite_eq_left rfl
  have hA : ∀ c', A c' ≤ F.hw p c' := fun c' => by
    by_cases h : c' = c
    · subst h; rw [hAc]; rintro _ ⟨u, -, rfl⟩; exact u.2
    · rw [show A c' = ⊥ from ite_eq_right h]; exact bot_le
  have hst := hF.stab_gen hp (A := A) (fun c' _ => hA c') (fun c' hc' n hn v hv => by
    have hn := Nat.lt_of_mul_lt_mul_left hn
    by_cases h : c' = c
    · subst h
      rw [hAc] at hv ⊢
      obtain ⟨u, hu, rfl⟩ := hv
      exact ⟨⟨_, (hU n hn u hu).1, hF.coe_shift_X hp _ hn u⟩, ⟨_, (hU n hn u hu).2, hF.coe_shift_Y hp hc hn u⟩⟩
    · rw [show A c' = ⊥ from ite_eq_right h, Submodule.mem_bot] at hv ⊢
      rw [hv, map_zero, map_zero]; simp)
  obtain ⟨π, h1, h2, h3⟩ := hS.exists_proj hst
  have hle := hF.le
  have h1q : 1 < p * q := lt_of_lt_of_le hp.one_lt hle
  have hh : ∀ v, π (F.h v) = F.h (π v) := fun v => by
    rw [OperatorFamily.h_apply, OperatorFamily.h_apply, map_sub, (h1 _ h1q _).1, (h1 _ h1q _).2, (h1 _ h1q _).2, (h1 _ h1q _).1]
  have hhw : ∀ v ∈ F.hw p c, π v ∈ F.hw p c := fun v hv =>
    ⟨by rw [← (h1 _ h1q _).1, hv.1, map_zero], by rw [← hh, hv.2.1, map_smul], fun i hi hi' => by
      rw [← (h1 _ (by omega) _).2, hv.2.2 i hi hi', map_zero]⟩
  -- a highest weight vector in `gen A` lies in `U`
  have hU' : ∀ u ∈ F.hw p c, u ∈ F.gen p A → u ∈ U.map (F.hw p c).subtype := by
    rintro u hu ⟨v, hv1, hv2, hv3⟩
    have h := hF.mem_of_gen_mem hp ⊥ (by intro u hu; simp_all)
      (fun c' i => v c' i - if (c', i) = (c, 0) then u else 0)
      (fun c' _ i => by
        refine sub_mem (hA _ (hv1 c' i)) ?_
        split_ifs with h
        · have h' : c' = c := congrArg Prod.fst h
          rw [h']; exact hu
        · exact zero_mem _)
      (fun c' i h => by
        rw [hv2 c' i h, ite_eq_right, sub_zero]
        rintro h'; have := (Prod.ext_iff.1 h').2; dsimp only at this; omega)
      (by
        simp only [map_sub, Finset.sum_sub_distrib]
        rw [← hv3, Finset.sum_eq_single (c, 0)]
        · simp [hF.Y_zero]
        · intro z _ hz; rw [ite_eq_right hz, map_zero]
        · intro h; simp only [Finset.mem_product, Finset.mem_range] at h; exact absurd ⟨hc, hp.pos⟩ h) c hc 0 hp.pos
    rw [Submodule.mem_bot, ite_eq_left rfl, sub_eq_zero] at h
    rw [← h, ← hAc]; exact hv1 c 0
  have hres : ∀ v, (π.restrict hhw v : V) = π v := fun _ => rfl
  refine ⟨π.restrict hhw, fun n hn v => ⟨Subtype.ext ?_, Subtype.ext ?_⟩, fun v => ?_, fun v hv => Subtype.ext ?_⟩
  · rw [hres, hF.coe_shift_X hp _ hn, hF.coe_shift_X hp _ hn, (h1 _ (Nat.mul_lt_mul_of_pos_left hn hp.pos) _).1]; rfl
  · rw [hres, hF.coe_shift_Y hp hc hn, hF.coe_shift_Y hp hc hn, (h1 _ (Nat.mul_lt_mul_of_pos_left hn hp.pos) _).2]; rfl
  · obtain ⟨u, hu, h⟩ := hU' _ (hhw v v.2) (h2 v)
    have : u = π.restrict hhw v := Subtype.ext h
    rwa [← this]
  · rw [hres]
    refine h3 _ ?_
    have := OperatorFamily.mem_gen (F := F) (A := A) hc (Nat.zero_le c) (a := v) (by rw [hAc]; exact ⟨v, hv, rfl⟩)
    rwa [hF.Y_zero] at this

/-- `F` is semisimple if it is spanned by the vectors `Yᵢ v` and the families of highest weight vectors are semisimple. -/
theorem ss_of_shift (hg : F.gen p (F.hw p) = ⊤) (hS : ∀ c < p, (F.shift p c).HasStableComplements q) : F.HasStableComplements (p * q) := by
  intro Q hQ
  have hle := hF.le
  have h1 : ∀ c < p, ∃ U : Submodule k (F.hw p c), (F.shift p c).Stab q U ∧ IsCompl (Q.comap (F.hw p c).subtype) U := fun c hc =>
    hS c hc _ fun n hn v hv => by
      refine ⟨?_, ?_⟩
      · rw [Submodule.mem_comap, Submodule.subtype_apply, hF.coe_shift_X hp _ hn]; exact (hQ _ (Nat.mul_lt_mul_of_pos_left hn hp.pos) _ hv).1
      · rw [Submodule.mem_comap, Submodule.subtype_apply, hF.coe_shift_Y hp hc hn]; exact (hQ _ (Nat.mul_lt_mul_of_pos_left hn hp.pos) _ hv).2
  choose! U hU hUc using h1
  let A : ℕ → Submodule k V := fun c => (U c).map (F.hw p c).subtype
  refine ⟨F.gen p A, hF.stab_gen hp (fun c _ => ?_) (fun c hc n hn v hv => ?_), ?_, ?_⟩
  · rintro _ ⟨u, -, rfl⟩; exact u.2
  · have hn := Nat.lt_of_mul_lt_mul_left hn
    obtain ⟨u, hu, rfl⟩ := hv
    exact ⟨⟨_, (hU c hc n hn u hu).1, hF.coe_shift_X hp _ hn u⟩, ⟨_, (hU c hc n hn u hu).2, hF.coe_shift_Y hp hc hn u⟩⟩
  · rw [Submodule.disjoint_def]
    rintro _ hx ⟨v, hv1, hv2, rfl⟩
    refine Finset.sum_eq_zero fun z hz => ?_
    simp only [Finset.mem_product, Finset.mem_range] at hz
    have h := hF.mem_of_gen_mem hp Q (fun u hu n hn => hQ n (by omega) u hu) v (fun c _ i => by
      obtain ⟨u, -, h⟩ := hv1 c i; rw [← h]; exact u.2) hv2 hx z.1 hz.1 z.2 hz.2
    obtain ⟨u, hu, h'⟩ := hv1 z.1 z.2
    rw [← h'] at h ⊢
    have : u = 0 := Submodule.disjoint_def.1 (hUc z.1 hz.1).disjoint u h hu
    rw [this, map_zero, map_zero]
  · rw [codisjoint_iff, eq_top_iff, ← hg]
    refine OperatorFamily.gen_le fun c hc i hi a ha => ?_
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 ((hUc c hc).sup_eq_top ▸ Submodule.mem_top : (⟨a, ha⟩ : F.hw p c) ∈ _)
    have : a = x.1 + y.1 := (congrArg Subtype.val hxy).symm
    rw [this, map_add]
    exact Submodule.add_mem_sup (hQ _ (by omega) _ hx).2 (OperatorFamily.mem_gen hc hi ⟨y, hy, rfl⟩)

end Lev
end SL2Family
