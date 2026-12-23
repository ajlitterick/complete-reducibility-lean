/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.MatrixGroup.DynamicBlocks
import AlgGroups.Structure.Classical.SymplecticReductive
import AlgGroups.Structure.Classical.OrthogonalMaxTorus

/-!
# Parabolics and Levis of isotropic flags in `Sp°`, `SO_{2n}`, `SO_{2n+1}`

For `0 ≤ m ≤ n` let `λ_m = (1^m, 0^{n-m}, 0^{n-m}, (-1)^m)` be the cocharacter `t ↦ diag(t^{ν_a})` of
the diagonal torus, with `ν (inl i) = 1`, `ν (inr i) = -1` for `i < m` and `ν a = 0` otherwise
(`ν none = 0` in type `B`). Then `V = U ⊕ W ⊕ U*` with `U = ⟨e_{inl i} : i < m⟩` (weight `1`),
`U* = ⟨e_{inr i} : i < m⟩` (weight `-1`), `W` the rest (weight `0`).

* Generic matrix lemmas: `levelGE k ν c = {v | v_a = 0 whenever ν a < c}` and
  `levelEq k ν c = {v | v_a = 0 whenever ν a ≠ c}`; entrywise conditions `M_ab = 0` are equivalent to
  stability of these subspaces (`mulVec_levelGE_iff`, `mulVec_levelEq_iff`).
* `parabolic_iff_levels`, `levi_iff_levels`: for a `k`-point `x` of `G = GL_n/J` (`J` below the
  weight torus), `x ∈ P_λ(G)(k)` iff the matrix `ptMat J x` stabilises `U = levelGE ν 1` and
  `U⊥ = levelGE ν 0`, and `x ∈ L_λ(G)(k)` iff it stabilises `U`, `W`, `U*`.
* `spFlagCochar`, `soDFlagCochar`, `soBFlagCochar`: the cocharacters of `Sp°`, `SO_{2n}`,
  `SO_{2n+1}`, with the corresponding `sp_/soD_/soB_parabolic_iff`, `..._levi_iff`.
* `U` is totally isotropic/singular and `U⊥ = levelGE ν 0` is its orthogonal (`flag_isotropic_sp`,
  `mem_levelGE_zero_sp_iff`, and the `D`, `B` analogues).
* Levi blocks: a Levi point's matrix `M` preserves `W` and acts isometrically on it
  (`sp_levi_isometry`, `soD_levi_isometry`, `soB_levi_isometry`), and the `U*` block is the inverse
  transpose of the `U` block: `∑_p M_{inl p, inl i} M_{inr p, inr j} = δ_ij` for `i, j < m`
  (`sp_levi_dual`, `soD_levi_dual`, `soB_levi_dual`).

The converse inclusion `GL(U) × Isom(W) ↪ L_λ` needs connectedness of `Sp`, `SO(W)`; not done here.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct Matrix MonoidalCategory MonObj
open ClassicalForms

universe u

namespace AlgebraicGeometry
namespace GroupScheme
namespace FlagParabolics

section Levels

variable (k : Type*) [Field k] {n : Type} [Fintype n] [DecidableEq n]

/-- `{v | v_a = 0 whenever ν a < c}`: the sum of the weight spaces of weight `≥ c`. -/
def levelGE (ν : n → ℤ) (c : ℤ) : Submodule k (n → k) where
  carrier := {v | ∀ a, ν a < c → v a = 0}
  add_mem' := fun {u v} hu hv a ha => by simp [hu a ha, hv a ha]
  zero_mem' := fun a _ => rfl
  smul_mem' := fun r v hv a ha => by simp [hv a ha]

/-- `{v | v_a = 0 whenever ν a ≠ c}`: the weight space of weight `c`. -/
def levelEq (ν : n → ℤ) (c : ℤ) : Submodule k (n → k) where
  carrier := {v | ∀ a, ν a ≠ c → v a = 0}
  add_mem' := fun {u v} hu hv a ha => by simp [hu a ha, hv a ha]
  zero_mem' := fun a _ => rfl
  smul_mem' := fun r v hv a ha => by simp [hv a ha]

variable {k}

omit [Fintype n] [DecidableEq n] in
lemma mem_levelGE {ν : n → ℤ} {c : ℤ} {v : n → k} :
    v ∈ levelGE k ν c ↔ ∀ a, ν a < c → v a = 0 := Iff.rfl

omit [Fintype n] [DecidableEq n] in
lemma mem_levelEq {ν : n → ℤ} {c : ℤ} {v : n → k} :
    v ∈ levelEq k ν c ↔ ∀ a, ν a ≠ c → v a = 0 := Iff.rfl

lemma mulVec_levelGE_iff (ν : n → ℤ) (S : Set ℤ) (hS : ∀ a b, ν a < ν b → ν b ∈ S)
    (M : Matrix n n k) :
    (∀ c ∈ S, ∀ v ∈ levelGE k ν c, M.mulVec v ∈ levelGE k ν c) ↔
      ∀ a b, ν a < ν b → M a b = 0 := by
  constructor
  · intro h a b hab
    have hv : (Pi.single b (1 : k) : n → k) ∈ levelGE k ν (ν b) := by
      rw [mem_levelGE]
      intro a' ha'
      have : a' ≠ b := fun e => by subst e; omega
      simp [this]
    have := (mem_levelGE).1 (h (ν b) (hS a b hab) _ hv) a hab
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
  · intro h c _ v hv
    rw [mem_levelGE]
    intro a ha
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : ν b < c
    · rw [(mem_levelGE).1 hv b hb, mul_zero]
    · rw [h a b (by omega), zero_mul]

lemma mulVec_levelEq_iff (ν : n → ℤ) (S : Set ℤ) (hS : ∀ b, ν b ∈ S) (M : Matrix n n k) :
    (∀ c ∈ S, ∀ v ∈ levelEq k ν c, M.mulVec v ∈ levelEq k ν c) ↔
      ∀ a b, ν a ≠ ν b → M a b = 0 := by
  constructor
  · intro h a b hab
    have hv : (Pi.single b (1 : k) : n → k) ∈ levelEq k ν (ν b) := by
      rw [mem_levelEq]
      intro a' ha'
      have : a' ≠ b := fun e => by subst e; exact ha' rfl
      simp [this]
    have := (mem_levelEq).1 (h (ν b) (hS b) _ hv) a hab
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
  · intro h c _ v hv
    rw [mem_levelEq]
    intro a ha
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : ν b = c
    · rw [h a b (by omega), zero_mul]
    · rw [(mem_levelEq).1 hv b hb, mul_zero]

end Levels

section Bridge

variable {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]

/-- The `k`-point of `GL_n` underlying a `k`-point of `GL_n / J`. -/
noncomputable def liftPt (J : Ideal (GLHopf k n)) (x : WithConv ((GLHopf k n ⧸ J) →ₐ[k] k)) :
    WithConv (GLHopf k n →ₐ[k] k) :=
  WithConv.toConv (x.ofConv.comp (Ideal.Quotient.mkₐ k J))

lemma killsIdeal_liftPt (J : Ideal (GLHopf k n)) (x : WithConv ((GLHopf k n ⧸ J) →ₐ[k] k)) :
    KillsIdeal k (GLHopf k n) J (liftPt J x) := by
  intro a ha
  change x.ofConv (Ideal.Quotient.mk J a) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]

/-- The matrix `(x(X_ab))` of a `k`-point `x` of `GL_n / J`. -/
noncomputable def ptMat (J : Ideal (GLHopf k n)) (x : WithConv ((GLHopf k n ⧸ J) →ₐ[k] k)) :
    Matrix n n k :=
  Matrix.of fun a b => x.ofConv (Ideal.Quotient.mk J (glX k n a b))

/-- The point of `GL_n(k)` underlying a point of `GL_n / J`. -/
noncomputable def ptGL (J : Ideal (GLHopf k n)) (x : WithConv ((GLHopf k n ⧸ J) →ₐ[k] k)) :
    Matrix.GeneralLinearGroup n k :=
  GLHopf.pointsEquiv k k n (liftPt J x)

lemma ptGL_coe (J : Ideal (GLHopf k n)) (x : WithConv ((GLHopf k n ⧸ J) →ₐ[k] k)) :
    ((ptGL J x : Matrix.GeneralLinearGroup n k) : Matrix n n k) = ptMat J x := rfl

lemma glPoint_ptGL [IsAlgClosed k] (J : Ideal (GLHopf k n))
    (x : WithConv ((GLHopf k n ⧸ J) →ₐ[k] k)) :
    GLHopf.glPoint (ptGL J x) = liftPt J x :=
  (GLHopf.pointsEquiv k k n).symm_apply_apply _

end Bridge

section Generic

variable {k : Type u} [Field k] [IsAlgClosed k] {n : Type} [Fintype n] [DecidableEq n] {r : ℕ}
  {w : n → (Fin r → ℤ)} (y : Fin r → ℤ) (ν : n → ℤ)
  (hν : ∀ i, ν i = ∑ l, y l * w i l) (J : Ideal (GLHopf k n)) [J.IsHopfIdeal k]
  (hJ : J ≤ wtTorusIdeal.{u} k w)
  (hrange : ∀ a, -1 ≤ ν a ∧ ν a ≤ 1)
  (x : WithConv ((GLHopf k n ⧸ J) →ₐ[k] k))

include hν hJ

/-- The entries of a Levi point: `x(X_ab) = 0` whenever `ν a ≠ ν b`. -/
theorem levi_entries_iff :
    KillsIdeal k (GLHopf k n ⧸ J)
        (dynamicLeviIdeal k (GLHopf k n ⧸ J) (cocharOfWeightsWt y ν hν J hJ)) x ↔
      ∀ a b, ν a ≠ ν b → ptMat J x a b = 0 :=
  killsIdeal_dynamicLeviIdeal_wt_iff y ν hν J hJ x

include hrange

/-- `P_λ(G)(k)` for `λ = diag(t^{ν_a})` with `ν_a ∈ {-1,0,1}`: the matrix of `x` stabilises
`U = levelGE ν 1` and `U⊥ = levelGE ν 0`. -/
theorem parabolic_iff_levels :
    KillsIdeal k (GLHopf k n ⧸ J)
        (dynamicParabolicIdeal k (GLHopf k n ⧸ J) (cocharOfWeightsWt y ν hν J hJ)) x ↔
      (∀ v ∈ levelGE k ν 1, (ptMat J x).mulVec v ∈ levelGE k ν 1) ∧
        ∀ v ∈ levelGE k ν 0, (ptMat J x).mulVec v ∈ levelGE k ν 0 := by
  rw [killsIdeal_dynamicParabolicIdeal_wt_iff y ν hν J hJ x]
  have hS : ∀ a b, ν a < ν b → ν b ∈ ({0, 1} : Set ℤ) := by
    intro a b hab
    have := hrange a; have := hrange b
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  change (∀ a b, ν a < ν b → ptMat J x a b = 0) ↔ _
  rw [← mulVec_levelGE_iff ν {0, 1} hS (ptMat J x)]
  constructor
  · intro h
    exact ⟨fun v hv => h 1 (by simp) v hv, fun v hv => h 0 (by simp) v hv⟩
  · rintro ⟨h1, h0⟩ c hc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl
    · exact h0
    · exact h1

/-- `L_λ(G)(k)`: the matrix of `x` stabilises `U`, `W`, `U*`. -/
theorem levi_iff_levels :
    KillsIdeal k (GLHopf k n ⧸ J)
        (dynamicLeviIdeal k (GLHopf k n ⧸ J) (cocharOfWeightsWt y ν hν J hJ)) x ↔
      (∀ v ∈ levelEq k ν 1, (ptMat J x).mulVec v ∈ levelEq k ν 1) ∧
      (∀ v ∈ levelEq k ν 0, (ptMat J x).mulVec v ∈ levelEq k ν 0) ∧
        ∀ v ∈ levelEq k ν (-1), (ptMat J x).mulVec v ∈ levelEq k ν (-1) := by
  rw [killsIdeal_dynamicLeviIdeal_wt_iff y ν hν J hJ x]
  have hS : ∀ b, ν b ∈ ({1, 0, -1} : Set ℤ) := by
    intro b
    have := hrange b
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  change (∀ a b, ν a ≠ ν b → ptMat J x a b = 0) ↔ _
  rw [← mulVec_levelEq_iff ν {1, 0, -1} hS (ptMat J x)]
  constructor
  · intro h
    exact ⟨h 1 (by simp), h 0 (by simp), h (-1) (by simp)⟩
  · rintro ⟨h1, h0, h2⟩ c hc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl | rfl
    · exact h1
    · exact h0
    · exact h2

end Generic

section Weights

/-- `ν_i = 1` for `i < m`, `0` otherwise: the cocharacter `y` of the torus `(t_1, …, t_n)`. -/
def flagWt (n m : ℕ) : Fin n → ℤ := fun i => if (i : ℕ) < m then 1 else 0

/-- The weights of `λ_m` on `k^{n ⊕ n}`: `inl i ↦ ν_i`, `inr i ↦ -ν_i`. -/
def flagNuD (n m : ℕ) : Fin n ⊕ Fin n → ℤ := Sum.elim (flagWt n m) fun i => - flagWt n m i

/-- The weights of `λ_m` on `k^{1 + n + n}`: `none ↦ 0`. -/
def flagNuB (n m : ℕ) : Option (Fin n ⊕ Fin n) → ℤ
  | none => 0
  | some a => flagNuD n m a

variable (n m : ℕ)

@[simp] lemma flagNuD_inl (i : Fin n) : flagNuD n m (Sum.inl i) = flagWt n m i := rfl
@[simp] lemma flagNuD_inr (i : Fin n) : flagNuD n m (Sum.inr i) = - flagWt n m i := rfl
@[simp] lemma flagNuB_none : flagNuB n m none = 0 := rfl
@[simp] lemma flagNuB_some (a : Fin n ⊕ Fin n) : flagNuB n m (some a) = flagNuD n m a := rfl

lemma flagWt_of_lt (i : Fin n) (h : (i : ℕ) < m) : flagWt n m i = 1 := by simp [flagWt, h]
lemma flagWt_of_ge (i : Fin n) (h : ¬ (i : ℕ) < m) : flagWt n m i = 0 := by simp [flagWt, h]
lemma flagWt_range (i : Fin n) : flagWt n m i = 0 ∨ flagWt n m i = 1 := by
  unfold flagWt; split_ifs <;> simp

lemma flagNuD_range (a : Fin n ⊕ Fin n) : -1 ≤ flagNuD n m a ∧ flagNuD n m a ≤ 1 := by
  rcases a with i | i <;> rcases flagWt_range n m i with h | h <;> simp [h]

lemma flagNuB_range (a : Option (Fin n ⊕ Fin n)) : -1 ≤ flagNuB n m a ∧ flagNuB n m a ≤ 1 := by
  rcases a with _ | a
  · simp
  · exact flagNuD_range n m a

lemma flagNuD_eq_sum (w : Fin n ⊕ Fin n → Fin n → ℤ)
    (h1 : ∀ i, w (Sum.inl i) = ClassicalRoots.eps i)
    (h2 : ∀ i, w (Sum.inr i) = - ClassicalRoots.eps i) (a : Fin n ⊕ Fin n) :
    flagNuD n m a = ∑ l, flagWt n m l * w a l := by
  rcases a with i | i
  · simp [h1, ClassicalRoots.eps, Pi.single_apply]
  · simp [h2, ClassicalRoots.eps, Pi.single_apply]

lemma flagNuB_eq_sum (w : Option (Fin n ⊕ Fin n) → Fin n → ℤ)
    (h0 : w none = 0)
    (h1 : ∀ i, w (some (Sum.inl i)) = ClassicalRoots.eps i)
    (h2 : ∀ i, w (some (Sum.inr i)) = - ClassicalRoots.eps i) (a : Option (Fin n ⊕ Fin n)) :
    flagNuB n m a = ∑ l, flagWt n m l * w a l := by
  rcases a with _ | a
  · simp [h0]
  · exact flagNuD_eq_sum n m (fun b => w (some b)) h1 h2 a

end Weights

section Forms

open QuadraticMap ClassicalForms

variable {k : Type*} [Field k] (n m : ℕ)

lemma levelGE_one_inr {u : Fin n ⊕ Fin n → k} (hu : u ∈ levelGE k (flagNuD n m) 1) (i : Fin n) :
    u (Sum.inr i) = 0 := by
  refine (mem_levelGE).1 hu _ ?_
  rcases flagWt_range n m i with h | h <;> simp [h]

lemma levelGE_one_inl_of_ge {u : Fin n ⊕ Fin n → k} (hu : u ∈ levelGE k (flagNuD n m) 1)
    (i : Fin n) (hi : ¬ (i : ℕ) < m) : u (Sum.inl i) = 0 := by
  refine (mem_levelGE).1 hu _ ?_
  simp [flagWt_of_ge n m i hi]

lemma levelGE_zero_inr_of_lt {v : Fin n ⊕ Fin n → k} (hv : v ∈ levelGE k (flagNuD n m) 0)
    (i : Fin n) (hi : (i : ℕ) < m) : v (Sum.inr i) = 0 := by
  refine (mem_levelGE).1 hv _ ?_
  simp [flagWt_of_lt n m i hi]

lemma single_inl_mem_levelGE_one (i : Fin n) (hi : (i : ℕ) < m) :
    (Pi.single (Sum.inl i) (1 : k) : Fin n ⊕ Fin n → k) ∈ levelGE k (flagNuD n m) 1 := by
  rw [mem_levelGE]
  intro a ha
  have : a ≠ Sum.inl i := fun e => by subst e; simp [flagWt_of_lt n m i hi] at ha
  simp [this]

lemma mem_levelGE_zero_of {v : Fin n ⊕ Fin n → k}
    (h : ∀ i : Fin n, (i : ℕ) < m → v (Sum.inr i) = 0) : v ∈ levelGE k (flagNuD n m) 0 := by
  rw [mem_levelGE]
  rintro (i | i) ha
  · simp [flagWt] at ha; split_ifs at ha <;> omega
  · by_cases hi : (i : ℕ) < m
    · exact h i hi
    · simp [flagWt_of_ge n m i hi] at ha

lemma omega_eq (v w : Fin n ⊕ Fin n → k) :
    ωStd (Fin n) k v w = ∑ i, (v (Sum.inr i) * w (Sum.inl i) - v (Sum.inl i) * w (Sum.inr i)) := by
  simp [ωStd_apply, Matrix.J, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.fromBlocks, Finset.sum_sub_distrib, Matrix.one_apply, mul_comm]
  ring

/-- `U = ⟨e_i : i < m⟩` is totally isotropic for `ω`. -/
theorem flag_isotropic_sp {u u' : Fin n ⊕ Fin n → k} (hu : u ∈ levelGE k (flagNuD n m) 1)
    (hu' : u' ∈ levelGE k (flagNuD n m) 1) : ωStd (Fin n) k u u' = 0 := by
  rw [omega_eq]
  exact Finset.sum_eq_zero fun i _ => by
    rw [levelGE_one_inr n m hu i, levelGE_one_inr n m hu' i]; ring

/-- `U⊥ = levelGE ν 0`: the `ω`-orthogonal of `U`. -/
theorem mem_levelGE_zero_sp_iff (v : Fin n ⊕ Fin n → k) :
    v ∈ levelGE k (flagNuD n m) 0 ↔
      ∀ u ∈ levelGE k (flagNuD n m) 1, ωStd (Fin n) k u v = 0 := by
  constructor
  · intro hv u hu
    rw [omega_eq]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [levelGE_one_inr n m hu i]
    by_cases hi : (i : ℕ) < m
    · rw [levelGE_zero_inr_of_lt n m hv i hi]; ring
    · rw [levelGE_one_inl_of_ge n m hu i hi]; ring
  · intro h
    refine mem_levelGE_zero_of n m fun i hi => ?_
    have := h _ (single_inl_mem_levelGE_one n m i hi)
    rw [omega_eq] at this
    simpa [Pi.single_apply] using this

/-- `U` is totally singular for `q_D`. -/
theorem flag_singular_D {u : Fin n ⊕ Fin n → k} (hu : u ∈ levelGE k (flagNuD n m) 1) :
    qD (Fin n) k u = 0 := by
  rw [qD_apply]
  exact Finset.sum_eq_zero fun i _ => by rw [levelGE_one_inr n m hu i, mul_zero]

theorem flag_isotropic_D {u u' : Fin n ⊕ Fin n → k} (hu : u ∈ levelGE k (flagNuD n m) 1)
    (hu' : u' ∈ levelGE k (flagNuD n m) 1) : polar (qD (Fin n) k) u u' = 0 := by
  rw [polar_qD]
  exact Finset.sum_eq_zero fun i _ => by
    rw [levelGE_one_inr n m hu i, levelGE_one_inr n m hu' i]; ring

theorem mem_levelGE_zero_D_iff (v : Fin n ⊕ Fin n → k) :
    v ∈ levelGE k (flagNuD n m) 0 ↔
      ∀ u ∈ levelGE k (flagNuD n m) 1, polar (qD (Fin n) k) u v = 0 := by
  constructor
  · intro hv u hu
    rw [polar_qD]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [levelGE_one_inr n m hu i]
    by_cases hi : (i : ℕ) < m
    · rw [levelGE_zero_inr_of_lt n m hv i hi]; ring
    · rw [levelGE_one_inl_of_ge n m hu i hi]; ring
  · intro h
    refine mem_levelGE_zero_of n m fun i hi => ?_
    have := h _ (single_inl_mem_levelGE_one n m i hi)
    rw [polar_qD] at this
    simpa [Pi.single_apply] using this

end Forms

section FormsB

open QuadraticMap ClassicalForms

variable {k : Type*} [Field k] (n m : ℕ)

lemma levelGE_one_none {u : Option (Fin n ⊕ Fin n) → k} (hu : u ∈ levelGE k (flagNuB n m) 1) :
    u none = 0 :=
  (mem_levelGE).1 hu _ (by simp)

lemma levelGE_one_some_inr {u : Option (Fin n ⊕ Fin n) → k} (hu : u ∈ levelGE k (flagNuB n m) 1)
    (i : Fin n) : u (some (Sum.inr i)) = 0 := by
  refine (mem_levelGE).1 hu _ ?_
  rcases flagWt_range n m i with h | h <;> simp [h]

lemma levelGE_one_some_inl_of_ge {u : Option (Fin n ⊕ Fin n) → k}
    (hu : u ∈ levelGE k (flagNuB n m) 1) (i : Fin n) (hi : ¬ (i : ℕ) < m) :
    u (some (Sum.inl i)) = 0 := by
  refine (mem_levelGE).1 hu _ ?_
  simp [flagWt_of_ge n m i hi]

lemma single_some_inl_mem_levelGE_one (i : Fin n) (hi : (i : ℕ) < m) :
    (Pi.single (some (Sum.inl i)) (1 : k) : Option (Fin n ⊕ Fin n) → k) ∈
      levelGE k (flagNuB n m) 1 := by
  rw [mem_levelGE]
  intro a ha
  have : a ≠ some (Sum.inl i) := fun e => by subst e; simp [flagWt_of_lt n m i hi] at ha
  simp [this]

lemma mem_levelGE_zero_of_B {v : Option (Fin n ⊕ Fin n) → k}
    (h : ∀ i : Fin n, (i : ℕ) < m → v (some (Sum.inr i)) = 0) :
    v ∈ levelGE k (flagNuB n m) 0 := by
  rw [mem_levelGE]
  rintro (_ | (i | i)) ha
  · simp at ha
  · simp [flagWt] at ha; split_ifs at ha <;> omega
  · by_cases hi : (i : ℕ) < m
    · exact h i hi
    · simp [flagWt_of_ge n m i hi] at ha

theorem flag_singular_B {u : Option (Fin n ⊕ Fin n) → k} (hu : u ∈ levelGE k (flagNuB n m) 1) :
    qB (Fin n) k u = 0 := by
  rw [qB_apply, levelGE_one_none n m hu]
  simp [levelGE_one_some_inr n m hu]

theorem flag_isotropic_B {u u' : Option (Fin n ⊕ Fin n) → k} (hu : u ∈ levelGE k (flagNuB n m) 1)
    (hu' : u' ∈ levelGE k (flagNuB n m) 1) : polar (qB (Fin n) k) u u' = 0 := by
  rw [polar_qB, levelGE_one_none n m hu]
  simp [levelGE_one_some_inr n m hu, levelGE_one_some_inr n m hu']

theorem mem_levelGE_zero_B_iff (v : Option (Fin n ⊕ Fin n) → k) :
    v ∈ levelGE k (flagNuB n m) 0 ↔
      ∀ u ∈ levelGE k (flagNuB n m) 1, polar (qB (Fin n) k) u v = 0 := by
  constructor
  · intro hv u hu
    rw [polar_qB, levelGE_one_none n m hu]
    simp only [mul_zero, zero_mul, zero_add]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [levelGE_one_some_inr n m hu i]
    by_cases hi : (i : ℕ) < m
    · rw [(mem_levelGE).1 hv (some (Sum.inr i)) (by simp [flagWt_of_lt n m i hi])]; ring
    · rw [levelGE_one_some_inl_of_ge n m hu i hi]; ring
  · intro h
    refine mem_levelGE_zero_of_B n m fun i hi => ?_
    have := h _ (single_some_inl_mem_levelGE_one n m i hi)
    rw [polar_qB] at this
    simpa [Pi.single_apply] using this

end FormsB

section Cochars

variable (k : Type u) [Field k] [IsAlgClosed k] (n m : ℕ)

/-- The cocharacter `λ_m = (1^m, 0^{n-m}, 0^{n-m}, (-1)^m)` of `Sp_{2n}°`. -/
noncomputable def spFlagCochar :
    Cocharacter k (Spec[k] (GLHopf k (Fin n ⊕ Fin n) ⧸ spConnIdeal (Fin n) k)) :=
  cocharOfWeightsWt (w := spWeights n) (flagWt n m) (flagNuD n m)
    (flagNuD_eq_sum n m _ (spWeights_inl n) (spWeights_inr n)) (spConnIdeal (Fin n) k)
    (spConnIdeal_le_spTorusIdeal.{u} k n)

/-- The cocharacter `λ_m` of `SO_{2n}`. -/
noncomputable def soDFlagCochar :
    Cocharacter k (Spec[k] (GLHopf k (Fin n ⊕ Fin n) ⧸ soIdeal k (Fin n ⊕ Fin n) (qD (Fin n) k))) :=
  cocharOfWeightsWt (w := Orth.orthWeightsD n) (flagWt n m) (flagNuD n m)
    (flagNuD_eq_sum n m _ (Orth.orthWeightsD_inl n) (Orth.orthWeightsD_inr n)) (soIdeal k (Fin n ⊕ Fin n) (qD (Fin n) k))
    (Orth.soIdeal_qD_le_wtTorusIdeal.{u} k n)

/-- The cocharacter `λ_m` of `SO_{2n+1}`. -/
noncomputable def soBFlagCochar :
    Cocharacter k (Spec[k] (GLHopf k (Option (Fin n ⊕ Fin n)) ⧸ soIdeal k (Option (Fin n ⊕ Fin n)) (qB (Fin n) k))) :=
  cocharOfWeightsWt (w := Orth.orthWeightsB n) (flagWt n m) (flagNuB n m)
    (flagNuB_eq_sum n m _ (Orth.orthWeightsB_none n) (fun _ => Orth.orthWeightsB_some n _)
      (fun _ => Orth.orthWeightsB_some n _)) (soIdeal k (Option (Fin n ⊕ Fin n)) (qB (Fin n) k))
    (Orth.soIdeal_qB_le_wtTorusIdeal.{u} k n)

variable {k n m}

/-- `P_λ(Sp°)(k)`: the matrix stabilises `U` and `U⊥`. -/
theorem sp_parabolic_iff
    (x : WithConv ((GLHopf k (Fin n ⊕ Fin n) ⧸ spConnIdeal (Fin n) k) →ₐ[k] k)) :
    KillsIdeal k _ (dynamicParabolicIdeal k _ (spFlagCochar k n m)) x ↔
      (∀ v ∈ levelGE k (flagNuD n m) 1, (ptMat _ x).mulVec v ∈ levelGE k (flagNuD n m) 1) ∧
        ∀ v ∈ levelGE k (flagNuD n m) 0, (ptMat _ x).mulVec v ∈ levelGE k (flagNuD n m) 0 :=
  parabolic_iff_levels (flagWt n m) (flagNuD n m) _ _ _ (flagNuD_range n m) x

/-- `L_λ(Sp°)(k)`: the matrix stabilises `U`, `W`, `U*`. -/
theorem sp_levi_iff
    (x : WithConv ((GLHopf k (Fin n ⊕ Fin n) ⧸ spConnIdeal (Fin n) k) →ₐ[k] k)) :
    KillsIdeal k _ (dynamicLeviIdeal k _ (spFlagCochar k n m)) x ↔
      (∀ v ∈ levelEq k (flagNuD n m) 1, (ptMat _ x).mulVec v ∈ levelEq k (flagNuD n m) 1) ∧
      (∀ v ∈ levelEq k (flagNuD n m) 0, (ptMat _ x).mulVec v ∈ levelEq k (flagNuD n m) 0) ∧
        ∀ v ∈ levelEq k (flagNuD n m) (-1),
          (ptMat _ x).mulVec v ∈ levelEq k (flagNuD n m) (-1) :=
  levi_iff_levels (flagWt n m) (flagNuD n m) _ _ _ (flagNuD_range n m) x

/-- `P_λ(SO_{2n})(k)`: the matrix stabilises `U` and `U⊥`. -/
theorem soD_parabolic_iff
    (x : WithConv ((GLHopf k (Fin n ⊕ Fin n) ⧸ soIdeal k (Fin n ⊕ Fin n) (qD (Fin n) k)) →ₐ[k] k)) :
    KillsIdeal k _ (dynamicParabolicIdeal k _ (soDFlagCochar k n m)) x ↔
      (∀ v ∈ levelGE k (flagNuD n m) 1, (ptMat _ x).mulVec v ∈ levelGE k (flagNuD n m) 1) ∧
        ∀ v ∈ levelGE k (flagNuD n m) 0, (ptMat _ x).mulVec v ∈ levelGE k (flagNuD n m) 0 :=
  parabolic_iff_levels (flagWt n m) (flagNuD n m) _ _ _ (flagNuD_range n m) x

/-- `L_λ(SO_{2n})(k)`. -/
theorem soD_levi_iff
    (x : WithConv ((GLHopf k (Fin n ⊕ Fin n) ⧸ soIdeal k (Fin n ⊕ Fin n) (qD (Fin n) k)) →ₐ[k] k)) :
    KillsIdeal k _ (dynamicLeviIdeal k _ (soDFlagCochar k n m)) x ↔
      (∀ v ∈ levelEq k (flagNuD n m) 1, (ptMat _ x).mulVec v ∈ levelEq k (flagNuD n m) 1) ∧
      (∀ v ∈ levelEq k (flagNuD n m) 0, (ptMat _ x).mulVec v ∈ levelEq k (flagNuD n m) 0) ∧
        ∀ v ∈ levelEq k (flagNuD n m) (-1),
          (ptMat _ x).mulVec v ∈ levelEq k (flagNuD n m) (-1) :=
  levi_iff_levels (flagWt n m) (flagNuD n m) _ _ _ (flagNuD_range n m) x

/-- `P_λ(SO_{2n+1})(k)`: the matrix stabilises `U` and `U⊥`. -/
theorem soB_parabolic_iff
    (x : WithConv ((GLHopf k (Option (Fin n ⊕ Fin n)) ⧸ soIdeal k (Option (Fin n ⊕ Fin n)) (qB (Fin n) k)) →ₐ[k] k)) :
    KillsIdeal k _ (dynamicParabolicIdeal k _ (soBFlagCochar k n m)) x ↔
      (∀ v ∈ levelGE k (flagNuB n m) 1, (ptMat _ x).mulVec v ∈ levelGE k (flagNuB n m) 1) ∧
        ∀ v ∈ levelGE k (flagNuB n m) 0, (ptMat _ x).mulVec v ∈ levelGE k (flagNuB n m) 0 :=
  parabolic_iff_levels (flagWt n m) (flagNuB n m) _ _ _ (flagNuB_range n m) x

/-- `L_λ(SO_{2n+1})(k)`. -/
theorem soB_levi_iff
    (x : WithConv ((GLHopf k (Option (Fin n ⊕ Fin n)) ⧸ soIdeal k (Option (Fin n ⊕ Fin n)) (qB (Fin n) k)) →ₐ[k] k)) :
    KillsIdeal k _ (dynamicLeviIdeal k _ (soBFlagCochar k n m)) x ↔
      (∀ v ∈ levelEq k (flagNuB n m) 1, (ptMat _ x).mulVec v ∈ levelEq k (flagNuB n m) 1) ∧
      (∀ v ∈ levelEq k (flagNuB n m) 0, (ptMat _ x).mulVec v ∈ levelEq k (flagNuB n m) 0) ∧
        ∀ v ∈ levelEq k (flagNuB n m) (-1),
          (ptMat _ x).mulVec v ∈ levelEq k (flagNuB n m) (-1) :=
  levi_iff_levels (flagWt n m) (flagNuB n m) _ _ _ (flagNuB_range n m) x

end Cochars

section LeviBlocks

open QuadraticMap

variable {k : Type u} [Field k] [IsAlgClosed k] {n m : ℕ}

omit [IsAlgClosed k] in
lemma mulVec_single_one {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ k) (b : κ) :
    M.mulVec (Pi.single b (1 : k)) = fun a => M a b := by
  ext a; simp [Matrix.mulVec, dotProduct, Pi.single_apply]

lemma flagNuD_inr_ne_inl (p i : Fin n) (hi : (i : ℕ) < m) :
    flagNuD n m (Sum.inr p) ≠ flagNuD n m (Sum.inl i) := by
  rcases flagWt_range n m p with h | h <;> simp [h, flagWt_of_lt n m i hi]

lemma flagNuD_inl_ne_inr (p j : Fin n) (hj : (j : ℕ) < m) :
    flagNuD n m (Sum.inl p) ≠ flagNuD n m (Sum.inr j) := by
  rcases flagWt_range n m p with h | h <;> simp [h, flagWt_of_lt n m j hj]

lemma flagNuB_none_ne_some_inl (i : Fin n) (hi : (i : ℕ) < m) :
    flagNuB n m none ≠ flagNuB n m (some (Sum.inl i)) := by
  simp [flagWt_of_lt n m i hi]

lemma flagNuB_none_ne_some_inr (i : Fin n) (hi : (i : ℕ) < m) :
    flagNuB n m none ≠ flagNuB n m (some (Sum.inr i)) := by
  simp [flagWt_of_lt n m i hi]

/-! #### Symplectic -/

lemma sp_ptGL_mem (x : WithConv ((GLHopf k (Fin n ⊕ Fin n) ⧸ spConnIdeal (Fin n) k) →ₐ[k] k)) :
    ptGL (spConnIdeal (Fin n) k) x ∈ spGroup k (Fin n ⊕ Fin n) (ωStd (Fin n) k) :=
  mem_spGroup_of_kills _ (by rw [glPoint_ptGL]; exact killsIdeal_liftPt _ _)

omit [IsAlgClosed k] in
lemma spGroup_apply (g : Matrix.GeneralLinearGroup (Fin n ⊕ Fin n) k)
    (hg : g ∈ spGroup k (Fin n ⊕ Fin n) (ωStd (Fin n) k)) (v w : Fin n ⊕ Fin n → k) :
    ωStd (Fin n) k ((g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) k).mulVec v)
        ((g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) k).mulVec w) =
      ωStd (Fin n) k v w := by
  have h := (forall_toLinearMap₂'_eq_iff k (Matrix.J (Fin n) k)
    (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) k)).2
    (SymplecticGroup.mem_iff'.1 ((mem_spGroup_ωStd_iff _ _ g).1 hg)) v w
  exact h

/-- The entries of a Levi point of `Sp°`: `x(X_ab) = 0` whenever the weights differ. -/
theorem sp_levi_entries
    {x : WithConv ((GLHopf k (Fin n ⊕ Fin n) ⧸ spConnIdeal (Fin n) k) →ₐ[k] k)}
    (hx : KillsIdeal k _ (dynamicLeviIdeal k _ (spFlagCochar k n m)) x) :
    ∀ a b, flagNuD n m a ≠ flagNuD n m b → ptMat _ x a b = 0 :=
  (levi_entries_iff (flagWt n m) (flagNuD n m)
    (flagNuD_eq_sum n m _ (spWeights_inl n) (spWeights_inr n)) _
    (spConnIdeal_le_spTorusIdeal.{u} k n) x).1 hx

/-- A Levi point of `Sp°` preserves `W` and acts on it by an isometry of `ω|_W`. -/
theorem sp_levi_isometry
    {x : WithConv ((GLHopf k (Fin n ⊕ Fin n) ⧸ spConnIdeal (Fin n) k) →ₐ[k] k)}
    (hx : KillsIdeal k _ (dynamicLeviIdeal k _ (spFlagCochar k n m)) x) :
    (∀ v ∈ levelEq k (flagNuD n m) 0, (ptMat _ x).mulVec v ∈ levelEq k (flagNuD n m) 0) ∧
      ∀ v w : Fin n ⊕ Fin n → k,
        ωStd (Fin n) k ((ptMat _ x).mulVec v) ((ptMat _ x).mulVec w) = ωStd (Fin n) k v w :=
  ⟨((sp_levi_iff x).1 hx).2.1, fun v w => by
    have := spGroup_apply _ (sp_ptGL_mem x) v w
    rwa [ptGL_coe] at this⟩

/-- A Levi point of `Sp°`: the `U*` block is the inverse transpose of the `U` block,
`∑_p M_{p,i} M_{p',j'} = δ_ij` for `i, j < m` (`inl p ↔ U`, `inr p ↔ U*`). -/
theorem sp_levi_dual
    {x : WithConv ((GLHopf k (Fin n ⊕ Fin n) ⧸ spConnIdeal (Fin n) k) →ₐ[k] k)}
    (hx : KillsIdeal k _ (dynamicLeviIdeal k _ (spFlagCochar k n m)) x)
    (i j : Fin n) (hi : (i : ℕ) < m) (hj : (j : ℕ) < m) :
    ∑ p, ptMat _ x (Sum.inl p) (Sum.inl i) * ptMat _ x (Sum.inr p) (Sum.inr j) =
      if i = j then 1 else 0 := by
  have hL := sp_levi_entries hx
  have h := spGroup_apply _ (sp_ptGL_mem x) (Pi.single (Sum.inl i) 1) (Pi.single (Sum.inr j) 1)
  rw [ptGL_coe, mulVec_single_one, mulVec_single_one, omega_eq, omega_eq] at h
  have h0 : ∀ p, ptMat _ x (Sum.inr p) (Sum.inl i) = 0 := fun p =>
    hL _ _ (flagNuD_inr_ne_inl p i hi)
  simp only [h0, zero_mul, zero_sub, Finset.sum_neg_distrib] at h
  have hR : ∀ f g : Fin n ⊕ Fin n → k, f = Pi.single (Sum.inl i) 1 → g = Pi.single (Sum.inr j) 1 →
      ∑ p, (f (Sum.inr p) * g (Sum.inl p) - f (Sum.inl p) * g (Sum.inr p)) =
        -(if i = j then 1 else 0) := by
    rintro f g rfl rfl
    simp [Pi.single_apply]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij, hij.symm]
  have := hR _ _ rfl rfl
  rw [this] at h
  exact neg_injective h

/-! #### Orthogonal -/

omit [IsAlgClosed k] in
lemma polar_mulVec {κ : Type} [Fintype κ] [DecidableEq κ] (q : QuadraticForm k (κ → k))
    (g : Matrix.GeneralLinearGroup κ k) (hg : g ∈ oGroup k κ q) (v w : κ → k) :
    polar q ((g : Matrix κ κ k).mulVec v) ((g : Matrix κ κ k).mulVec w) = polar q v w := by
  have h := (Orth.mem_oGroup_iff q g).1 hg
  simp only [polar, ← Matrix.mulVec_add, h]

lemma soD_ptGL_mem (x : WithConv ((GLHopf k (Fin n ⊕ Fin n) ⧸
      soIdeal k (Fin n ⊕ Fin n) (qD (Fin n) k)) →ₐ[k] k)) :
    ptGL (soIdeal k (Fin n ⊕ Fin n) (qD (Fin n) k)) x ∈ oGroup k (Fin n ⊕ Fin n) (qD (Fin n) k) :=
  Orth.mem_oGroup_of_kills_D k _ (by rw [glPoint_ptGL]; exact killsIdeal_liftPt _ _)

lemma soB_ptGL_mem (x : WithConv ((GLHopf k (Option (Fin n ⊕ Fin n)) ⧸
      soIdeal k (Option (Fin n ⊕ Fin n)) (qB (Fin n) k)) →ₐ[k] k)) :
    ptGL (soIdeal k (Option (Fin n ⊕ Fin n)) (qB (Fin n) k)) x ∈
      oGroup k (Option (Fin n ⊕ Fin n)) (qB (Fin n) k) :=
  Orth.mem_oGroup_of_kills_B k _ (by rw [glPoint_ptGL]; exact killsIdeal_liftPt _ _)

theorem soD_levi_entries
    {x : WithConv ((GLHopf k (Fin n ⊕ Fin n) ⧸ soIdeal k (Fin n ⊕ Fin n) (qD (Fin n) k)) →ₐ[k] k)}
    (hx : KillsIdeal k _ (dynamicLeviIdeal k _ (soDFlagCochar k n m)) x) :
    ∀ a b, flagNuD n m a ≠ flagNuD n m b → ptMat _ x a b = 0 :=
  (levi_entries_iff (flagWt n m) (flagNuD n m)
    (flagNuD_eq_sum n m _ (Orth.orthWeightsD_inl n) (Orth.orthWeightsD_inr n)) _
    (Orth.soIdeal_qD_le_wtTorusIdeal.{u} k n) x).1 hx

theorem soB_levi_entries
    {x : WithConv ((GLHopf k (Option (Fin n ⊕ Fin n)) ⧸
      soIdeal k (Option (Fin n ⊕ Fin n)) (qB (Fin n) k)) →ₐ[k] k)}
    (hx : KillsIdeal k _ (dynamicLeviIdeal k _ (soBFlagCochar k n m)) x) :
    ∀ a b, flagNuB n m a ≠ flagNuB n m b → ptMat _ x a b = 0 :=
  (levi_entries_iff (flagWt n m) (flagNuB n m)
    (flagNuB_eq_sum n m _ (Orth.orthWeightsB_none n) (fun _ => Orth.orthWeightsB_some n _)
      (fun _ => Orth.orthWeightsB_some n _)) _
    (Orth.soIdeal_qB_le_wtTorusIdeal.{u} k n) x).1 hx

/-- A Levi point of `SO_{2n}` preserves `W` and acts on it by an isometry of `q_D|_W`. -/
theorem soD_levi_isometry
    {x : WithConv ((GLHopf k (Fin n ⊕ Fin n) ⧸ soIdeal k (Fin n ⊕ Fin n) (qD (Fin n) k)) →ₐ[k] k)}
    (hx : KillsIdeal k _ (dynamicLeviIdeal k _ (soDFlagCochar k n m)) x) :
    (∀ v ∈ levelEq k (flagNuD n m) 0, (ptMat _ x).mulVec v ∈ levelEq k (flagNuD n m) 0) ∧
      ∀ v : Fin n ⊕ Fin n → k, qD (Fin n) k ((ptMat _ x).mulVec v) = qD (Fin n) k v :=
  ⟨((soD_levi_iff x).1 hx).2.1, (Orth.mem_oGroup_iff _ _).1 (soD_ptGL_mem x)⟩

/-- A Levi point of `SO_{2n+1}` preserves `W` and acts on it by an isometry of `q_B|_W`. -/
theorem soB_levi_isometry
    {x : WithConv ((GLHopf k (Option (Fin n ⊕ Fin n)) ⧸
      soIdeal k (Option (Fin n ⊕ Fin n)) (qB (Fin n) k)) →ₐ[k] k)}
    (hx : KillsIdeal k _ (dynamicLeviIdeal k _ (soBFlagCochar k n m)) x) :
    (∀ v ∈ levelEq k (flagNuB n m) 0, (ptMat _ x).mulVec v ∈ levelEq k (flagNuB n m) 0) ∧
      ∀ v : Option (Fin n ⊕ Fin n) → k,
        qB (Fin n) k ((ptMat _ x).mulVec v) = qB (Fin n) k v :=
  ⟨((soB_levi_iff x).1 hx).2.1, (Orth.mem_oGroup_iff _ _).1 (soB_ptGL_mem x)⟩

/-- A Levi point of `SO_{2n}`: `∑_p M_{inl p, inl i} M_{inr p, inr j} = δ_ij` for `i, j < m`. -/
theorem soD_levi_dual
    {x : WithConv ((GLHopf k (Fin n ⊕ Fin n) ⧸ soIdeal k (Fin n ⊕ Fin n) (qD (Fin n) k)) →ₐ[k] k)}
    (hx : KillsIdeal k _ (dynamicLeviIdeal k _ (soDFlagCochar k n m)) x)
    (i j : Fin n) (hi : (i : ℕ) < m) (hj : (j : ℕ) < m) :
    ∑ p, ptMat _ x (Sum.inl p) (Sum.inl i) * ptMat _ x (Sum.inr p) (Sum.inr j) =
      if i = j then 1 else 0 := by
  have hL := soD_levi_entries hx
  have h := polar_mulVec _ _ (soD_ptGL_mem x) (Pi.single (Sum.inl i) 1) (Pi.single (Sum.inr j) 1)
  rw [ptGL_coe, mulVec_single_one, mulVec_single_one, polar_qD, polar_qD] at h
  have h0 : ∀ p, ptMat _ x (Sum.inr p) (Sum.inl i) = 0 := fun p =>
    hL _ _ (flagNuD_inr_ne_inl p i hi)
  simp only [h0, mul_zero, add_zero] at h
  have hR : ∀ f g : Fin n ⊕ Fin n → k, f = Pi.single (Sum.inl i) 1 → g = Pi.single (Sum.inr j) 1 →
      ∑ p, (f (Sum.inl p) * g (Sum.inr p) + g (Sum.inl p) * f (Sum.inr p)) =
        (if i = j then 1 else 0) := by
    rintro f g rfl rfl
    simp [Pi.single_apply]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij, hij.symm]
  have := hR _ _ rfl rfl
  rw [this] at h
  exact h

/-- A Levi point of `SO_{2n+1}`: `∑_p M_{inl p, inl i} M_{inr p, inr j} = δ_ij` for `i, j < m`. -/
theorem soB_levi_dual
    {x : WithConv ((GLHopf k (Option (Fin n ⊕ Fin n)) ⧸
      soIdeal k (Option (Fin n ⊕ Fin n)) (qB (Fin n) k)) →ₐ[k] k)}
    (hx : KillsIdeal k _ (dynamicLeviIdeal k _ (soBFlagCochar k n m)) x)
    (i j : Fin n) (hi : (i : ℕ) < m) (hj : (j : ℕ) < m) :
    ∑ p, ptMat _ x (some (Sum.inl p)) (some (Sum.inl i)) *
        ptMat _ x (some (Sum.inr p)) (some (Sum.inr j)) =
      if i = j then 1 else 0 := by
  have hL := soB_levi_entries hx
  have h := polar_mulVec _ _ (soB_ptGL_mem x) (Pi.single (some (Sum.inl i)) 1)
    (Pi.single (some (Sum.inr j)) 1)
  rw [ptGL_coe, mulVec_single_one, mulVec_single_one, polar_qB, polar_qB] at h
  have h0 : ∀ p, ptMat _ x (some (Sum.inr p)) (some (Sum.inl i)) = 0 := fun p =>
    hL _ _ (by rcases flagWt_range n m p with h | h <;> simp [h, flagWt_of_lt n m i hi])
  have h1 : ptMat _ x none (some (Sum.inl i)) = 0 := hL _ _ (flagNuB_none_ne_some_inl i hi)
  simp only [h0, h1, mul_zero, add_zero, zero_mul, mul_zero] at h
  have hR : ∀ f g : Option (Fin n ⊕ Fin n) → k, f = Pi.single (some (Sum.inl i)) 1 →
      g = Pi.single (some (Sum.inr j)) 1 →
      2 * f none * g none + ∑ p, (f (some (Sum.inl p)) * g (some (Sum.inr p)) +
        g (some (Sum.inl p)) * f (some (Sum.inr p))) = (if i = j then 1 else 0) := by
    rintro f g rfl rfl
    simp [Pi.single_apply]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij, hij.symm]
  have := hR _ _ rfl rfl
  rw [this] at h
  simpa using h

end LeviBlocks

--SPECIFIC--
end FlagParabolics
end GroupScheme
end AlgebraicGeometry
