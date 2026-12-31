/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.Ring

/-!
# Groups acting on a field up to `ℓ`-th powers

Let `K` be a field over `k`, and let a group `G` act on `K` by automorphisms `R g` over `k`. Let `F ∈ K` be nonzero, and suppose that `R g F = h ^ ℓ * F` for
some `h ∈ K`. The pairs `(g, h)` form a group, acting on `K` by `z ↦ h * R g z`.

* `KummerCond R S F ℓ g h`: `h ≠ 0` lies in the `R`-stable subset `S` and `R g F = h ^ ℓ * F`.
* `kummerSpan`: the span `V` of the elements `h`. It is stable.
* `kummerGroup e`: the group of the pairs `(g, M)`, where `M` is the matrix of some `(g, h)` in a basis `e` of `V`.
* `finite_ker_kummerGroup`: there are only finitely many elements `(1, M)`.
-/

namespace KummerExtension

variable {k K G : Type*} [Field k] [Field K] [Algebra k K] [Group G] (R : G →* (K →ₐ[k] K)) (S : Subfield K) (F : K) (ℓ : ℕ)

/-- `R g F = h ^ ℓ * F` with `h ∈ S` nonzero. -/
structure KummerCond (g : G) (h : K) : Prop where
  ne : h ≠ 0
  mem : h ∈ S
  eq : R g F = h ^ ℓ * F

variable {R S F ℓ}

theorem R_mul (g g' : G) (z : K) : R (g * g') z = R g (R g' z) := by rw [map_mul]; rfl

theorem R_one (z : K) : R 1 z = z := by rw [map_one]; rfl

theorem R_inv_apply (g : G) (z : K) : R g⁻¹ (R g z) = z := by rw [← R_mul, inv_mul_cancel, R_one]

theorem R_apply_inv (g : G) (z : K) : R g (R g⁻¹ z) = z := by rw [← R_mul, mul_inv_cancel, R_one]

theorem KummerCond.one : KummerCond R S F ℓ 1 1 := ⟨one_ne_zero, one_mem _, by rw [R_one, one_pow, one_mul]⟩

theorem KummerCond.mul (hS : ∀ g, ∀ z ∈ S, R g z ∈ S) {g g' : G} {h h' : K} (H : KummerCond R S F ℓ g h) (H' : KummerCond R S F ℓ g' h') :
    KummerCond R S F ℓ (g * g') (h * R g h') :=
  ⟨mul_ne_zero H.ne ((map_ne_zero _).2 H'.ne), mul_mem H.mem (hS _ _ H'.mem), by rw [R_mul, H'.eq, map_mul, map_pow, H.eq]; ring⟩

theorem KummerCond.inv (hS : ∀ g, ∀ z ∈ S, R g z ∈ S) {g : G} {h : K} (H : KummerCond R S F ℓ g h) : KummerCond R S F ℓ g⁻¹ (R g⁻¹ h⁻¹) := by
  refine ⟨(map_ne_zero _).2 (inv_ne_zero H.ne), hS _ _ (inv_mem H.mem), ?_⟩
  have h1 := congrArg (R g⁻¹) H.eq
  rw [R_inv_apply, map_mul, map_pow] at h1
  rw [map_inv₀]
  nth_rw 2 [h1]
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ ((map_ne_zero _).2 H.ne), one_pow, one_mul]

variable (R S F ℓ) in
/-- The span of the elements `h`. -/
def kummerSpan : Submodule k K := Submodule.span k {h | ∃ g, KummerCond R S F ℓ g h}

theorem one_mem_kummerSpan : (1 : K) ∈ kummerSpan R S F ℓ := Submodule.subset_span ⟨1, KummerCond.one⟩

theorem KummerCond.mul_mem (hS : ∀ g, ∀ z ∈ S, R g z ∈ S) {g : G} {h : K} (H : KummerCond R S F ℓ g h) {z : K} (hz : z ∈ kummerSpan R S F ℓ) :
    h * R g z ∈ kummerSpan R S F ℓ := by
  induction hz using Submodule.span_induction with
  | mem z hz => obtain ⟨g', H'⟩ := hz; exact Submodule.subset_span ⟨_, H.mul hS H'⟩
  | zero => rw [map_zero, mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add, mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul, mul_smul_comm]; exact Submodule.smul_mem _ _ hx

section Matrices

variable {n : ℕ} (e : Module.Basis (Fin n) k (kummerSpan R S F ℓ))

/-- `M` is the matrix of `z ↦ h * R g z`. -/
def IsMatrixOf (g : G) (h : K) (M : Matrix (Fin n) (Fin n) k) : Prop := ∀ j, h * R g (e j : K) = ∑ i, M i j • (e i : K)

variable {e}

theorem sum_injective {v w : Fin n → k} (h : ∑ i, v i • (e i : K) = ∑ i, w i • (e i : K)) : v = w := by
  refine e.equivFun.symm.injective (Subtype.ext ?_)
  rw [e.equivFun_symm_apply, e.equivFun_symm_apply]
  simpa only [Submodule.coe_sum, Submodule.coe_smul] using h

theorem IsMatrixOf.unique {g : G} {h : K} {M M' : Matrix (Fin n) (Fin n) k} (H : IsMatrixOf e g h M) (H' : IsMatrixOf e g h M') : M = M' := by
  ext i j
  exact congrFun (sum_injective ((H j).symm.trans (H' j))) i

theorem IsMatrixOf.one : IsMatrixOf e 1 1 1 := fun j => by
  rw [R_one, one_mul]
  simp [Matrix.one_apply, ite_smul]

theorem IsMatrixOf.apply_sum {g : G} {h : K} {M : Matrix (Fin n) (Fin n) k} (H : IsMatrixOf e g h M) (v : Fin n → k) :
    h * R g (∑ j, v j • (e j : K)) = ∑ i, M.mulVec v i • (e i : K) := by
  rw [map_sum, Finset.mul_sum]
  simp only [map_smul, mul_smul_comm, H _, Finset.smul_sum, Matrix.mulVec, dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [smul_smul, mul_comm]

theorem IsMatrixOf.mul {g g' : G} {h h' : K} {M M' : Matrix (Fin n) (Fin n) k} (H : IsMatrixOf e g h M) (H' : IsMatrixOf e g' h' M') :
    IsMatrixOf e (g * g') (h * R g h') (M * M') := fun j => by
  rw [R_mul, mul_assoc, ← map_mul, H' j, H.apply_sum]
  rfl

theorem KummerCond.exists_matrix (hS : ∀ g, ∀ z ∈ S, R g z ∈ S) {g : G} {h : K} (H : KummerCond R S F ℓ g h) : ∃ M, IsMatrixOf e g h M := by
  refine ⟨fun i j => e.repr ⟨_, H.mul_mem hS (e j).2⟩ i, fun j => ?_⟩
  have h1 := e.sum_repr ⟨_, H.mul_mem hS (e j).2⟩
  simpa only [Submodule.coe_sum, Submodule.coe_smul] using (congrArg Subtype.val h1).symm

theorem KummerCond.exists_gl (hS : ∀ g, ∀ z ∈ S, R g z ∈ S) {g : G} {h : K} (H : KummerCond R S F ℓ g h) :
    ∃ M : Matrix.GeneralLinearGroup (Fin n) k, IsMatrixOf e g h M := by
  obtain ⟨M, hM⟩ := H.exists_matrix (e := e) hS
  obtain ⟨N, hN⟩ := (H.inv hS).exists_matrix (e := e) hS
  have h1 : M * N = 1 := by
    have h2 := hM.mul hN
    rw [mul_inv_cancel, R_apply_inv, mul_inv_cancel₀ H.ne] at h2
    exact h2.unique IsMatrixOf.one
  exact ⟨⟨M, N, h1, mul_eq_one_comm.1 h1⟩, hM⟩

variable (e) in
/-- The group of the pairs `(g, M)`. -/
def kummerGroup (hS : ∀ g, ∀ z ∈ S, R g z ∈ S) : Subgroup (G × Matrix.GeneralLinearGroup (Fin n) k) where
  carrier := {x | ∃ h, KummerCond R S F ℓ x.1 h ∧ IsMatrixOf e x.1 h x.2}
  one_mem' := ⟨1, KummerCond.one, IsMatrixOf.one⟩
  mul_mem' := by
    rintro x y ⟨h, H, hM⟩ ⟨h', H', hM'⟩
    exact ⟨_, H.mul hS H', hM.mul hM'⟩
  inv_mem' := by
    rintro x ⟨h, H, hM⟩
    refine ⟨_, H.inv hS, ?_⟩
    obtain ⟨N, hN⟩ := (H.inv hS).exists_gl (e := e) hS
    have h1 : x.2 * N = 1 := Units.ext (by
      have h2 := hM.mul hN
      rw [mul_inv_cancel, R_apply_inv, mul_inv_cancel₀ H.ne] at h2
      exact h2.unique IsMatrixOf.one)
    change IsMatrixOf e x.1⁻¹ _ ((x.2⁻¹ : Matrix.GeneralLinearGroup (Fin n) k) : Matrix (Fin n) (Fin n) k)
    rwa [← eq_inv_of_mul_eq_one_right h1]

theorem mem_kummerGroup {hS : ∀ g, ∀ z ∈ S, R g z ∈ S} {x : G × Matrix.GeneralLinearGroup (Fin n) k} :
    x ∈ kummerGroup e hS ↔ ∃ h, KummerCond R S F ℓ x.1 h ∧ IsMatrixOf e x.1 h x.2 := Iff.rfl

theorem finite_ker_kummerGroup (hS : ∀ g, ∀ z ∈ S, R g z ∈ S) (hF : F ≠ 0) (hℓ : 0 < ℓ) : {M | ((1 : G), M) ∈ kummerGroup e hS}.Finite := by
  classical
  have h1 : {h : K | h ^ ℓ = 1}.Finite := by
    refine (Polynomial.nthRootsFinset ℓ (1 : K)).finite_toSet.subset fun h hh => ?_
    exact (Polynomial.mem_nthRootsFinset hℓ _).2 hh
  refine Set.Finite.subset (h1.biUnion (t := fun h => {M | IsMatrixOf e (1 : G) h M.1}) fun h _ => ?_) ?_
  · exact Set.Subsingleton.finite fun M hM M' hM' => Units.ext (IsMatrixOf.unique hM hM')
  · rintro M ⟨h, H, hM⟩
    refine Set.mem_biUnion (x := h) ?_ hM
    have h2 := H.eq
    dsimp only at h2
    rw [R_one] at h2
    exact mul_right_cancel₀ hF (by rw [← h2, one_mul])

/-- The vector `1` of `V` is an eigenvector of the elements which fix `F` up to a scalar. -/
theorem exists_eigenvalue (v : Fin n → k) (hv : ∑ i, v i • (e i : K) = 1) {g : G} {h : K} {M : Matrix (Fin n) (Fin n) k} (H : IsMatrixOf e g h M) {c : k}
    (hc : h = algebraMap k K c) : M.mulVec v = c • v := by
  have h1 := H.apply_sum v
  rw [hv, map_one, mul_one, hc, Algebra.algebraMap_eq_smul_one, ← hv, Finset.smul_sum] at h1
  refine (sum_injective (e := e) ?_).symm
  simpa [smul_smul] using h1

end Matrices

end KummerExtension
