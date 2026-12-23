/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Classical.Symplectic
import AlgGroups.Structure.MatrixGroup.RootSpaces
import AlgGroups.Structure.MatrixGroup.RootDatumOfModel

/-!
# Roots of `Sp_{2n}`: `Lie(Sp°) ⊆ sp` and `Φ(Sp°, T) = Φ_C`

Let `A = GLHopf k (Fin n ⊕ Fin n) ⧸ spConnIdeal`, `T = spTorusIdeal` (image in `A`).

* `inLieOf_spConn_isSpMat`: `Lie(Sp°) ⊆ sp = {X : XᵀJ + JX = 0}` (from `lie_upper_bound`).
* `spPsi`: the identification `X(T) ≃+ ℤ^n` (`χ_{inl i} ↦ ε_i`).
* `mem_rootSet_sp_iff`: `α ∈ rootSet ↔ spPsi α ∈ Φ_C`.
* `spPsi_image_rootSet`: `spPsi '' rootSet = Φ_C`, the hypothesis of
  `isOfDynkinType_C_of_rootSet` / `isSimplyConnected_C_of_rootSet`.
-/

open Polynomial
open scoped Matrix

universe u

namespace AlgebraicGeometry
namespace GroupScheme

open ClassicalForms ClassicalRoots

section LieBound

variable {l : Type} [Fintype l] [DecidableEq l] {k : Type u} [Field k] [IsAlgClosed k]

/-- **`Lie(Sp°) ⊆ sp`.** A matrix `X` killing `spConnIdeal` satisfies `XᵀJ + JX = 0`. -/
theorem inLieOf_spConn_isSpMat {X : Matrix (l ⊕ l) (l ⊕ l) k}
    (hX : InLieOf (spConnIdeal l k) X) : IsSpMat X := by
  classical
  ext a b
  let P : MvPolynomial ((l ⊕ l) × (l ⊕ l)) k :=
    ∑ c, ∑ d, MvPolynomial.X (c, a) * MvPolynomial.C (Matrix.J l k c d) * MvPolynomial.X (d, b) -
      MvPolynomial.C (Matrix.J l k a b)
  have hP : ∀ g ∈ spGroup k (l ⊕ l) (ωStd l k),
      MvPolynomial.eval (fun q : (l ⊕ l) × (l ⊕ l) => (g : Matrix (l ⊕ l) (l ⊕ l) k) q.1 q.2)
        P = 0 := by
    intro g hg
    have h1 := (mem_spGroup_ωStd_iff l k g).1 hg
    rw [SymplecticGroup.mem_iff'] at h1
    have h2 := congrFun (congrFun h1 a) b
    simp only [P, map_sub, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
    rw [sub_eq_zero]
    rw [← h2]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hD : ∀ x ∈ matrixGroupIdeal k (l ⊕ l) (spGroup k (l ⊕ l) (ωStd l k)),
      PointDerivation.glOfMatrix X x = 0 :=
    fun x hx => hX x (spIdeal_le_spConnIdeal l k hx)
  have key := lie_upper_bound (spGroup k (l ⊕ l) (ωStd l k)) P hP
    (PointDerivation.glOfMatrix X) hD
  rw [PointDerivation.glToMatrix_glOfMatrix] at key
  simp only [P, map_sub, map_sum, Derivation.leibniz, MvPolynomial.pderiv_X, MvPolynomial.pderiv_C,
    Pi.single_apply, map_add, map_mul, smul_eq_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
    map_zero, sub_zero, Finset.sum_add_distrib] at key
  simp only [Matrix.one_apply, apply_ite, map_one, map_zero, Prod.mk.injEq, mul_zero, zero_add,
    mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_mul, add_mul,
    Finset.sum_add_distrib, Fintype.sum_prod_type] at key
  simp only [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero] at key
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
  have hc : ∑ j, X j a * Matrix.J l k j b = ∑ j, Matrix.J l k j b * X j a :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hc, add_comm]
  exact key

end LieBound

section RootSet

variable {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ}

instance isHopfIdeal_map_spTorusIdeal (k : Type u) [Field k] [IsAlgClosed k] (n : ℕ) :
    ((spTorusIdeal.{u} k n).map (Ideal.Quotient.mk (spConnIdeal (Fin n) k))).IsHopfIdeal k :=
  (isTorusIdeal_map_spTorusIdeal k n).isHopfIdeal

instance isDomain_quotient_map_spTorusIdeal (k : Type u) [Field k] [IsAlgClosed k] (n : ℕ) :
    IsDomain ((GLHopf k (Fin n ⊕ Fin n) ⧸ spConnIdeal (Fin n) k) ⧸
      (spTorusIdeal.{u} k n).map (Ideal.Quotient.mk (spConnIdeal (Fin n) k))) :=
  (isTorusIdeal_map_spTorusIdeal k n).isDomain

/-- `X(T) ≃+ ℤ^n` for the diagonal torus of `Sp_{2n}°`, with `χ_{inl i} ↦ ε_i`. -/
noncomputable def spPsi (k : Type u) [Field k] [IsAlgClosed k] (n : ℕ) :
    CharLattice k ((spTorusIdeal.{u} k n).map (Ideal.Quotient.mk (spConnIdeal (Fin n) k))) ≃+
      (Fin n → ℤ) :=
  (wtPsi (closure_spWeights n) (spConnIdeal (Fin n) k) (spConnIdeal_le_spTorusIdeal k n)).trans
    AddEquiv.ulift

/-- Every nonzero difference of weights `±ε_i` is a root of `C_n`. -/
lemma spWeights_sub_mem_PhiC (a b : Fin n ⊕ Fin n) (h : spWeights n a - spWeights n b ≠ 0) :
    spWeights n a - spWeights n b ∈ PhiC n := by
  rw [mem_PhiC]
  rcases a with i | i <;> rcases b with j | j
  · have hij : i ≠ j := by rintro rfl; simp at h
    exact Or.inl ⟨i, j, hij, 1, -1, Or.inl rfl, Or.inr rfl, by simp [sub_eq_add_neg]⟩
  · by_cases hij : i = j
    · subst hij
      exact Or.inr ⟨i, 1, Or.inl rfl, by simp [two_smul]⟩
    · exact Or.inl ⟨i, j, hij, 1, 1, Or.inl rfl, Or.inl rfl, by simp [sub_eq_add_neg]⟩
  · by_cases hij : i = j
    · subst hij
      exact Or.inr ⟨i, -1, Or.inr rfl, by simp [two_smul]; abel⟩
    · exact Or.inl ⟨i, j, hij, -1, -1, Or.inr rfl, Or.inr rfl, by simp [sub_eq_add_neg]⟩
  · have hij : i ≠ j := by rintro rfl; simp at h
    exact Or.inl ⟨i, j, hij, -1, 1, Or.inr rfl, Or.inl rfl, by simp [sub_eq_add_neg]⟩

lemma ne_zero_of_mem_PhiC {v : Fin n → ℤ} (hv : v ∈ PhiC n) : v ≠ 0 := by
  rw [mem_PhiC] at hv
  rintro rfl
  rcases hv with ⟨i, j, hij, s, t, hs, ht, h⟩ | ⟨i, s, hs, h⟩
  · have := congrFun h i
    rcases hs with rfl | rfl <;> simp [eps, hij] at this
  · have := congrFun h i
    rcases hs with rfl | rfl <;> simp [eps] at this

omit [IsAlgClosed k] in
lemma rootCurve_derivative (E : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) k) :
    (Matrix.of fun i j => Polynomial.eval 0 (Polynomial.derivative (rootCurve E i j))) = E := by
  ext i j
  by_cases hij : i = j <;> simp [rootCurve, Matrix.one_apply, hij]

/-- **Roots of `Sp_{2n}°`.** `α` is a root of `(Sp°, T)` iff `spPsi α ∈ Φ_C`. -/
theorem mem_rootSet_sp_iff
    (α : CharLattice k ((spTorusIdeal.{u} k n).map (Ideal.Quotient.mk (spConnIdeal (Fin n) k)))) :
    α ∈ rootSet ((spTorusIdeal.{u} k n).map (Ideal.Quotient.mk (spConnIdeal (Fin n) k)))
        (isTorusIdeal_map_spTorusIdeal k n).isTorus ↔
      spPsi k n α ∈ PhiC n := by
  have hw := closure_spWeights n
  have hJ : spConnIdeal (Fin n) k ≤ wtTorusIdeal.{u} k (spWeights n) :=
    spConnIdeal_le_spTorusIdeal.{u} k n
  have key := mem_rootSet_wt_iff_psi hw (spConnIdeal (Fin n) k) hJ α
  refine Iff.trans key.symm.symm ?_
  constructor
  · rintro ⟨hne, X, -, i, j, h, -⟩
    have h' : spPsi k n α = spWeights n i - spWeights n j := congrArg ULift.down h
    have hne' : spPsi k n α ≠ 0 := fun h0 => hne (ULift.ext h0)
    rw [h'] at hne' ⊢
    exact spWeights_sub_mem_PhiC i j hne'
  · intro hα
    obtain ⟨E, h2, hE, -⟩ := exists_rootCurve_in_spConn (k := k) (α := spPsi k n α) hα
    obtain ⟨hEsp, -, -, a, b, hab1, hwt⟩ := hE
    have hLie : InLieOf (spConnIdeal (Fin n) k) E := by
      have := inLieOf_curve_identity (isCurveIn_rootCurve hEsp h2)
      rwa [rootCurve_derivative] at this
    have hα0 := ne_zero_of_mem_PhiC hα
    refine ⟨?_, E, hLie, a, b, ?_, by rw [hab1]; exact one_ne_zero⟩
    · intro h0
      apply hα0
      have : spPsi k n α = (wtPsi hw (spConnIdeal (Fin n) k) hJ α).down := rfl
      rw [this, h0]; rfl
    · apply ULift.ext
      exact hwt.symm

/-- **`Φ(Sp°, T) = Φ_C`**, in the form used by `isOfDynkinType_C_of_rootSet` and
`isSimplyConnected_C_of_rootSet`: `spPsi` carries the root set onto `Φ_C`. -/
theorem spPsi_image_rootSet :
    (spPsi k n) '' rootSet ((spTorusIdeal.{u} k n).map (Ideal.Quotient.mk (spConnIdeal (Fin n) k)))
        (isTorusIdeal_map_spTorusIdeal k n).isTorus = (PhiC n : Set (Fin n → ℤ)) := by
  ext v
  constructor
  · rintro ⟨α, hα, rfl⟩
    exact (mem_rootSet_sp_iff α).1 hα
  · intro hv
    refine ⟨(spPsi k n).symm v, (mem_rootSet_sp_iff _).2 ?_, by simp⟩
    simpa using Finset.mem_coe.1 hv

end RootSet

end GroupScheme
end AlgebraicGeometry
