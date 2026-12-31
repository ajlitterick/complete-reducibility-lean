/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Dynamic.LimitPoints
import AlgGroups.Structure.Kempf.OrbitBoundary

/-! # Polynomials along conjugation curves of tuples -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

variable (c : Cocharacter k (Spec[k] A))

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
/-- Regular functions along `t ↦ c(t) x c(t)⁻¹`, for `x` in `P_c`, are polynomials in `t`, with value at `0` given by the limit. -/
lemma exists_polynomial_tupleFun {Q : Type*} {f : (Q → WithConv (A →ₐ[k] k)) → k} (hf : f ∈ tupleFun k A Q) (x : Q → WithConv (A →ₐ[k] k))
    (hx : ∀ i, x i ∈ parSubgroup k k c) :
    ∃ q : Polynomial k, (∀ t : kˣ, f (conjTuples Q (cocharEval (k := k) c t) x) = q.eval (t : k)) ∧ f (fun i => limitMapPoints c ⟨x i, hx i⟩) = q.eval 0 := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨⟨i, a⟩, rfl⟩ := hf
    obtain ⟨P, hP⟩ := hx i
    refine ⟨P.ofConv a, fun t => ?_, ?_⟩
    · change (conjTuples Q _ x i).ofConv a = _
      rw [conjTuples_apply, ← convPost_laurentEvalT_orbitHom, ← hP, convPost_ofConv_apply, convPost_ofConv_apply]
      have : (laurentEvalT (k := k) k t).comp (polyT k k) = Polynomial.aeval (t : k) := by
        ext
        change laurentEvalT (k := k) k t (polyToLaurent k Polynomial.X) = _
        rw [← Polynomial.monomial_one_one_eq_X, polyToLaurent_monomial, laurentEvalT_single]
        simp
      exact (AlgHom.congr_fun this (P.ofConv a)).trans (Polynomial.aeval_def _ _)
    · change (limitMapPoints c ⟨x i, hx i⟩).ofConv a = _
      rw [limitMapPoints_ofConv_apply]
      have h1 := congrArg (fun φ => φ.ofConv a) hP
      simp only [convPost_ofConv_apply] at h1
      change (x i).ofConv _ = _
      have h2 : (P.ofConv a).coeff 0 = (polyT k k (P.ofConv a)).coeff 0 := by
        have h3 := polyT_coeff_zero k k (P.ofConv a)
        rw [h3]
        exact Polynomial.coeff_zero_eq_aeval_zero _
      rw [← Polynomial.coeff_zero_eq_eval_zero, h2, h1, orbitHom_coeff]
  | algebraMap r => exact ⟨Polynomial.C r, fun t => by rw [Polynomial.eval_C]; rfl, by rw [Polynomial.eval_C]; rfl⟩
  | add f f' _ _ h h' =>
    obtain ⟨q, h1, h2⟩ := h
    obtain ⟨q', h1', h2'⟩ := h'
    exact ⟨q + q', fun t => by rw [Pi.add_apply, h1, h1', Polynomial.eval_add], by rw [Pi.add_apply, h2, h2', Polynomial.eval_add]⟩
  | mul f f' _ _ h h' =>
    obtain ⟨q, h1, h2⟩ := h
    obtain ⟨q', h1', h2'⟩ := h'
    exact ⟨q * q', fun t => by rw [Pi.mul_apply, h1, h1', Polynomial.eval_mul], by rw [Pi.mul_apply, h2, h2', Polynomial.eval_mul]⟩

end AlgebraicGeometry.GroupScheme
