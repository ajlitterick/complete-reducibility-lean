/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.Isomorphism.SimplyConnected
import AlgGroups.Structure.FixedPoints.SemisimpleAut

/-!
# Diagram automorphisms of simply connected groups

Let `G = Spec A` be a simply connected group with maximal torus `T`, a base `b` and a pinning `P`, and let `D` be an automorphism of the character lattice which
permutes the simple roots and the simple coroots.

* `IsGraphAut P D σ`: the endomorphism `σ` of `G` maps `x_α(a)` to `x_{Dα}(a)` and `y_α(a)` to `y_{Dα}(a)` for `α` simple, and induces `D` on `T`.
* `exists_isGraphAut`: such a `σ` exists.
* `IsGraphAut.iterate_eq`: if `D` has order dividing `m` on the simple roots, then `σ ^ m = id`.
* `IsGraphAut.cocharEval_fixed`: a cocharacter of `T` whose class in `Y(T)` is fixed by `D` is fixed by `σ`.
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct ReflectionParabolic

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]
  {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {b : (reductiveRootDatum I hred hT).Base}

/-- `σ` is the automorphism of `G` attached to the automorphism `D` of the based root datum and the pinning `P`. -/
structure IsGraphAut (P : Pinning b) (D : BaseIso b b) (σ : A →ₐc[k] A) : Prop where
  x : ∀ i a, pointsPullHom σ k (P.x i a) = P.x (D.e i) a
  y : ∀ i a, pointsPullHom σ k (P.y i a) = P.y (D.e i) a
  torus : ∀ t (ht : ∀ a ∈ I, t.ofConv a = 0), ∃ ht' : ∀ a ∈ I, (pointsPullHom σ k t).ofConv a = 0,
    ∀ χ, torusPtChar I (pointsPullHom σ k t) ht' (Multiplicative.ofAdd (D.ψ χ)) = torusPtChar I t ht (Multiplicative.ofAdd χ)

/-- **Diagram automorphisms exist.** -/
theorem exists_isGraphAut (hsc : IsSimplyConnected I hred hT) (P : Pinning b) (D : BaseIso b b) : ∃ σ : A →ₐc[k] A, IsGraphAut P D σ := by
  obtain ⟨E, hE, hx, hy, ht⟩ := exists_bialgEquiv_of_baseIso D P P hsc hsc
  refine ⟨E.toBialgHom, fun i a => WithConv.ofConv_injective (AlgHom.ext fun f => hx i a f), fun i a => WithConv.ofConv_injective (AlgHom.ext fun f => hy i a f),
    fun t h => ?_⟩
  have h' : ∀ a ∈ I, (pointsPullHom E.toBialgHom k t).ofConv a = 0 := fun a ha => h _ ((hE a).1 ha)
  exact ⟨h', ht t h _ h' fun f => rfl⟩

namespace IsGraphAut

variable {P : Pinning b} {D : BaseIso b b} {σ : A →ₐc[k] A} (h : IsGraphAut P D σ)
include h

/-- `σ ^ m = id` if `D ^ m = id` on the simple roots. -/
theorem iterate_eq (hsc : IsSimplyConnected I hred hT) {m : ℕ} (hm : ∀ i, D.e^[m] i = i) (a : A) : σ^[m] a = a := by
  have h1 : ∀ (m : ℕ) (g : WithConv (A →ₐ[k] k)) a, ((pointsPullHom σ k)^[m] g).ofConv a = g.ofConv (σ^[m] a) := fun m => by
    induction m with
    | zero => exact fun g a => rfl
    | succ m ih => intro g a; rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply']; rfl
  have hx : ∀ (m : ℕ) i a, (pointsPullHom σ k)^[m] (P.x i a) = P.x (D.e^[m] i) a := fun m => by
    induction m with
    | zero => exact fun i a => rfl
    | succ m ih => intro i a; rw [Function.iterate_succ_apply, h.x, ih, Function.iterate_succ_apply]
  have hy : ∀ (m : ℕ) i a, (pointsPullHom σ k)^[m] (P.y i a) = P.y (D.e^[m] i) a := fun m => by
    induction m with
    | zero => exact fun i a => rfl
    | succ m ih => intro i a; rw [Function.iterate_succ_apply, h.y, ih, Function.iterate_succ_apply]
  have h2 : ∀ g : WithConv (A →ₐ[k] k), (pointsPullHom σ k)^[m] g = g := fun g => by
    have hg : g ∈ P.gen := by rw [P.gen_eq_top hsc]; trivial
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      rcases hg with ⟨i, a, rfl⟩ | ⟨i, a, rfl⟩
      · rw [hx, hm]
      · rw [hy, hm]
    | one => exact iterate_map_one _ _
    | mul x y _ _ hx hy => rw [iterate_map_mul, hx, hy]
    | inv x _ hx => rw [iterate_map_inv, hx]
  exact sub_eq_zero.1 (eq_zero_of_forall_ofConv (k := k) fun x => by rw [map_sub, ← h1, h2, sub_self])

/-- `σ` fixes the points of `T` on which `χ` and `Dχ` agree for all characters `χ`. -/
theorem torus_fixed {t : WithConv (A →ₐ[k] k)} (ht : ∀ a ∈ I, t.ofConv a = 0)
    (hf : ∀ χ, torusPtChar I t ht (Multiplicative.ofAdd (D.ψ χ)) = torusPtChar I t ht (Multiplicative.ofAdd χ)) : pointsPullHom σ k t = t := by
  obtain ⟨ht', h1⟩ := h.torus t ht
  refine eq_of_torusPtChar_eq hT.isTorus ht' ht fun χ => ?_
  obtain ⟨χ, rfl⟩ := D.ψ.surjective χ
  rw [h1, hf]

/-- Conversely, `χ` and `Dχ` agree on the points of `T` fixed by `σ`. -/
theorem torusPtChar_of_fixed {t : WithConv (A →ₐ[k] k)} (ht : ∀ a ∈ I, t.ofConv a = 0) (hf : pointsPullHom σ k t = t) (χ : CharLattice k I) :
    torusPtChar I t ht (Multiplicative.ofAdd (D.ψ χ)) = torusPtChar I t ht (Multiplicative.ofAdd χ) := by
  obtain ⟨ht', h1⟩ := h.torus t ht
  rw [← h1 χ]
  simp only [hf]

/-- Cocharacters with class fixed by `D` are fixed by `σ`. -/
theorem cocharEval_fixed {c : Cocharacter k (Spec[k] A)} (hc : CocharFactorsThrough I c)
    (hD : ∀ χ, cocharLatticeOf I c hc (D.ψ χ) = cocharLatticeOf I c hc χ) (s : kˣ) :
    pointsPullHom σ k (cocharEval (k := k) c s) = cocharEval (k := k) c s :=
  h.torus_fixed (cocharEval_kills I c hc s) fun χ => by rw [torusPtChar_cocharEval I c hc, torusPtChar_cocharEval I c hc, hD]

end IsGraphAut

end GroupScheme
end AlgebraicGeometry
