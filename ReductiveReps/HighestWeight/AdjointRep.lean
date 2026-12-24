/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Kempf.KempfTheorem
import ReductiveReps.Isomorphism.LeviComponentCovers

/-!
# The adjoint representation

Let `G = Spec A` be connected reductive with maximal torus `T = Spec (A ⧸ I)`.

* `IsRootOps.one_eq_lie`: the first coefficient of `a ↦ ρ (x_α(a))` is the operator of the root vector.
* `isRational_AdRep`, `lie_AdRep`: the adjoint representation is rational, and its differential is the bracket.
* `mem_wt_AdRep_iff`: its weight spaces.
-/

universe u

open CategoryTheory AlgebraicGeometry WithConv ReflectionParabolic

namespace AlgebraicGeometry
namespace GroupScheme

open PointDerivation

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}

omit [IsDomain (A ⧸ I)] in
/-- The first coefficient of `a ↦ ρ (x_α(a))` is the operator of the root vector `rootDer`. -/
theorem IsRootOps.one_eq_lie {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V}
    (hρ : IsRational ρ) {α : CharLattice k I} {hα : α ∈ rootSet I hT.isTorus} {N : ℕ} {X : ℕ → Module.End k V} (h : IsRootOps hred hT ρ hα N X) :
    X 1 = hρ.lie (rootDer I hred hT hα) := by
  have := IsAlgClosed.instInfinite (K := k)
  refine LinearMap.ext fun v => IsRational.ext_dual (k := k) fun f => ?_
  have h' := h.mono (Nat.le_add_right N 2)
  rw [IsRational.lie_apply, IsRational.dual_act]
  change _ = rootDer I hred hT hα (hρ.mcoeff f v)
  have h1 := isDerAt_lcoeff_one (k := k) |>.rootPtGen I hred hT hα (Polynomial.X : Polynomial k) (by simp) (hρ.mcoeff f v)
  have h2 : (rootPtGen I hred hT hα (Polynomial.X : Polynomial k)).ofConv (hρ.mcoeff f v) = ∑ n ∈ Finset.range (N + 2), Polynomial.monomial n (f (X n v)) :=
    Polynomial.funext fun a => by
      have h3 := convPost_rootPtGen I hred hT hα (Polynomial.aeval a) (Polynomial.X : Polynomial k)
      rw [rootPtGen_eq_rootPt, Polynomial.aeval_X] at h3
      have h4 := hρ.mcoeff_apply f v (rootPt I hred hT hα a)
      rw [← h3, convPost_ofConv_apply, Polynomial.coe_aeval_eq_eval, h3, h'.rep_apply, map_sum] at h4
      rw [h4, Polynomial.eval_finsetSum]
      exact Finset.sum_congr rfl fun n _ => by rw [map_smul, Polynomial.eval_monomial, smul_eq_mul, mul_comm]
  rw [h2] at h1
  simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply] using h1

omit [IsAlgClosed k] [IsDomain A] in
/-- The adjoint representation is rational. -/
theorem isRational_AdRep [_root_.IsReduced A] : IsRational (AdRep k A) := isRationalRep_Ad

omit [IsDomain A] in
/-- The differential of the adjoint representation is the bracket. -/
theorem lie_AdRep [_root_.IsReduced A] (D x : PointDerivation k A) : (isRational_AdRep (k := k) (A := A)).lie D x = ⁅D, x⁆ := by
  ext a
  let ev : Module.Dual k (PointDerivation k A) := { toFun := fun E => E a, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have h0 := (isRational_AdRep (k := k) (A := A)).dual_act ev D.toLinearMap x
  have h1 : (isRational_AdRep (k := k) (A := A)).mcoeff ev x = adCoeff x a := GroupScheme.eq_of_forall_point fun g => by
    rw [IsRational.mcoeff_apply]; exact (AdR_eq_Ad_apply g x a).symm
  have h3 := congrArg TrivSqZeroExt.snd (AdR_toDualAlgHom D x a)
  have h4 : TrivSqZeroExt.snd (AdR (WithConv.toConv D.toDualAlgHom) x a) = D (adCoeff x a) := PointDerivation.toDualAlgHom_snd D _
  rw [h4] at h3
  simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add] at h3
  rw [← h3, ← h1]
  exact h0

/-- The weight spaces of the adjoint representation. -/
theorem mem_wt_AdRep_iff (hT : IsMaxTorusIdeal k A I) {μ : CharLattice k I} {x : PointDerivation k A} :
    x ∈ wt I (AdRep k A) μ ↔ x ∈ pdWeightSpace I hT.isTorus μ :=
  ⟨fun h => mem_pdWeightSpace_of_Ad hT.isTorus h, fun h t ht => Ad_of_mem_pdWeightSpace I hT.isTorus t ht h⟩

end GroupScheme
end AlgebraicGeometry
