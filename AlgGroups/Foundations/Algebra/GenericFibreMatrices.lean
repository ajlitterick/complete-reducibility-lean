/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
The generic fibre construction is adapted from the public complete-reducibility-lean library.
-/
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.Localization.Integer

/-! # Finite matrix models over a principal open -/

open scoped TensorProduct nonZeroDivisors

universe u

namespace GenericFibre

variable {R B : Type*} [CommRing R] [IsDomain R] [CommRing B] [Algebra R B]

omit [IsDomain R] in
lemma matrices_of_field {K F : Type*} [Field K] [Field F] [Algebra R K] [Algebra R F]
    [Algebra K F] [IsScalarTower R K F] [Module.Finite K F] (j : B →ₐ[R] F) :
    ∃ n : ℕ, 0 < n ∧ Nonempty (B →ₐ[R] Matrix (Fin n) (Fin n) K) := by
  exact ⟨Module.finrank K F,Module.finrank_pos,
    ⟨((Algebra.leftMulMatrix (Module.finBasis K F)).restrictScalars R).comp j⟩⟩

/-- A finite-dimensional representation on the generic fibre. No
reducedness or irreducibility of the source algebra B is required. -/
theorem matrix_over_fraction_field [Algebra.FiniteType R B]
    (hinj : Function.Injective (algebraMap R B)) :
    ∃ n : ℕ, 0 < n ∧ Nonempty (B →ₐ[R] Matrix (Fin n) (Fin n) (FractionRing R)) := by
  classical
  let K := FractionRing R
  have : Nontrivial (K ⊗[R] B) := by
    have h := Module.Flat.lTensor_preserves_injective_linearMap
      (M := K) (Algebra.linearMap R B) hinj
    have : Nontrivial (K ⊗[R] R) := (TensorProduct.rid R K).toEquiv.nontrivial
    exact h.nontrivial
  obtain ⟨M,hM⟩ := Ideal.exists_maximal (K ⊗[R] B)
  let F := (K ⊗[R] B) ⧸ M
  let _ : Field F := Ideal.Quotient.field M
  have : Algebra.FiniteType K F :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K M) (Ideal.Quotient.mkₐ_surjective K M)
  have : Module.Finite K F := finite_of_finite_type_of_isJacobsonRing K F
  let j : B →ₐ[R] F :=
    ((Ideal.Quotient.mkₐ K M).restrictScalars R).comp Algebra.TensorProduct.includeRight
  exact matrices_of_field (K := K) j

/-- Clear all matrix entries of all the generators with one
denominator. Multiplicative closure then handles every element. -/
theorem spread_matrices [Algebra.FiniteType R B] {n : ℕ}
    (φ : B →ₐ[R] Matrix (Fin n) (Fin n) (FractionRing R)) :
    ∃ d : R, d ≠ 0 ∧ Nonempty (B →ₐ[R] Matrix (Fin n) (Fin n) (Localization.Away d)) := by
  classical
  let K := FractionRing R
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := R) (A := B)
  obtain ⟨t,ht⟩ := IsLocalization.exist_integer_multiples_of_finite R⁰
    (fun i : s × Fin n × Fin n => φ i.1 i.2.1 i.2.2)
  let d : R := t.val
  have hd : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp t.property
  have hu : IsUnit (algebraMap R K d) :=
    isUnit_iff_ne_zero.mpr (mt IsFractionRing.to_map_eq_zero_iff.mp hd)
  let D := Localization.Away d
  let e : D →ₐ[R] K :=
    { toRingHom := IsLocalization.Away.lift d hu
      commutes' := IsLocalization.Away.lift_eq d hu }
  have hi : Function.Injective e := by
    intro a b he
    have h : e (a-b) = 0 := by rw [map_sub,he,sub_self]
    obtain ⟨m,r,hr⟩ := IsLocalization.Away.surj d (a-b)
    have hz := congrArg e hr
    rw [map_mul,h,zero_mul,e.commutes] at hz
    have hr0 := IsFractionRing.to_map_eq_zero_iff.mp hz.symm
    rw [hr0,map_zero] at hr
    apply sub_eq_zero.mp
    exact ((IsLocalization.Away.algebraMap_isUnit (S := D) d).pow m).mul_left_inj.mp
      (by rwa [zero_mul])
  let E : Matrix (Fin n) (Fin n) D →ₐ[R] Matrix (Fin n) (Fin n) K := e.mapMatrix
  have hle : φ.range ≤ E.range := by
    rintro _ ⟨b,rfl⟩
    change b ∈ E.range.comap φ
    have hle : Algebra.adjoin R (s : Set B) ≤ E.range.comap φ := by
      apply Algebra.adjoin_le
      intro y hy
      have hy' (i j : Fin n) : ∃ z : D, e z = φ y i j := by
        obtain ⟨r,hr⟩ := ht (⟨y,hy⟩,i,j)
        change algebraMap R K r = d • φ y i j at hr
        rw [Algebra.smul_def,mul_comm] at hr
        obtain ⟨u,hu'⟩ := IsLocalization.Away.algebraMap_isUnit (S := D) d
        refine ⟨algebraMap R D r * ↑u⁻¹,?_⟩
        apply hu.mul_left_inj.mp
        rw [← e.commutes d,← map_mul,← hu',mul_assoc,Units.inv_mul, mul_one,e.commutes,hr,
          hu',e.commutes]
      choose z hz using hy'
      exact ⟨Matrix.of z,Matrix.ext fun i j => hz i j⟩
    exact hle (hs ▸ Algebra.mem_top)
  have hj : Function.Injective E := Matrix.map_injective hi
  exact ⟨d,hd,⟨(AlgEquiv.ofInjective E hj).symm.toAlgHom.comp
    (φ.codRestrict E.range fun b => hle ⟨b,rfl⟩)⟩⟩

theorem matrix_model [Algebra.FiniteType R B] (hinj : Function.Injective (algebraMap R B)) :
    ∃ (n : ℕ) (d : R), 0 < n ∧ d ≠ 0 ∧
      Nonempty (B →ₐ[R] Matrix (Fin n) (Fin n) (Localization.Away d)) := by
  obtain ⟨n,hn,⟨φ⟩⟩ := matrix_over_fraction_field hinj
  obtain ⟨d,hd,hφ⟩ := spread_matrices φ
  exact ⟨n,d,hn,hd,hφ⟩

end GenericFibre
