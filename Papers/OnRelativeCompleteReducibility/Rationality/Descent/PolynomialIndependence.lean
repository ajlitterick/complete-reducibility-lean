import Papers.OnRelativeCompleteReducibility.Rationality.Descent.GroundSubgroup
import Mathlib.Algebra.MvPolynomial.Funext

/-! # Descent of equations in polynomial families

Polynomials over F with coefficients from an F-linearly independent
list of scalars in k can be separated by their values on k-points.
Only the extension field needs to be infinite.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

namespace Parametrized

variable {F k A : Type u} [Field F] [Field k] [Algebra F k] [CommRing A] [HopfAlgebra F A]

open MvPolynomial

variable {σ idx : Type*} {b : idx → k} {s : Finset idx}

lemma independent_polynomials [Infinite k] (hb : LinearIndependent F b)
    (p : idx → MvPolynomial σ F) (h : ∀ x : σ → k, ∑ i ∈ s, b i * aeval x (p i) = 0) :
    ∀ i ∈ s, p i = 0 := by
  classical
  have he : ∑ i ∈ s, C (b i) * MvPolynomial.map (algebraMap F k) (p i) = 0 := by
    apply MvPolynomial.funext
    intro x
    simp only [map_sum,map_mul,eval_C,eval_map,map_zero]
    exact h x
  intro i hi
  apply MvPolynomial.ext
  intro m
  have hm := congrArg (fun q : MvPolynomial σ k => q.coeff m) he
  simp only [coeff_sum,coeff_C_mul,coeff_map] at hm
  change ∑ j ∈ s, b j * algebraMap F k ((p j).coeff m) = 0 at hm
  change (p i).coeff m = 0
  refine linearIndependent_iff'.mp hb s (fun j => (p j).coeff m) ?_ i hi
  simpa only [Algebra.smul_def,mul_comm] using hm

lemma tensor_expansion (x : k ⊗[F] A) (b : Module.Basis idx F k) :
    ∃ (s : Finset idx) (p : idx → A), x = ∑ i ∈ s, b i ⊗ₜ[F] p i := by
  obtain ⟨s,hs⟩ := eq_sum_tensorBasisCoord b (TensorProduct.comm F k A x)
  refine ⟨s,(fun i => tensorBasisCoord b i (TensorProduct.comm F k A x)),?_⟩
  apply (TensorProduct.comm F k A).injective
  rw [map_sum]
  simpa only [TensorProduct.comm_tmul] using hs

lemma sum_mem_extendIdeal (I : Ideal A) (p : idx → A) (h : ∀ i ∈ s, p i ∈ I) :
    (∑ i ∈ s, b i ⊗ₜ[F] p i) ∈ extendIdeal F k I := by
  apply Ideal.sum_mem
  intro i hi
  have he : 1 ⊗ₜ[F] p i ∈ extendIdeal F k I :=
    Ideal.mem_map_of_mem (Algebra.TensorProduct.includeRight : A →ₐ[F] k ⊗[F] A).toRingHom (h i hi)
  simpa only [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul] using
    (extendIdeal F k I).mul_mem_left (b i ⊗ₜ[F] 1) he

end Parametrized

end AlgebraicGeometry.GroupScheme
