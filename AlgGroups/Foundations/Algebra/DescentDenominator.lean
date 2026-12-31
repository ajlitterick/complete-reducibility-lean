import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Generic descent of a finite set of coefficients

After localising a reduced ring at a minimal prime, tensor descent is
linear algebra over a field. Clearing denominators gives simultaneous
regular formulas on a nonempty principal open.
-/

open scoped TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {B A : Type u} [CommRing B] [CommRing A] [Algebra B A] [IsReduced B]

private theorem coefficient_local (hi : Function.Injective (algebraMap B A))
    (P : Ideal B) (hp : P ∈ minimalPrimes B) (a : A)
    (ha : a ⊗ₜ[B] (1 : A) = (1 : A) ⊗ₜ[B] a) :
    ∃ s : B, s ∉ P ∧ ∃ d : B, algebraMap B A s * a = algebraMap B A d := by
  have := hp.1.1
  let K := Localization.AtPrime P
  have : Ring.KrullDimLE 0 K := .of_isLocalization _ hp _
  let : Field K := Ring.KrullDimLE.isField_of_isReduced.toField
  let j := TensorProduct.mk B K A 1
  have hj : j (1 : A) ≠ 0 := by
    intro h
    rw [← j.map_zero] at h
    obtain ⟨s,hs⟩ := (IsLocalizedModule.eq_iff_exists P.primeCompl j).mp h
    simp only [Submonoid.smul_def,Algebra.smul_def,mul_one,mul_zero] at hs
    exact (s.2 : s.val ∉ P) ((hi (hs.trans (map_zero _).symm)) ▸ P.zero_mem)
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one K hj
  let F := (f.restrictScalars B).comp j
  have h1 : F 1 = 1 := hf
  have h : F a ⊗ₜ[B] (1 : A) = (1 : K) ⊗ₜ[B] a := by
    simpa only [LinearMap.rTensor_tmul,h1] using congrArg (F.rTensor A) ha
  obtain ⟨⟨d,s⟩,hs⟩ := IsLocalization.surj P.primeCompl (F a)
  have h' : j (s.val • a) = j (d • (1 : A)) := by
    change (1 : K) ⊗ₜ[B] (s.val • a) = (1 : K) ⊗ₜ[B] (d • (1 : A))
    rw [TensorProduct.tmul_smul, ← h, TensorProduct.smul_tmul',
      ← TensorProduct.smul_tmul, Algebra.smul_def,
      Algebra.smul_def, mul_one, mul_comm, hs]
  obtain ⟨t,ht⟩ := (IsLocalizedModule.eq_iff_exists P.primeCompl j).mp h'
  refine ⟨_,(t * s).2,t.val * d,?_⟩
  simpa only [Submonoid.smul_def,Submonoid.coe_mul,map_mul,Algebra.smul_def,
    mul_one,mul_assoc] using ht

theorem coefficients_local {ι : Type*} [Fintype ι]
    (hi : Function.Injective (algebraMap B A))
    (P : Ideal B) (hp : P ∈ minimalPrimes B) (a : ι → A)
    (ha : ∀ i, a i ⊗ₜ[B] (1 : A) = (1 : A) ⊗ₜ[B] a i) :
    ∃ s : B, s ∉ P ∧ ∀ i, ∃ d : B, algebraMap B A s * a i = algebraMap B A d := by
  have := hp.1.1
  choose s hs d hd using fun i => coefficient_local hi P hp (a i) (ha i)
  refine ⟨∏ i, s i,fun h => ?_,fun i => ?_⟩
  · obtain ⟨i,_,hi⟩ := (show P.IsPrime from inferInstance).prod_mem_iff.mp h
    exact hs i hi
  · obtain ⟨t,ht⟩ := Finset.dvd_prod_of_mem s (Finset.mem_univ i)
    exact ⟨t * d i,by rw [ht,mul_comm (s i),map_mul,mul_assoc,hd,map_mul]⟩

end AlgebraicGeometry.GroupScheme
