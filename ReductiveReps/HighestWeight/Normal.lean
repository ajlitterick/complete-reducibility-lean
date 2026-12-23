/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
import AlgGroups.Structure.Dynamic.DynamicSmooth

/-!
# Smooth domains over a field are integrally closed

* `isIntegrallyClosed_of_etale`: an étale domain over an integrally closed domain is integrally closed.
* `isIntegrallyClosed_of_smooth`: a smooth domain over a field is integrally closed.
* `isIntegrallyClosed_hopf`: the coordinate ring of a connected linear algebraic group over an algebraically closed field is integrally closed.
-/

universe u

open TensorProduct

namespace AlgebraicGeometry
namespace GroupScheme

theorem isIntegrallyClosed_of_etale (R S : Type*) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [CommRing S] [IsDomain S] [Algebra R S]
    [Algebra.Etale R S] : IsIntegrallyClosed S := by
  let K := FractionRing R
  let L := FractionRing S
  have hflat : Module.Flat R S := inferInstance
  have : Module.IsTorsionFree R S := inferInstance
  have hinj : Function.Injective (algebraMap R S) := FaithfulSMul.algebraMap_injective R S
  let _ : Algebra K L := (IsFractionRing.lift (K := K) (g := (algebraMap S L).comp (algebraMap R S))
    ((IsFractionRing.injective S L).comp hinj)).toAlgebra
  have : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq fun r => (IsFractionRing.lift_algebraMap _ r).symm
  let T := S ⊗[R] K
  let f : T →ₐ[S] L := Algebra.TensorProduct.lift (Algebra.ofId S L) (IsScalarTower.toAlgHom R K L) fun _ _ => Commute.all _ _
  have hf : ∀ s c, f (s ⊗ₜ c) = algebraMap S L s * algebraMap K L c := fun s c => rfl
  have hST : Function.Injective (algebraMap S T) := by
    have h := Module.Flat.lTensor_preserves_injective_linearMap (M := S) (Algebra.linearMap R K) (IsFractionRing.injective R K)
    intro x y hxy
    have h1 : (Algebra.linearMap R K).lTensor S (x ⊗ₜ 1) = (Algebra.linearMap R K).lTensor S (y ⊗ₜ 1) := by
      rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, Algebra.linearMap_apply, map_one]; exact hxy
    have h2 := congrArg (TensorProduct.rid R S) (h h1)
    rwa [TensorProduct.rid_tmul, TensorProduct.rid_tmul, one_smul, one_smul] at h2
  have hRT : ∀ r : R, algebraMap R T r = (1 : S) ⊗ₜ[R] algebraMap R K r := fun r => by
    rw [IsScalarTower.algebraMap_apply R S T, Algebra.algebraMap_eq_smul_one (A := K), ← smul_tmul, ← Algebra.algebraMap_eq_smul_one]; rfl
  -- every element of `T` is `s ⊗ 1 / r`
  have hT : ∀ t : T, ∃ (s : S) (r : R), r ≠ 0 ∧ algebraMap R T r * t = algebraMap S T s := fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul s c =>
      obtain ⟨a, r, hr, rfl⟩ := IsFractionRing.div_surjective (A := R) c
      refine ⟨a • s, r, nonZeroDivisors.ne_zero hr, ?_⟩
      have hr0 : algebraMap R K r ≠ 0 := fun h => nonZeroDivisors.ne_zero hr (IsFractionRing.injective R K (h.trans (map_zero _).symm))
      rw [hRT, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_div_cancel₀ _ hr0, Algebra.algebraMap_eq_smul_one (A := K), ← smul_tmul]
      rfl
    | add x y hx hy =>
      obtain ⟨s, r, hr, h⟩ := hx; obtain ⟨s', r', hr', h'⟩ := hy
      refine ⟨r' • s + r • s', r * r', mul_ne_zero hr hr', ?_⟩
      rw [Algebra.smul_def, Algebra.smul_def, map_add, map_mul, map_mul, map_mul, ← h, ← h', ← IsScalarTower.algebraMap_apply R S T,
        ← IsScalarTower.algebraMap_apply R S T]
      ring
  have hfinj : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun t ht => ?_
    obtain ⟨s, r, hr, h⟩ := hT t
    have h1 : algebraMap S L s = 0 := by
      have := congrArg f h
      rwa [map_mul, ht, mul_zero, AlgHom.commutes, eq_comm] at this
    have h2 : s = 0 := IsFractionRing.injective S L (h1.trans (map_zero _).symm)
    rw [h2, map_zero] at h
    have hu : IsUnit (algebraMap R T r) := by
      have h3 : algebraMap R K r ≠ 0 := fun h => hr (IsFractionRing.injective R K (h.trans (map_zero _).symm))
      refine IsUnit.of_mul_eq_one ((1 : S) ⊗ₜ[R] (algebraMap R K r)⁻¹) ?_
      rw [hRT, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_inv_cancel₀ h3]; rfl
    exact hu.mul_right_eq_zero.1 h
  have : Module.Finite K (K ⊗[R] S) := Algebra.FormallyUnramified.finite_of_free K (K ⊗[R] S)
  have halg : ∀ s : S, IsAlgebraic R s := fun s => by
    have h1 : _root_.IsIntegral K ((1 : K) ⊗ₜ[R] s) := Algebra.IsIntegral.isIntegral _
    have h2 : IsAlgebraic R ((1 : K) ⊗ₜ[R] s) := (IsFractionRing.isAlgebraic_iff R K _).2 h1.isAlgebraic
    refine (isAlgebraic_algHom_iff (Algebra.TensorProduct.includeRight : S →ₐ[R] K ⊗[R] S) fun x y hxy => hST ?_).1 h2
    exact congrArg (Algebra.TensorProduct.comm R K S) hxy
  rw [isIntegrallyClosed_iff L]
  intro x hx
  obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := S) x
  obtain ⟨r, hr, s', hs'⟩ := (halg s).exists_ne_zero_dvd hs
  have hr0 : algebraMap R K r ≠ 0 := fun h => hr (IsFractionRing.injective R K (h.trans (map_zero _).symm))
  let y : T := (a * s') ⊗ₜ (algebraMap R K r)⁻¹
  have hy : f y = algebraMap S L a / algebraMap S L s := by
    have h1 : algebraMap S L s ≠ 0 := fun h => nonZeroDivisors.ne_zero hs (IsFractionRing.injective S L (h.trans (map_zero _).symm))
    have h2 : algebraMap K L (algebraMap R K r) = algebraMap S L s * algebraMap S L s' := by
      rw [← IsScalarTower.algebraMap_apply R K L, ← map_mul, ← hs', ← IsScalarTower.algebraMap_apply R S L]
    have h3 : algebraMap S L s * algebraMap S L s' ≠ 0 := by rw [← h2]; exact (map_ne_zero _).2 hr0
    have h4 : algebraMap S L s' ≠ 0 := right_ne_zero_of_mul h3
    rw [hf, map_inv₀, h2, map_mul, ← div_eq_mul_inv, mul_div_mul_right _ _ h4]
  have hyint : _root_.IsIntegral S y := (isIntegral_algHom_iff f hfinj).1 (by rw [hy]; exact hx)
  obtain ⟨z, hz⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth (R := R) (S := S) (B := K)).2 ⟨y, hyint⟩
  have hz' : Algebra.TensorProduct.map (AlgHom.id S S) (integralClosure R K).val z = y := congrArg Subtype.val hz
  have key : ∀ z : S ⊗[R] integralClosure R K, ∃ s : S, Algebra.TensorProduct.map (AlgHom.id S S) (integralClosure R K).val z = algebraMap S T s := fun z => by
    induction z using TensorProduct.inductionOn with
    | tmul s c =>
      obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1 c.2
      refine ⟨r • s, ?_⟩
      have h1 : (integralClosure R K).val c = r • (1 : K) := by rw [← Algebra.algebraMap_eq_smul_one, hr]; rfl
      rw [Algebra.TensorProduct.map_tmul, h1, ← smul_tmul]
      rfl
    | add x y hx hy => obtain ⟨s, h⟩ := hx; obtain ⟨s', h'⟩ := hy; exact ⟨s + s', by rw [map_add, map_add, h, h']⟩
  obtain ⟨s₀, h₀⟩ := key z
  exact ⟨s₀, by rw [← hy, ← hz', h₀, AlgHom.commutes]⟩

theorem isIntegrallyClosed_of_smooth (k A : Type*) [Field k] [CommRing A] [IsDomain A] [Algebra k A] [Algebra.Smooth k A] : IsIntegrallyClosed A := by
  let K := FractionRing A
  rw [isIntegrallyClosed_iff K]
  intro x hx
  -- the ideal of denominators
  let D : Ideal A :=
    { carrier := {a | ∃ b, algebraMap A K b = algebraMap A K a * x}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun {a a'} ⟨b, h⟩ ⟨b', h'⟩ => ⟨b + b', by rw [map_add, map_add, h, h', add_mul]⟩
      smul_mem' := fun c a ⟨b, h⟩ => ⟨c * b, by rw [smul_eq_mul, map_mul, map_mul, h, mul_assoc]⟩ }
  suffices D = ⊤ by
    obtain ⟨b, hb⟩ : (1 : A) ∈ D := this ▸ trivial
    exact ⟨b, by rw [hb, map_one, one_mul]⟩
  by_contra hD
  obtain ⟨m, hm, hDm⟩ := D.exists_le_maximal hD
  have := hm.isPrime
  obtain ⟨f, hfm, hf⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth k m
  have hf0 : f ≠ 0 := fun h => hfm (h ▸ zero_mem _)
  have hle : Submonoid.powers f ≤ nonZeroDivisors A := powers_le_nonZeroDivisors_of_noZeroDivisors hf0
  let C := Localization.Away f
  have : IsDomain C := IsLocalization.isDomain_localization hle
  obtain ⟨n, φ, -, hφ⟩ := RingHom.IsStandardSmooth.exists_etale_mvPolynomial (f := algebraMap k C) (RingHom.isStandardSmooth_algebraMap.2 hf)
  let _ : Algebra (MvPolynomial (Fin n) k) C := φ.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin n) k) C := hφ
  have hC : IsIntegrallyClosed C := isIntegrallyClosed_of_etale (MvPolynomial (Fin n) k) C
  have hu : ∀ y : Submonoid.powers f, IsUnit (algebraMap A K y) := fun y => IsLocalization.map_units K ⟨y.1, hle y.2⟩
  let _ : Algebra C K := (IsLocalization.lift (M := Submonoid.powers f) hu : C →+* K).toAlgebra
  have : IsScalarTower A C K := IsScalarTower.of_algebraMap_eq fun a => (IsLocalization.lift_eq hu a).symm
  have : IsFractionRing C K := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers f) C K
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hx.tower_top (A := C))
  obtain ⟨a, ⟨_, N, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers f) c
  refine hfm (hm.isPrime.mem_of_pow_mem N (hDm ⟨a, ?_⟩))
  rw [← hc, IsScalarTower.algebraMap_apply A C K, IsScalarTower.algebraMap_apply A C K (f ^ N), ← map_mul]
  congr 1
  exact (IsLocalization.mk'_spec' C a (⟨f ^ N, N, rfl⟩ : Submonoid.powers f)).symm

/-- The coordinate ring of a connected linear algebraic group is integrally closed. -/
theorem isIntegrallyClosed_hopf {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A] :
    IsIntegrallyClosed A := by
  have := smooth_of_reduced_hopfAlgebra (k := k) (A := A)
  exact isIntegrallyClosed_of_smooth k A

end GroupScheme
end AlgebraicGeometry
