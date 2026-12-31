/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Rationality.Parametrisation
import AlgGroups.Structure.Rationality.GroundSubgroup

/-! # A closed product of two defined subgroups is defined -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

variable {P Q H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

theorem IsDefinedOver.parametrization (h : IsDefinedOver F H) :
    ∃ I : Ideal A₀, _root_.IsReduced (k ⊗[F] (A₀ ⧸ I)) ∧
      Parametrizes (toConv (Ideal.Quotient.mkₐ F I)) H := by
  obtain ⟨I, hi, hr⟩ := h.exists_ideal
  refine ⟨I, isReduced_tensorQuotient F k I, ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := (k ⊗[F] A₀)) (T := k)).surjective y
  rw [hi, killsIdeal_map_includeRight_iff]
  constructor
  · intro hx
    refine ⟨Ideal.Quotient.liftₐ I _ hx, ?_⟩
    rw [← fromGround_extPts]
    apply congrArg (fromGround F k A₀)
    apply WithConv.ofConv_injective
    apply AlgHom.ext
    intro a
    rw [convPost_ofConv_apply]
    exact AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp I (extPts F k A₀ k x).ofConv hx) a
  · rintro ⟨g, hg⟩ a ha
    rw [← fromGround_extPts] at hg
    rw [← (fromGround F k A₀).injective hg, convPost_ofConv_apply]
    change g (Ideal.Quotient.mk I a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]

variable {D E : Type u} [CommRing D] [CommRing E] [Algebra F D] [Algebra F E]

noncomputable def multiplyParams (u : WithConv (A₀ →ₐ[F] D)) (v : WithConv (A₀ →ₐ[F] E)) :
    WithConv (A₀ →ₐ[F] D ⊗[F] E) :=
  convPost F A₀ Algebra.TensorProduct.includeLeft u *
  convPost F A₀ Algebra.TensorProduct.includeRight v

theorem Parametrizes.mul {u : WithConv (A₀ →ₐ[F] D)} {v : WithConv (A₀ →ₐ[F] E)}
    (hp : Parametrizes u P) (hq : Parametrizes v Q) (hp' : P ≤ H) (hq' : Q ≤ H)
    (hm : ∀ z ∈ H, ∃ x ∈ P, ∃ y ∈ Q, x * y = z) : Parametrizes (multiplyParams u v) H := by
  intro z
  constructor
  · intro hz
    obtain ⟨x, hx, y, hy, rfl⟩ := hm z hz
    obtain ⟨f, rfl⟩ := (hp _).mp hx
    obtain ⟨g, rfl⟩ := (hq _).mp hy
    let m := Algebra.TensorProduct.productMap f g
    have hf : m.comp Algebra.TensorProduct.includeLeft = f := by
      apply AlgHom.ext
      intro a
      change Algebra.TensorProduct.productMap f g (a ⊗ₜ[F] (1 : E)) = f a
      rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
    have hg : m.comp Algebra.TensorProduct.includeRight = g := by
      apply AlgHom.ext
      intro a
      change Algebra.TensorProduct.productMap f g ((1 : D) ⊗ₜ[F] a) = g a
      rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul]
    exact ⟨m, by rw [multiplyParams, map_mul, convPost_comp, convPost_comp, hf, hg, map_mul]⟩
  · rintro ⟨m, rfl⟩
    rw [multiplyParams, map_mul, convPost_comp, convPost_comp, map_mul]
    exact H.mul_mem (hp' ((hp _).mpr ⟨_, rfl⟩)) (hq' ((hq _).mpr ⟨_, rfl⟩))

/-- Setwise product suffices, even without normality or commutation. -/
theorem IsDefinedOver.of_mul [IsAlgClosed k] [Algebra.FiniteType F A₀]
    (hp : IsDefinedOver F P) (hq : IsDefinedOver F Q) (hp' : P ≤ H) (hq' : Q ≤ H)
    (hc : IsZariskiClosedPoints (algPoints (A := (k ⊗[F] A₀)) H))
    (hm : ∀ z ∈ H, ∃ x ∈ P, ∃ y ∈ Q, x * y = z) : IsDefinedOver F H := by
  obtain ⟨I, hi, hu⟩ := hp.parametrization
  obtain ⟨J, hj, hv⟩ := hq.parametrization
  have : Algebra.FiniteType F ((A₀ ⧸ I) ⊗[F] (A₀ ⧸ J)) := algebraFiniteType_tensorProduct
  have : _root_.IsReduced (k ⊗[F] ((A₀ ⧸ I) ⊗[F] (A₀ ⧸ J))) := isReduced_tensor_extended
  exact (hu.mul hv hp' hq' hm).defined hc

end AlgebraicGeometry.GroupScheme
