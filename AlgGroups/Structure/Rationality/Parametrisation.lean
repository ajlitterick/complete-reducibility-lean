/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Rationality.ExtendedKernels
import AlgGroups.Structure.Dynamic.DefinedOver

/-! # Descent of a closed image

If the geometric points of a closed subgroup are parametrised over F
by a geometrically reduced affine scheme of finite type, the subgroup
is defined over F. The parametrisation need not be a homomorphism.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

variable {D : Type u} [CommRing D] [Algebra F D] {H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

variable (F k A₀) in
noncomputable def fromGround : WithConv (A₀ →ₐ[F] k) ≃* (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k)) :=
  (extPts F k A₀ k).symm.trans Spec.mapMulEquiv

/-- Parametrisation on geometric points by an affine F-scheme. -/
def Parametrizes (u : WithConv (A₀ →ₐ[F] D)) (H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))) : Prop :=
  ∀ x, x ∈ H ↔ ∃ g : D →ₐ[F] k, fromGround F k A₀ (convPost F A₀ g u) = x

theorem fromGround_extPts (x : WithConv ((k ⊗[F] A₀) →ₐ[k] k)) :
    fromGround F k A₀ (extPts F k A₀ k x) = Spec.mapMulEquiv x := by
  rw [fromGround, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]

theorem fromGround_post (u : WithConv (A₀ →ₐ[F] D)) (g : (k ⊗[F] D) →ₐ[k] k) :
    fromGround F k A₀
      (convPost F A₀ ((g.restrictScalars F).comp Algebra.TensorProduct.includeRight) u) =
      Spec.mapMulEquiv (toConv (g.comp (extendAlgHom k u.ofConv))) := by
  rw [← fromGround_extPts]
  apply congrArg (fromGround F k A₀)
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro a
  rw [extPts_apply, convPost_ofConv_apply]
  change g (1 ⊗ₜ[F] u.ofConv a) = g (extendAlgHom k u.ofConv (1 ⊗ₜ[F] a))
  rw [extendAlgHom_tmul]

theorem Parametrizes.vanishing [IsAlgClosed k] [Algebra.FiniteType F D]
    [_root_.IsReduced (k ⊗[F] D)] {u : WithConv (A₀ →ₐ[F] D)} (h : Parametrizes u H) :
    vanishingIdeal k (k ⊗[F] A₀) (algPoints (A := (k ⊗[F] A₀)) H) =
      extendIdeal F k (RingHom.ker u.ofConv.toRingHom) := by
  suffices he : vanishingIdeal k (k ⊗[F] A₀) (algPoints (A := (k ⊗[F] A₀)) H) =
      RingHom.ker (extendAlgHom k u.ofConv).toRingHom from he.trans (extendAlgHom_ker k _)
  ext a
  constructor
  · intro ha
    apply IsNilpotent.eq_zero
    apply isNilpotent_of_forall_algHom_eq_zero (k := k)
    intro g
    exact ha (toConv (g.comp (extendAlgHom k u.ofConv)))
      ((h _).mpr ⟨_, fromGround_post u g⟩)
  · intro ha x hx
    obtain ⟨g, hg⟩ := (h (Spec.mapMulEquiv x)).mp hx
    let z : (k ⊗[F] D) →ₐ[k] k := Algebra.TensorProduct.lift (AlgHom.id k k) g
      fun _ _ => Commute.all _ _
    have hz : (z.restrictScalars F).comp Algebra.TensorProduct.includeRight = g := by
      apply AlgHom.ext
      intro b
      change z (1 ⊗ₜ[F] b) = g b
      unfold z
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rw [← hz, fromGround_post] at hg
    obtain rfl := (Spec.mapMulEquiv (R := k) (S := (k ⊗[F] A₀)) (T := k)).injective hg
    change z (extendAlgHom k u.ofConv a) = 0
    rw [show extendAlgHom k u.ofConv a = 0 from ha, map_zero]

theorem Parametrizes.defined [IsAlgClosed k] [Algebra.FiniteType F D]
    [_root_.IsReduced (k ⊗[F] D)] {u : WithConv (A₀ →ₐ[F] D)} (h : Parametrizes u H)
    (hc : IsZariskiClosedPoints (algPoints (A := (k ⊗[F] A₀)) H)) : IsDefinedOver F H :=
  ⟨hc, _, h.vanishing⟩

end AlgebraicGeometry.GroupScheme
