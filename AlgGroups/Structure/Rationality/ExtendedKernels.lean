/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Rationality.ScalarQuotient

/-! # Scalar extension of kernels and products of geometrically reduced algebras -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {D E : Type u} [CommRing D] [CommRing E] [Algebra F D] [Algebra F E]

variable (k) in
noncomputable abbrev extendAlgHom (f : D →ₐ[F] E) : (k ⊗[F] D) →ₐ[k] (k ⊗[F] E) :=
  Algebra.TensorProduct.map (AlgHom.id k k) f

theorem extendAlgHom_tmul (f : D →ₐ[F] E) (t : k) (x : D) :
    extendAlgHom k f (t ⊗ₜ[F] x) = t ⊗ₜ[F] f x :=
  Algebra.TensorProduct.map_tmul _ _ _ _

variable (k) in
theorem extendAlgHom_ker (f : D →ₐ[F] E) :
    RingHom.ker (extendAlgHom k f).toRingHom = (RingHom.ker f.toRingHom).map
      (Algebra.TensorProduct.includeRight : D →ₐ[F] k ⊗[F] D).toRingHom := by
  let I := RingHom.ker f.toRingHom
  let J : Ideal (k ⊗[F] D) := I.map Algebra.TensorProduct.includeRightRingHom
  let g := Ideal.Quotient.liftₐ I f (fun _ h => h)
  have hg : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have h : Function.Injective (extendAlgHom k g) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := k) g.toLinearMap hg
  let e := Algebra.TensorProduct.tensorQuotientEquiv (R := F) k D k I
  have he (x : k ⊗[F] D) :
      extendAlgHom k g (e.symm (Ideal.Quotient.mk J x)) = extendAlgHom k f x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | tmul t a =>
      have he' : e (t ⊗ₜ[F] Ideal.Quotient.mk I a) =
          Ideal.Quotient.mk J (t ⊗ₜ[F] a) :=
        Algebra.TensorProduct.tensorQuotientEquiv_apply_tmul (R := F) k D k I t a
      rw [← he', e.symm_apply_apply, extendAlgHom_tmul, extendAlgHom_tmul]
      rfl
  ext x
  change extendAlgHom k f x = 0 ↔ x ∈ J
  rw [← he, map_eq_zero_iff _ h, map_eq_zero_iff _ e.symm.injective, Ideal.Quotient.eq_zero_iff_mem]

theorem isReduced_tensor_extended [IsAlgClosed k] [Algebra.FiniteType F D]
    [_root_.IsReduced (k ⊗[F] D)] [_root_.IsReduced (k ⊗[F] E)] :
    _root_.IsReduced (k ⊗[F] (D ⊗[F] E)) := by
  have : _root_.IsReduced ((k ⊗[F] D) ⊗[k] (k ⊗[F] E)) :=
    isReduced_tensorProduct_of_isAlgClosed
  let e := (Algebra.TensorProduct.cancelBaseChange F k k (k ⊗[F] D) E).trans
    (Algebra.TensorProduct.assoc F F k k D E)
  exact isReduced_of_injective e.symm e.symm.injective

end AlgebraicGeometry.GroupScheme
