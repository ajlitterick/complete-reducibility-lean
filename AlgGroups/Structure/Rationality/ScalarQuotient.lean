/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Dynamic.Pushforward
import AlgGroups.Structure.Tori.TorusCent
import Mathlib.RingTheory.TensorProduct.Quotient

/-! # Closed subgroups and scalar extension

We work with the base change of the quotient map. Its kernel is the
extended ideal. This avoids treating two isomorphic presentations
of the quotient as definitionally equal.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

section General

variable {A D : Type u} [CommRing A] [CommRing D] [HopfAlgebra k A] [HopfAlgebra k D]

/-- Lift a cocharacter along any closed immersion expressed by its
surjective coordinate map. -/
theorem exists_cocharPush_of_ker (f : A →ₐc[k] D) (hf : Function.Surjective f)
    {I : Ideal A} (hI : RingHom.ker f.toAlgHom.toRingHom = I)
    {c : Cocharacter k (Spec[k] A)} (hc : CocharFactorsThrough I c) :
    ∃ d : Cocharacter k (Spec[k] D), cocharPush f d = c := by
  have : I.IsHopfIdeal k := hI ▸ isHopfIdeal_ker_bialgHom f
  let e := quotBialgEquivOfKerEq f hf I hI
  let d := cocharPush e.symm.toBialgHom (cocharRestrict I c hc)
  have he : cocharAlg k (cocharPush f d) = cocharAlg k c := by
    apply AlgHom.ext
    intro a
    rw [cocharAlg_cocharPush]
    change cocharAlg k (cocharPush e.symm.toBialgHom (cocharRestrict I c hc)) (f a) = _
    rw [cocharAlg_cocharPush]
    have ht : e.symm.toBialgHom (f a) = Ideal.Quotient.mk I a :=
      e.symm_apply_apply (Ideal.Quotient.mk I a)
    rw [ht, cocharAlg_cocharRestrict]
  refine ⟨d, Cocharacter.ext k ?_⟩
  rw [← mapMulEquiv_cocharAlg, he, mapMulEquiv_cocharAlg]

end General

variable (F k) in
/-- Extension of an ideal along A₀ → k ⊗ A₀. -/
noncomputable abbrev extendIdeal (I : Ideal A₀) : Ideal (k ⊗[F] A₀) :=
  I.map (Algebra.TensorProduct.includeRight : A₀ →ₐ[F] (k ⊗[F] A₀))

variable (F k) in
/-- The scalar extension of the Hopf quotient map. -/
noncomputable def scalarQuotient (I : Ideal A₀) [I.IsHopfIdeal F] :
    (k ⊗[F] A₀) →ₐc[k] (k ⊗[F] (A₀ ⧸ I)) :=
  Bialgebra.TensorProduct.map (BialgHom.id k k) (Bialgebra.Quotient.mkBialgHom (R := F) I)

variable (F k) (I : Ideal A₀) [I.IsHopfIdeal F]

theorem scalarQuotient_tmul (t : k) (a : A₀) :
    scalarQuotient F k I (t ⊗ₜ[F] a) = t ⊗ₜ[F] Ideal.Quotient.mk I a := by
  rw [scalarQuotient, Bialgebra.TensorProduct.map_tmul, BialgHom.id_apply,
    Bialgebra.Quotient.mkBialgHom_apply]

theorem scalarQuotient_surjective : Function.Surjective (scalarQuotient F k I) := by
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    exact ⟨x' + y', map_add _ _ _⟩
  | tmul t a =>
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨_, scalarQuotient_tmul F k I t b⟩

theorem scalarQuotient_ker :
    RingHom.ker (scalarQuotient F k I).toAlgHom.toRingHom = extendIdeal F k I := by
  let e : (k ⊗[F] (A₀ ⧸ I)) ≃ₐ[k] ((k ⊗[F] A₀) ⧸ extendIdeal F k I) :=
    Algebra.TensorProduct.tensorQuotientEquiv (R := F) k A₀ k I
  have he (x : (k ⊗[F] A₀)) : e (scalarQuotient F k I x) = Ideal.Quotient.mk (extendIdeal F k I) x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul t a =>
      rw [scalarQuotient_tmul]
      exact Algebra.TensorProduct.tensorQuotientEquiv_apply_tmul (R := F) k A₀ k I t a
  ext x
  change scalarQuotient F k I x = 0 ↔ x ∈ extendIdeal F k I
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← he, map_eq_zero_iff e e.injective]

theorem isHopfIdeal_extendIdeal : (extendIdeal F k I).IsHopfIdeal k :=
  scalarQuotient_ker F k I ▸ isHopfIdeal_ker_bialgHom (scalarQuotient F k I)

omit [I.IsHopfIdeal F] in
theorem isReduced_tensorQuotient [_root_.IsReduced ((k ⊗[F] A₀) ⧸ extendIdeal F k I)] :
    _root_.IsReduced (k ⊗[F] (A₀ ⧸ I)) :=
  let e : (k ⊗[F] (A₀ ⧸ I)) ≃ₐ[k] ((k ⊗[F] A₀) ⧸ extendIdeal F k I) :=
    Algebra.TensorProduct.tensorQuotientEquiv (R := F) k A₀ k I
  isReduced_of_injective e e.injective

end AlgebraicGeometry.GroupScheme
