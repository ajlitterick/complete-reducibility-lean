/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Foundations.Linear

/-!
# Smoothness and reducedness

* `Algebra.Smooth.isReduced_of_field`: a smooth algebra over a field is reduced. The proof uses
  Mathlib's theorem that smooth base change commutes with integral closure
  (`TensorProduct.toIntegralClosure_bijective_of_smooth`), applied to `k ⊆ k[X]`: if `s ∈ S` is
  nilpotent then `s ⊗ X` is integral over `S`, hence lies in `S ⊗ k`, which forces `s = 0`.
* `AlgebraicGeometry.isReduced_of_smooth_of_field`: a scheme smooth over a field is reduced.
* `AlgebraicGeometry.GroupScheme.smooth_GLScheme`: `GL_n` is smooth over any commutative ring.
-/

open Polynomial TensorProduct

namespace Algebra.Smooth

/-- An element of `k[X]` integral over a field `k` is constant. -/
lemma natDegree_eq_zero_of_isIntegral {k : Type*} [Field k] {q : k[X]}
    (hq : IsIntegral k q) : q.natDegree = 0 := by
  by_contra h
  have ht : Transcendental k q :=
    Polynomial.transcendental q h
      (mem_nonZeroDivisors_of_ne_zero (by
        intro h0
        apply h
        have : q = 0 := leadingCoeff_eq_zero.mp h0
        simp [this]))
  exact ht hq.isAlgebraic

/-- A smooth algebra over a field is reduced. -/
theorem isReduced_of_field (k S : Type*) [Field k] [CommRing S] [Algebra k S]
    [Algebra.Smooth k S] : IsReduced S := by
  refine ⟨fun s ⟨n, hn⟩ => ?_⟩
  -- the nilpotent element `s ⊗ X`
  set x : S ⊗[k] k[X] := s ⊗ₜ[k] (X : k[X]) with hx
  have hxn : x ^ n = 0 := by
    rw [hx, Algebra.TensorProduct.tmul_pow, hn]; simp
  have hint : IsIntegral S x :=
    ⟨X ^ n, monic_X_pow n, by simp [hxn]⟩
  have hbij := TensorProduct.toIntegralClosure_bijective_of_smooth (R := k) (S := S)
    (B := k[X])
  obtain ⟨z, hz⟩ := hbij.2 ⟨x, hint⟩
  have hz' : Algebra.TensorProduct.map (AlgHom.id S S) (integralClosure k k[X]).val z = x :=
    congrArg Subtype.val hz
  -- the `S`-linear coefficient-of-`X` map
  let φ : S ⊗[k] k[X] →ₗ[S] S :=
    (TensorProduct.AlgebraTensorModule.rid k S S).toLinearMap ∘ₗ
      LinearMap.baseChange S (Polynomial.lcoeff k 1)
  have hφ : ∀ (t : S) (q : k[X]), φ (t ⊗ₜ[k] q) = q.coeff 1 • t := by
    intro t q
    simp [φ, TensorProduct.AlgebraTensorModule.rid_tmul, Algebra.smul_def]
  have hzero : ∀ z : S ⊗[k] integralClosure k k[X],
      φ (Algebra.TensorProduct.map (AlgHom.id S S) (integralClosure k k[X]).val z) = 0 := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul t q =>
      have h0 := natDegree_eq_zero_of_isIntegral q.2
      have : (q : k[X]).coeff 1 = 0 :=
        coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hφ, this]
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  have hzero := hzero z
  rw [hz'] at hzero
  have := hφ s X
  rw [← hx, hzero] at this
  simpa using this.symm

end Algebra.Smooth

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry

/-- A smooth ring hom out of a field has reduced target. -/
lemma isReduced_of_ringHom_smooth_of_isField {A B : Type*} [CommRing A] [CommRing B]
    (g : A →+* B) (hA : IsField A) (hg : g.Smooth) : _root_.IsReduced B := by
  let : Field A := hA.toField
  let : Algebra A B := g.toAlgebra
  have : Algebra.Smooth A B := hg
  exact Algebra.Smooth.isReduced_of_field A B

/-- A scheme smooth over a field is reduced. -/
theorem isReduced_of_smooth_of_field {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) [Smooth f] : IsReduced X := by
  suffices H : ∀ i, IsReduced (X.affineCover.X i) from IsReduced.of_openCover _ X.affineCover
  intro i
  have hs : Smooth (X.affineCover.f i ≫ f) := inferInstance
  have hK : IsField Γ(Spec (.of K), ⊤) :=
    (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.toMulEquiv.isField
      (Field.toIsField K)
  have h := HasRingHomProperty.appTop @Smooth (X.affineCover.f i ≫ f) hs
  have : _root_.IsReduced Γ(X.affineCover.X i, ⊤) :=
    isReduced_of_ringHom_smooth_of_isField _ hK h
  exact isReduced_of_isAffine_isReduced _

namespace GroupScheme

/-- `GL_n` is smooth over any commutative ring. -/
instance smooth_GLScheme (R : Type u) [CommRing R] (n : Type) [Fintype n] [DecidableEq n] :
    Smooth (GLScheme R n).hom := by
  have h1 : Algebra.IsStandardSmooth R (GLHopf R n) := by
    have : Algebra.IsStandardSmooth R (MatBialg R n) := inferInstance
    have : Algebra.IsStandardSmooth (MatBialg R n) (GLHopf R n) :=
      Algebra.IsStandardSmooth.localization_away (detPoly R n)
    exact Algebra.IsStandardSmooth.trans R (MatBialg R n) (GLHopf R n)
  have : Algebra.Smooth R (GLHopf R n) := inferInstance
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap R (GLHopf R n))))
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.mpr inferInstance

end GroupScheme
end AlgebraicGeometry
