/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Lie.FixedUnipotent

/-!
# Tangent vectors of `J`-invariant curves lie in `Lie(C_G(J)_red)`

Let `ψ : A → k[X]` be an algebra map with `ψ(a)(0) = ε(a)` (a curve in `G` through `1`) which is
invariant under conjugation by `J ≤ G(k)`. Then `ψ` kills the centraliser ideal of `J` and its
radical (`k[X]` is reduced), so its tangent vector `a ↦ coeff₁ ψ(a)` at `0` lies in
`Lie(C_G(J)_red)`.

## Main results

* `curveTangent`: the tangent vector `a ↦ (ψ a).coeff 1` of a pointed curve.
* `curveTangent_mem_lieCentraliserRed` (**curve lemma**).
-/

open CategoryTheory AlgebraicGeometry WithConv Polynomial

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

/-- The tangent vector at `0` of a curve `ψ : A → k[X]` through the identity. -/
noncomputable def curveTangent (ψ : A →ₐ[k] k[X])
    (hψ : ∀ a, (ψ a).coeff 0 = Coalgebra.counit (R := k) a) : PointDerivation k A where
  toLinearMap := (Polynomial.lcoeff k 1).comp ψ.toLinearMap
  leibniz a b := by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Polynomial.lcoeff_apply, map_mul,
      Polynomial.coeff_mul, ← hψ]
    rw [Finset.Nat.antidiagonal_succ]
    simp

@[simp]
lemma curveTangent_apply (ψ : A →ₐ[k] k[X])
    (hψ : ∀ a, (ψ a).coeff 0 = Coalgebra.counit (R := k) a) (a : A) :
    curveTangent ψ hψ a = (ψ a).coeff 1 := rfl

/-- A `J`-invariant curve kills the centraliser ideal of `J`. -/
lemma centraliserPtsIdeal_le_ker (J : Subgroup (WithConv (A →ₐ[k] k))) (ψ : A →ₐ[k] k[X])
    (hJ : ∀ g ∈ J, ∀ a, ψ (conjAlgEquiv g a) = ψ a) :
    centraliserPtsIdeal J ≤ RingHom.ker (ψ : A →+* k[X]) := by
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨g, hg, a, rfl⟩
  simp [RingHom.mem_ker, hJ g hg a]

/-- **Curve lemma.** The tangent vector at `0` of a `J`-invariant curve through `1` lies in
`Lie(C_G(J)_red)`. -/
theorem curveTangent_mem_lieCentraliserRed (J : Subgroup (WithConv (A →ₐ[k] k)))
    (ψ : A →ₐ[k] k[X]) (hψ : ∀ a, (ψ a).coeff 0 = Coalgebra.counit (R := k) a)
    (hJ : ∀ g ∈ J, ∀ a, ψ (conjAlgEquiv g a) = ψ a) :
    curveTangent ψ hψ ∈ lieCentraliserRed J := by
  intro x hx
  have hle : (centraliserPtsIdeal J).radical ≤ RingHom.ker (ψ : A →+* k[X]) := by
    rw [← (RingHom.ker_isPrime (ψ : A →+* k[X])).isRadical.radical]
    exact Ideal.radical_mono (centraliserPtsIdeal_le_ker J ψ hJ)
  have h0 : ψ x = 0 := hle hx
  simp [h0]

end AlgebraicGeometry.GroupScheme
