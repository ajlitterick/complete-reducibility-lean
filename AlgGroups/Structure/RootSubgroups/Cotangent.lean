/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Foundations.LieAlgebra
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.FiniteType
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Point derivations and the cotangent space at the identity

For a commutative Hopf algebra `B` over a commutative ring `R`, let `𝔪 = ker ε` be the augmentation
ideal of the counit `ε`. The `R`-module `PointDerivation R B` of point derivations at the identity is
the `R`-linear dual of the cotangent space `𝔪 / 𝔪²`.

## Main definitions and results

* `augIdeal R B`: the augmentation ideal `ker ε`.
* `PointDerivation.toCotangentDual`: `D ↦ (x mod 𝔪² ↦ D x)`, with `PointDerivation.ofCotangentDual`
  the inverse `f ↦ (b ↦ f ((b - ε b) mod 𝔪²))`.
* `PointDerivation.cotangentDualEquiv`:
  `PointDerivation R B ≃ₗ[R] Module.Dual R (augIdeal R B).Cotangent`.
* `PointDerivation.finrank_cotangent_eq`: over a field `k`, if `PointDerivation k B` is
  finite-dimensional, and `𝔪/𝔪²` is finite-dimensional (automatic for `B` of finite type, see
  `PointDerivation.finite_cotangent`), then `finrank k (𝔪/𝔪²) = finrank k (PointDerivation k B)`.
-/

open Module

noncomputable section

namespace AlgebraicGeometry.GroupScheme

universe u

section

variable (R : Type u) (B : Type u) [CommRing R] [CommRing B] [HopfAlgebra R B]

/-- The augmentation ideal `ker ε` of a Hopf algebra. -/
abbrev augIdeal : Ideal B := RingHom.ker (Bialgebra.counitAlgHom R B).toRingHom

variable {R B}

lemma mem_augIdeal {b : B} : b ∈ augIdeal R B ↔ Coalgebra.counit (R := R) b = 0 := by
  simp [augIdeal, RingHom.mem_ker]

namespace PointDerivation

/-- The linear projection `B → 𝔪`, `b ↦ b - ε(b) • 1`. -/
def projAug : B →ₗ[R] augIdeal R B where
  toFun b := ⟨b - algebraMap R B (Coalgebra.counit (R := R) b), by
    simp⟩
  map_add' a b := by
    apply Subtype.ext
    simp only [map_add, Submodule.coe_add]
    ring
  map_smul' r b := by
    apply Subtype.ext
    simp [Algebra.smul_def]
    ring

@[simp] lemma projAug_coe (b : B) :
    (projAug (R := R) b : B) = b - algebraMap R B (Coalgebra.counit (R := R) b) := rfl

/-- The `R`-linear version of `Ideal.toCotangent` for the augmentation ideal. -/
def cotR : augIdeal R B →ₗ[R] (augIdeal R B).Cotangent :=
  ((augIdeal R B).toCotangent).restrictScalars R

@[simp] lemma cotR_apply (x : augIdeal R B) : cotR (R := R) x = (augIdeal R B).toCotangent x := rfl

lemma cotR_surjective : Function.Surjective (cotR (R := R) (B := B)) :=
  Ideal.toCotangent_surjective _

/-- `D ↦ (x mod 𝔪² ↦ D x)`. -/
def toCotangentDual : PointDerivation R B →ₗ[R] Dual R (augIdeal R B).Cotangent where
  toFun D := Ideal.Cotangent.lift (R := R)
    (D.toLinearMap ∘ₗ (augIdeal (R := R) B).subtype.restrictScalars R) (by
    intro x y
    have hx := mem_augIdeal.mp x.2
    have hy := mem_augIdeal.mp y.2
    simp [D.leibniz, hx, hy])
  map_add' D₁ D₂ := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := Ideal.toCotangent_surjective _ x
    rfl
  map_smul' r D := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := Ideal.toCotangent_surjective _ x
    rfl

@[simp] lemma toCotangentDual_apply (D : PointDerivation R B) (x : augIdeal R B) :
    toCotangentDual D ((augIdeal R B).toCotangent x) = D x := rfl

/-- `f ↦ (b ↦ f ((b - ε b) mod 𝔪²))`. -/
def ofCotangentDual (f : Dual R (augIdeal R B).Cotangent) : PointDerivation R B where
  toLinearMap := f ∘ₗ cotR ∘ₗ projAug
  leibniz a b := by
    have key : cotR (R := R) (projAug (a * b)) =
        Coalgebra.counit (R := R) a • cotR (projAug b) +
          Coalgebra.counit (R := R) b • cotR (projAug a) := by
      rw [← map_smul cotR, ← map_smul cotR, ← map_add, ← sub_eq_zero, ← map_sub, cotR_apply,
        Ideal.toCotangent_eq_zero]
      have : ((projAug (R := R) (a * b) -
          (Coalgebra.counit (R := R) a • projAug (R := R) b +
            Coalgebra.counit (R := R) b • projAug (R := R) a) : augIdeal R B) : B) =
          (projAug (R := R) a : B) * projAug (R := R) b := by
        simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul_of_tower, projAug_coe, Bialgebra.counit_mul,
          map_mul, Algebra.smul_def]
        ring
      rw [this, pow_two]
      exact Ideal.mul_mem_mul (projAug (R := R) a).2 (projAug (R := R) b).2
    simp only [LinearMap.comp_apply]
    rw [key, map_add, map_smul, map_smul]
    simp [smul_eq_mul]
    ring

lemma ofCotangentDual_apply (f : Dual R (augIdeal R B).Cotangent) (x : augIdeal R B) :
    ofCotangentDual f x = f ((augIdeal R B).toCotangent x) := by
  have : projAug (R := R) (x : B) = x := by
    apply Subtype.ext
    simp [mem_augIdeal.mp x.2]
  show f (cotR (projAug (R := R) (x : B))) = _
  rw [this]; rfl

/-- The point derivations at the identity are the linear dual of `𝔪/𝔪²`. -/
def cotangentDualEquiv : PointDerivation R B ≃ₗ[R] Dual R (augIdeal R B).Cotangent :=
  { toCotangentDual with
    invFun := ofCotangentDual
    left_inv := fun D => by
      ext b
      have h : (b : B) = algebraMap R B (Coalgebra.counit (R := R) b) + (projAug (R := R) b : B) := by
        simp
      change ofCotangentDual (toCotangentDual D) b = D b
      conv_rhs => rw [h]
      rw [show ∀ x y, D (x + y) = D x + D y from fun x y => D.toLinearMap.map_add x y, D.apply_algebraMap, zero_add]
      show (toCotangentDual D) (cotR (projAug (R := R) b)) = _
      rfl
    right_inv := fun f => by
      apply LinearMap.ext
      intro x
      obtain ⟨y, rfl⟩ := Ideal.toCotangent_surjective _ x
      show toCotangentDual (ofCotangentDual f) _ = _
      rw [toCotangentDual_apply, ofCotangentDual_apply] }

end PointDerivation

end

section Field

variable {k B : Type u} [Field k] [CommRing B] [HopfAlgebra k B]

/-- For `B` of finite type over a field `k`, the cotangent space at the identity is
finite-dimensional. -/
instance PointDerivation.finite_cotangent [Algebra.FiniteType k B] :
    Module.Finite k (augIdeal k B).Cotangent := by
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have : Module.Finite B (augIdeal k B).Cotangent := inferInstance
  have : Module.Finite (B ⧸ augIdeal k B) (augIdeal k B).Cotangent :=
    Module.Finite.of_restrictScalars_finite B _ _
  have : Module.Finite k (B ⧸ augIdeal k B) := by
    refine Module.Finite.of_surjective (Algebra.linearMap k (B ⧸ augIdeal k B)) ?_
    intro y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨Coalgebra.counit (R := k) b, ?_⟩
    show Ideal.Quotient.mk _ (algebraMap k B _) = _
    rw [Ideal.Quotient.eq]
    simpa [mem_augIdeal] using (mem_augIdeal (R := k) (b := b - algebraMap k B (Coalgebra.counit (R := k) b))).2 (by simp) |> fun h => by simpa using h
  have : IsScalarTower k (B ⧸ augIdeal k B) (augIdeal k B).Cotangent := by
    refine ⟨fun r q x => ?_⟩
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
    have h1 : r • (Ideal.Quotient.mk (augIdeal k B) b) = Ideal.Quotient.mk _ (r • b) := rfl
    have h2 : ∀ c : B, Ideal.Quotient.mk (augIdeal k B) c • x = c • x := fun c => rfl
    rw [h1, h2, h2, smul_assoc]
  exact Module.Finite.trans (B ⧸ augIdeal k B) _

lemma PointDerivation.finrank_cotangent_eq [Module.Finite k (augIdeal k B).Cotangent] :
    finrank k (augIdeal k B).Cotangent = finrank k (PointDerivation k B) := by
  rw [PointDerivation.cotangentDualEquiv.finrank_eq, Subspace.dual_finrank_eq]

end Field

#print axioms PointDerivation.cotangentDualEquiv
#print axioms PointDerivation.finrank_cotangent_eq
#print axioms PointDerivation.finite_cotangent

end AlgebraicGeometry.GroupScheme
