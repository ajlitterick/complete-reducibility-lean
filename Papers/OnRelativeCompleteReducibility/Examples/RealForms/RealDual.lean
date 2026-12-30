import Papers.OnRelativeCompleteReducibility.Examples.RealForms.RealExchange

/-! # Twists by inverse transpose and relabelling

A faithful presentation can be doubled with its dual. This makes
inverse-transpose twists accessible by the same real change of basis
as exchange of two factors.
-/

open CategoryTheory AlgebraicGeometry WithConv Matrix
open scoped MonoidalCategory MonObj TensorProduct

namespace AlgebraicGeometry.GroupScheme.RealForm

variable {m n : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
open scoped ComplexConjugate

variable {D E : Type} [CommRing D] [CommRing E]

noncomputable def dualPerm (σ : Equiv.Perm n) : GL n D ≃* GL n D :=
  ((MulEquiv.inv' (GL n D)).trans (GeneralLinearGroup.transposeMulEquiv n).symm).trans
    (GeneralLinearGroup.reindex D σ.symm)

theorem dualPerm_apply (σ : Equiv.Perm n) (M : GL n D) (i j : n) :
    (dualPerm σ M).val i j = (M⁻¹ : GL n D).val (σ j) (σ i) := rfl

theorem dualPerm_twice {σ : Equiv.Perm n} (hσ : Function.Involutive σ) (M : GL n D) :
    dualPerm σ (dualPerm σ M) = M := by
  ext i j
  rw [dualPerm_apply, ← map_inv, dualPerm_apply, inv_inv, hσ, hσ]

theorem dualPerm_map (f : D →+* E) (σ : Equiv.Perm n) (M : GL n D) :
    dualPerm σ (GeneralLinearGroup.map f M) = GeneralLinearGroup.map f (dualPerm σ M) := by
  ext i j
  rw [dualPerm_apply, ← map_inv, GeneralLinearGroup.map_apply, GeneralLinearGroup.map_apply,
    dualPerm_apply]

variable {A : Type} [CommRing A] [HopfAlgebra ℂ A] {M : GL n A}

theorem Generates.blocksLeft (hg : Generates ℂ M) (N : GL m A) : Generates ℂ (blocks M N) :=
  fun S h h' => hg S (fun i j => h (.inl i) (.inl j)) (fun i j => h' (.inl i) (.inl j))

theorem Represents.blocks {N : GL m A} (hm : Represents M) (hn : Represents N) :
    Represents (RealForm.blocks M N) := by
  have he (x : CPoint A) : evaluate (RealForm.blocks M N) x =
      RealForm.blocks (evaluate M x) (evaluate N x) := blocks_map _ _ _
  constructor
  · rw [he, hm.one, hn.one, blocks_one]
  · intro x y
    rw [he, he, he, hm.mul, hn.mul, blocks_mul]

theorem evaluate_dualPerm (σ : Equiv.Perm n) (M : GL n A) (x : CPoint A) :
    evaluate (dualPerm σ M) x = dualPerm σ (evaluate M x) :=
  (dualPerm_map _ _ _).symm

theorem Represents.dual (hm : Represents M) (σ : Equiv.Perm n) : Represents (dualPerm σ M) := by
  constructor
  · rw [evaluate_dualPerm, hm.one, map_one]
  · intro x y
    rw [evaluate_dualPerm, evaluate_dualPerm, evaluate_dualPerm, hm.mul, map_mul]

theorem hasRealModel_of_dual [Algebra.FiniteType ℂ A] [_root_.IsReduced A]
    {τ : CPoint A → CPoint A} (hg : Generates ℂ M) (hm : Represents M)
    {σ : Equiv.Perm n} (hσ : Function.Involutive σ)
    (ht : ∀ x, evaluate M (τ x) =
      dualPerm σ (GeneralLinearGroup.map (starRingEnd ℂ) (evaluate M x))) : HasRealModel τ := by
  refine hasRealModel_of_twist _ (hg.blocksLeft (dualPerm σ M)) (hm.blocks (hm.dual σ))
    (basisChange n) (exchange n) basisChange_exchange fun x => ?_
  have he (y : CPoint A) : evaluate (blocks M (dualPerm σ M)) y =
      blocks (evaluate M y) (evaluate (dualPerm σ M) y) := blocks_map _ _ _
  rw [he, he, blocks_map, exchange_blocks, evaluate_dualPerm, evaluate_dualPerm,
    ht, dualPerm_twice hσ, dualPerm_map]

end AlgebraicGeometry.GroupScheme.RealForm
