import Papers.OnRelativeCompleteReducibility.Examples.RealForms.RealMatrices

/-! # Making an exchanged pair real by a change of basis -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct ComplexConjugate

namespace AlgebraicGeometry.GroupScheme.RealForm

variable {R A : Type} [CommRing R] [CommRing A]

variable [HopfAlgebra ℝ R] [HopfAlgebra ℂ A]

open Matrix
variable {n : Type} [Fintype n] [DecidableEq n]

variable {M : GL n A}

noncomputable abbrev constant (A : Type) [CommRing A] [Algebra ℂ A] (J : GL n ℂ) :
    GL n A := GeneralLinearGroup.map (algebraMap ℂ A) J

theorem evaluate_constant (J : GL n ℂ) (x : CPoint A) : evaluate (constant A J) x = J := by
  ext i j
  exact x.ofConv.commutes ((J : Matrix n n ℂ) i j)

theorem evaluate_conj (J : GL n ℂ) (M : GL n A) (x : CPoint A) :
    evaluate (constant A J * M * (constant A J)⁻¹) x = J * evaluate M x * J⁻¹ := by
  unfold evaluate
  rw [map_mul, map_mul, map_inv]
  have he : GeneralLinearGroup.map x.ofConv.toRingHom (constant A J) = J := evaluate_constant J x
  rw [he]

theorem Represents.conj (h : Represents M) (J : GL n ℂ) :
    Represents (constant A J * M * (constant A J)⁻¹) := by
  constructor
  · rw [evaluate_conj, h.one, mul_one, mul_inv_cancel]
  · intro x y
    rw [evaluate_conj, evaluate_conj, evaluate_conj, h.mul]
    group

theorem Generates.conj (h : Generates ℂ M) (J : GL n ℂ) :
    Generates ℂ (constant A J * M * (constant A J)⁻¹) := by
  intro S hm hi
  have recover (N : GL n A)
      (hn : ∀ i j, ((constant A J * N * (constant A J)⁻¹ : GL n A) : Matrix n n A) i j ∈ S) :
      ∀ i j, (N : Matrix n n A) i j ∈ S := by
    have ht (i j : n) : (constant A J : Matrix n n A) i j ∈ S := S.algebraMap_mem _
    have hu (i j : n) : (((constant A J)⁻¹ : GL n A) : Matrix n n A) i j ∈ S := S.algebraMap_mem _
    let D := constant A J
    have he : D⁻¹ * (D * N * D⁻¹) * D = N := by group
    intro i j
    rw [← he, Units.val_mul, Units.val_mul, Matrix.mul_apply]
    refine S.sum_mem fun a _ => S.mul_mem ?_ (ht a j)
    rw [Matrix.mul_apply]
    exact S.sum_mem fun b _ => S.mul_mem (hu i b) (hn b a)
  apply h S (recover M hm)
  rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, ← mul_assoc] at hi
  exact recover M⁻¹ hi

/-- If conjugation on the point matrices differs from entrywise
conjugation by S, a solution of J S = conjugate(J) gives real coordinates. -/
theorem hasRealModel_of_twist [Algebra.FiniteType ℂ A] [_root_.IsReduced A]
    {τ : CPoint A → CPoint A} (M : GL n A) (hg : Generates ℂ M) (hm : Represents M)
    (J S : GL n ℂ) (hj : J * S = GeneralLinearGroup.map (starRingEnd ℂ) J)
    (hs : ∀ x, evaluate M (τ x) =
      S * GeneralLinearGroup.map (starRingEnd ℂ) (evaluate M x) * S⁻¹) : HasRealModel τ := by
  apply hasRealModel_of_matrix _ (hg.conj J) (hm.conj J)
  intro x
  rw [evaluate_conj, evaluate_conj, hs, map_mul, map_mul, map_inv, ← hj]
  group

end AlgebraicGeometry.GroupScheme.RealForm
