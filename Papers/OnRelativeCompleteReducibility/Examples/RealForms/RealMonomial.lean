import Papers.OnRelativeCompleteReducibility.Examples.RealForms.RealBasis
import Papers.OnRelativeCompleteReducibility.Examples.Components.CyclicMonomial

/-! # The normaliser of two complex conjugate lines

Use the cyclic monomial group on two letters from Run 1. Complex
conjugation exchanges the two axes. The two rows of the change of
basis are the sum and i times the difference of the two coordinates.
-/

open CategoryTheory AlgebraicGeometry WithConv Matrix
open scoped MonoidalCategory MonObj TensorProduct ComplexConjugate

namespace AlgebraicGeometry.GroupScheme.RealForm.Monomial

open CyclicOpposition

abbrev D := Coord ℂ 2

noncomputable abbrev ρ : CPoint D →* GL (Fin 2) ℂ :=
  (GLHopf.pointsEquiv ℂ ℂ _).toMonoidHom.comp
    (kPointsPullHom (k := ℂ) (Bialgebra.Quotient.mkBialgHom (cyclicIdeal ℂ 2)))

theorem matrixOf_eq (x : CPoint D) : matrixOf (k := ℂ) (n := 2) (Spec.mapMulEquiv (S := D) x) = ρ x := by
  rw [matrixOf, MulEquiv.symm_apply_apply]
  rfl

theorem mem (x : CPoint D) : ρ x ∈ matrices ℂ 2 := by
  rw [← matrixOf_eq]
  exact matrixOf_mem _

theorem exists_of_mem {g : GL (Fin 2) ℂ} (hg : g ∈ matrices ℂ 2) :
    ∃ x : CPoint D, ρ x = g := by
  obtain ⟨p, hp⟩ := exists_matrixOf hg
  obtain ⟨x, rfl⟩ := (Spec.mapMulEquiv (R := ℂ) (S := D) (T := ℂ)).surjective p
  exact ⟨x, (matrixOf_eq x).symm.trans hp⟩

noncomputable def swap : GL (Fin 2) ℂ :=
  GL.monomialMatrix (fun _ => 1) (Equiv.addRight 1)

theorem swap_mem : swap ∈ matrices ℂ 2 := monomial_mem_matrices _ _

theorem swap_matrix : (swap : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; 1, 0] := by
  ext i j
  rw [swap, GL.monomialMatrix_apply]
  fin_cases i <;> fin_cases j <;> norm_num

theorem swap_inv : swap⁻¹ = swap := by
  apply inv_eq_of_mul_eq_one_right
  apply Units.ext
  rw [Units.val_mul, swap_matrix, Units.val_one]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

noncomputable def changeBasis : GL (Fin 2) ℂ :=
  GeneralLinearGroup.mkOfDetNeZero !![1, 1; Complex.I, -Complex.I] (by
    rw [Matrix.det_fin_two]
    norm_num
    intro h
    exact Complex.I_ne_zero (by linear_combination -h / 2))

theorem changeBasis_conj :
    changeBasis * swap = GeneralLinearGroup.map (starRingEnd ℂ) changeBasis := by
  apply Units.ext
  rw [Units.val_mul, swap_matrix]
  change !![(1 : ℂ), 1; Complex.I, -Complex.I] * _ =
    (!![(1 : ℂ), 1; Complex.I, -Complex.I]).map (starRingEnd ℂ)
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

theorem exists_twist (x : CPoint D) :
    ∃ y : CPoint D, ρ y = swap * GeneralLinearGroup.map (starRingEnd ℂ) (ρ x) * swap⁻¹ := by
  apply exists_of_mem
  apply mul_mem _ (inv_mem swap_mem)
  apply mul_mem swap_mem
  obtain ⟨r, hr⟩ := mem x
  refine ⟨r, fun i j h => ?_⟩
  exact (congrArg (starRingEnd ℂ) (hr i j h)).trans (map_zero _)

noncomputable def twist (x : CPoint D) : CPoint D := (exists_twist x).choose

theorem twist_eq (x : CPoint D) :
    ρ (twist x) = swap * GeneralLinearGroup.map (starRingEnd ℂ) (ρ x) * swap⁻¹ :=
  (exists_twist x).choose_spec

theorem model : HasRealModel twist := by
  have hG : IsReductive ℂ (Spec[ℂ] D) := cyclic_isReductive
  have := finiteType_of_isReductive hG
  have := isReduced_of_isReductive hG
  let f := Ideal.Quotient.mkₐ ℂ (cyclicIdeal ℂ 2)
  let M := GeneralLinearGroup.map f.toRingHom (generic ℂ (Fin 2))
  have he (x : CPoint D) : evaluate M x = ρ x := GeneralLinearGroup.ext fun _ _ => rfl
  have hm : Represents M := by
    constructor
    · rw [he, map_one]
    · intro x y
      rw [he, he, he, map_mul]
  refine hasRealModel_of_twist M ((generates_generic ℂ (Fin 2)).map _ f Ideal.Quotient.mk_surjective)
    hm changeBasis swap changeBasis_conj fun x => ?_
  rw [he, he, twist_eq]

end AlgebraicGeometry.GroupScheme.RealForm.Monomial
