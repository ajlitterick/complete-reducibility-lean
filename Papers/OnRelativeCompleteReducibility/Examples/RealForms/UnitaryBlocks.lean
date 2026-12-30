import Papers.OnRelativeCompleteReducibility.Examples.RealForms.RealDual
import Papers.OnRelativeCompleteReducibility.Examples.Components.TwoBlocks

/-! # Two blocks with a unitary real structure

Only the first block has a nontrivial split torus. The ambient
complex group has an additional component exchanging the blocks.
-/

open CategoryTheory AlgebraicGeometry WithConv Matrix
open scoped MonoidalCategory MonObj TensorProduct ComplexConjugate

namespace AlgebraicGeometry.GroupScheme.RealForm.UnitaryBlocks

open TwoBlocks

abbrev D := A ℂ

noncomputable abbrev ρ : CPoint D →* GL (Fin 4) ℂ :=
  (GLHopf.pointsEquiv ℂ ℂ _).toMonoidHom.comp
    (kPointsPullHom (k := ℂ) (Bialgebra.Quotient.mkBialgHom (J ℂ)))

theorem injective : Function.Injective ρ :=
  (GLHopf.pointsEquiv ℂ ℂ _).injective.comp (kPointsPullHom_mk_injective _)

def σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1

theorem label_σ (i : Fin 4) : label (σ i) = label i := by revert i; decide

noncomputable def dual (g : GL (Fin 4) ℂ) :=
  dualPerm σ (GeneralLinearGroup.map (starRingEnd ℂ) g)

theorem dual_shift {g : GL (Fin 4) ℂ} {r : Fin 2}
    (hr : BlockShift.HasShift label g r) : BlockShift.HasShift label (dual g) r := by
  intro i j h
  rw [dual, dualPerm_apply, ← map_inv, GeneralLinearGroup.map_apply]
  have he : label (σ j) + -r ≠ label (σ i) := by
    rw [label_σ, label_σ, ← sub_eq_add_neg]
    exact fun e => h (sub_eq_iff_eq_add.mp e).symm
  exact (congrArg (starRingEnd ℂ) (hr.inv (σ j) (σ i) he)).trans (map_zero _)

theorem exists_twist (x : CPoint D) : ∃ y : CPoint D, ρ y = dual (ρ x) := by
  obtain ⟨r, hr⟩ := mat_mem x
  exact exists_mat ⟨r, dual_shift hr⟩

noncomputable def twist (x : CPoint D) : CPoint D := (exists_twist x).choose

theorem twist_eq (x : CPoint D) : ρ (twist x) = dual (ρ x) :=
  (exists_twist x).choose_spec

theorem model : HasRealModel twist := by
  have hG : IsReductive ℂ (Spec[ℂ] D) := reductive
  have := finiteType_of_isReductive hG
  have := isReduced_of_isReductive hG
  let f := Ideal.Quotient.mkₐ ℂ (J ℂ)
  let M := GeneralLinearGroup.map f.toRingHom (generic ℂ (Fin 4))
  have he (x : CPoint D) : evaluate M x = ρ x := GeneralLinearGroup.ext fun _ _ => rfl
  have hm : Represents M := by
    constructor
    · rw [he, map_one]
    · intro x y
      rw [he, he, he, map_mul]
  have hi : Function.Involutive σ := by intro i; simp [σ]
  refine hasRealModel_of_dual ((generates_generic ℂ (Fin 4)).map _ f Ideal.Quotient.mk_surjective)
    hm hi fun x => ?_
  rw [he, he, twist_eq]
  rfl

end AlgebraicGeometry.GroupScheme.RealForm.UnitaryBlocks
