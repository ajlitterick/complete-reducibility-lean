import Papers.OnRelativeCompleteReducibility.Examples.RealForms.RealDual
import Papers.OnRelativeCompleteReducibility.Examples.Components.CyclicCounterexample

/-! # Cyclic monomial groups with a dual real structure -/

open CategoryTheory AlgebraicGeometry WithConv Matrix
open scoped MonoidalCategory MonObj TensorProduct ComplexConjugate

namespace AlgebraicGeometry.GroupScheme.RealForm.DualCyclic

open CyclicOpposition

variable {n : ℕ} [NeZero n]

abbrev D (n : ℕ) [NeZero n] := Coord ℂ n

noncomputable abbrev ρ : CPoint (D n) →* GL (Fin n) ℂ :=
  (GLHopf.pointsEquiv ℂ ℂ _).toMonoidHom.comp
    (kPointsPullHom (k := ℂ) (Bialgebra.Quotient.mkBialgHom (cyclicIdeal ℂ n)))

theorem injective : Function.Injective (ρ (n := n)) :=
  (GLHopf.pointsEquiv ℂ ℂ _).injective.comp (kPointsPullHom_mk_injective _)

theorem mem (x : CPoint (D n)) : ρ x ∈ matrices ℂ n :=
  (kills_cyclicIdeal_iff _).mp (killsIdeal_kPointsPullHom_mk _ x)

/-- The inverse transpose reverses the shift of the inverse matrix.
Translation of both indices does not change the shift. -/
theorem exists_twist (s : Fin n) (x : CPoint (D n)) :
    ∃ y : CPoint (D n),
      ρ y = dualPerm (Equiv.addRight s) (GeneralLinearGroup.map (starRingEnd ℂ) (ρ x)) := by
  let g := dualPerm (Equiv.addRight s) (GeneralLinearGroup.map (starRingEnd ℂ) (ρ x))
  have hg : g ∈ matrices ℂ n := by
    obtain ⟨r, hr⟩ := mem (x⁻¹)
    refine ⟨-r, fun i j h => ?_⟩
    have he : j + s + r ≠ i + s := by
      intro hj
      apply h
      change i + -r = j
      rw [← sub_eq_add_neg, sub_eq_iff_eq_add]
      exact add_right_cancel (hj.symm.trans (add_right_comm j s r))
    rw [dualPerm_apply, ← map_inv, ← map_inv, GeneralLinearGroup.map_apply]
    exact (congrArg (starRingEnd ℂ) (hr (j + s) (i + s) he)).trans (map_zero _)
  obtain ⟨y, hy⟩ := exists_matrixOf hg
  exact ⟨Spec.mapMulEquiv.symm y, hy⟩

noncomputable def twist (s : Fin n) (x : CPoint (D n)) : CPoint (D n) :=
  (exists_twist s x).choose

theorem twist_eq (s : Fin n) (x : CPoint (D n)) :
    ρ (twist s x) = dualPerm (Equiv.addRight s) (GeneralLinearGroup.map (starRingEnd ℂ) (ρ x)) :=
  (exists_twist s x).choose_spec

theorem model (s : Fin n) (hs : s + s = 0) : HasRealModel (twist s) := by
  have hG : IsReductive ℂ (Spec[ℂ] (D n)) := cyclic_isReductive
  have := finiteType_of_isReductive hG
  have := isReduced_of_isReductive hG
  let f := Ideal.Quotient.mkₐ ℂ (cyclicIdeal ℂ n)
  let M := GeneralLinearGroup.map f.toRingHom (generic ℂ (Fin n))
  have he (x : CPoint (D n)) : evaluate M x = ρ x := GeneralLinearGroup.ext fun _ _ => rfl
  have hm : Represents M := by
    constructor
    · rw [he, map_one]
    · intro x y
      rw [he, he, he, map_mul]
  have hi : Function.Involutive (Equiv.addRight s) := by
    intro i
    change i + s + s = i
    rw [add_assoc, hs, add_zero]
  refine hasRealModel_of_dual ((generates_generic ℂ (Fin n)).map _ f Ideal.Quotient.mk_surjective)
    hm hi fun x => ?_
  rw [he, he, twist_eq]

end AlgebraicGeometry.GroupScheme.RealForm.DualCyclic
