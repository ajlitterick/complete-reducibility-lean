import Papers.OnRelativeCompleteReducibility.Examples.RealForms.RealGLPair
import Papers.OnRelativeCompleteReducibility.GL.Flags.Basic

/-! # Complex conjugation on the parabolics of GLₙ -/

open CategoryTheory AlgebraicGeometry WithConv Matrix
open scoped MonoidalCategory MonObj TensorProduct ComplexConjugate

namespace AlgebraicGeometry.GroupScheme.RealForm.WeilGL

variable {n : ℕ}

abbrev Pt (n : ℕ) := GL.Pt ℂ (Fin n)

noncomputable def conjugate (n : ℕ) : Pt n →* Pt n :=
  (GL.ofMatrix ℂ).toMonoidHom.comp ((GeneralLinearGroup.map (starRingEnd ℂ)).comp
    (GL.ofMatrix ℂ).symm.toMonoidHom)

theorem conjugate_matrix (X : Mat n) :
    conjugate n (GL.ofMatrix ℂ X) = GL.ofMatrix ℂ (bar X) := by
  simp [conjugate, bar]

theorem conjugate_twice (x : Pt n) : conjugate n (conjugate n x) = x := by
  obtain ⟨X, rfl⟩ := (GL.ofMatrix ℂ).surjective x
  rw [conjugate_matrix, conjugate_matrix, bar_bar]

noncomputable def components (n : ℕ) : CPoint (Coord n) ≃* Pt n × Pt n :=
  (matrices n).trans (MulEquiv.prodCongr (GL.ofMatrix ℂ) (GL.ofMatrix ℂ))

theorem components_apply (x : CPoint (Coord n)) :
    components n x = (Spec.mapMulEquiv (AffineProduct.points (k := ℂ) ℂ x).1,
      Spec.mapMulEquiv (AffineProduct.points (k := ℂ) ℂ x).2) := by
  let z := AffineProduct.points (k := ℂ) ℂ x
  let m := GLHopf.pointsEquiv ℂ ℂ (Fin n)
  change (Spec.mapMulEquiv (m.symm (m z.1)), Spec.mapMulEquiv (m.symm (m z.2))) = _
  rw [m.symm_apply_apply, m.symm_apply_apply]

theorem components_twist (x : CPoint (Coord n)) :
    components n (twist x) = (conjugate n (components n x).2, conjugate n (components n x).1) := by
  change (GL.ofMatrix ℂ (matrices n (twist x)).1, GL.ofMatrix ℂ (matrices n (twist x)).2) =
    (conjugate n (GL.ofMatrix ℂ (matrices n x).2), conjugate n (GL.ofMatrix ℂ (matrices n x).1))
  rw [matrices_twist, conjugate_matrix, conjugate_matrix]

theorem conjugate_weights (w : Fin n → ℤ) (x : Pt n) :
    conjugate n x ∈ dynamicParabolic ℂ _ (GL.cocharOfWeights ℂ w) ↔
      x ∈ dynamicParabolic ℂ _ (GL.cocharOfWeights ℂ w) := by
  obtain ⟨X, rfl⟩ := (GL.ofMatrix ℂ).surjective x
  rw [conjugate_matrix, GL.mem_dynamicParabolic_cocharOfWeights_iff,
    GL.mem_dynamicParabolic_cocharOfWeights_iff]
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun _ => ?_
  change conj (X.val i j) = 0 ↔ _
  exact map_eq_zero_iff _ (starRingEnd ℂ).injective

private theorem mem_conj_iff (c : Cocharacter ℂ (Spec[ℂ] (D n))) (g : CPoint (D n)) (x : Pt n) :
    x ∈ dynamicParabolic ℂ _ (cocharConj g c) ↔
      (Spec.mapMulEquiv g)⁻¹ * x * Spec.mapMulEquiv g ∈ dynamicParabolic ℂ _ c := by
  rw [← GL.parabolic_conj, Subgroup.mem_map_equiv, MulAut.conj_symm_apply]

/-- Entrywise conjugation permutes the full parabolic family. -/
theorem conjugate_parabolic {P : Subgroup (Pt n)} (hp : IsRParabolic ℂ (D n) P) :
    IsRParabolic ℂ (D n) (P.comap (conjugate n)) := by
  obtain ⟨c, rfl⟩ := hp
  obtain ⟨g, w, he⟩ := GL.diagonalize c
  obtain ⟨h, hh⟩ := (Spec.mapMulEquiv (R := ℂ) (S := D n) (T := ℂ)).surjective
    ((conjugate n (Spec.mapMulEquiv g))⁻¹)
  refine ⟨cocharConj h (GL.cocharOfWeights ℂ w), ?_⟩
  ext x
  rw [Subgroup.mem_comap, mem_conj_iff, hh, inv_inv, ← conjugate_weights, map_mul, map_mul,
    map_inv, conjugate_twice, ← he, mem_conj_iff]
  group

end AlgebraicGeometry.GroupScheme.RealForm.WeilGL
