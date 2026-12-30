import Papers.OnRelativeCompleteReducibility.Examples.RealForms.HalfTurn
import Papers.OnRelativeCompleteReducibility.Rationality.Intervals

/-! # Geometric parabolics in the half-turn model -/

open CategoryTheory AlgebraicGeometry WithConv Matrix
open scoped MonoidalCategory MonObj TensorProduct ComplexConjugate

namespace AlgebraicGeometry.GroupScheme.RealForm.DualCyclic

open CyclicOpposition

variable {R : Type} [CommRing R] [HopfAlgebra ℝ R] {e : (ℂ ⊗[ℝ] R) ≃ₐc[ℂ] D 8}
  {Q : Subgroup (Points (Spec[ℂ] (ℂ ⊗[ℝ] R)) (baseSpec ℂ))}

noncomputable abbrev ambient (R : Type) [CommRing R] [HopfAlgebra ℝ R] :=
  ClosedSubgroupScheme.top (Spec[ℂ] (ℂ ⊗[ℝ] R))

noncomputable def test (e : (ℂ ⊗[ℝ] R) ≃ₐc[ℂ] D 8) (w : Fin 8 → ℤ) : Subgroup (Points (Spec[ℂ] (ℂ ⊗[ℝ] R)) (baseSpec ℂ)) :=
  dynamicParabolic ℂ (ℂ ⊗[ℝ] R) (cocharPush e.toBialgHom (weights ℂ w))

theorem test_geometric (e : (ℂ ⊗[ℝ] R) ≃ₐc[ℂ] D 8) (w : Fin 8 → ℤ) :
    IsRelativeRParabolic ℂ (ℂ ⊗[ℝ] R) (ambient R) (test e w) :=
  isRelativeRParabolic_top_iff.mpr ⟨_, rfl⟩

theorem test_le_iff {v w : Fin 8 → ℤ} : test e v ≤ test e w ↔ P ℂ v ≤ P ℂ w := by
  constructor
  · intro h y hy
    obtain ⟨x, rfl⟩ := (Spec.mapMulEquiv (R := ℂ) (S := D 8) (T := ℂ)).surjective y
    exact (identify_mem_parabolic e (weights ℂ w) x).mp
      (h ((identify_mem_parabolic e (weights ℂ v) x).mpr hy))
  · intro h y hy
    obtain ⟨x, rfl⟩ := identify_surjective e y
    exact (identify_mem_parabolic e (weights ℂ w) x).mpr
      (h ((identify_mem_parabolic e (weights ℂ v) x).mp hy))

theorem test_top_iff {w : Fin 8 → ℤ} : test e w = ⊤ ↔ P ℂ w = ⊤ := by
  constructor
  · intro h
    apply top_unique
    intro y _
    obtain ⟨x, rfl⟩ := (Spec.mapMulEquiv (R := ℂ) (S := D 8) (T := ℂ)).surjective y
    exact (identify_mem_parabolic e (weights ℂ w) x).mp (h.ge (Subgroup.mem_top _))
  · intro h
    apply top_unique
    intro y _
    obtain ⟨x, rfl⟩ := identify_surjective e y
    exact (identify_mem_parabolic e (weights ℂ w) x).mpr (h.ge (Subgroup.mem_top _))

theorem geometric_le_two (e : (ℂ ⊗[ℝ] R) ≃ₐc[ℂ] D 8)
    (hq : IsRelativeRParabolic ℂ (ℂ ⊗[ℝ] R) (ambient R) Q) (hn : Q ≠ ⊤) : Q ≤ test e two := by
  obtain ⟨c, rfl⟩ := hq.isRParabolic
  obtain ⟨d, rfl⟩ := exists_push e c
  obtain ⟨w, rfl⟩ := exists_weights d
  have ht : P ℂ w ≠ ⊤ := mt (test_top_iff (e := e) (w := w)).mpr hn
  exact test_le_iff.mpr ((P_le_iff _ _).mpr (le_two_of_proper _ (mt (P_eq_top_iff _).mpr ht)))

theorem not_reconstructed (e : (ℂ ⊗[ℝ] R) ≃ₐc[ℂ] D 8) :
    ¬ IsRelativeRParabolic' ℂ (ℂ ⊗[ℝ] R) (ambient R) (test e testWeights) := by
  intro h
  apply test_lt_two.not_ge
  apply (test_le_iff (e := e)).mp
  apply h.le_iff.mpr
  intro Q hq
  exact hq.1.le_of_ge ⟨test_geometric e two,
    mt test_top_iff.mp (P_two_maximal (k := ℂ)).ne_top⟩
    (geometric_le_two e hq.1.1.1 hq.1.ne_top)

end AlgebraicGeometry.GroupScheme.RealForm.DualCyclic
