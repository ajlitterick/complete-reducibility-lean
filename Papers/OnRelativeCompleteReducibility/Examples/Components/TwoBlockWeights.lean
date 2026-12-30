import Papers.OnRelativeCompleteReducibility.Examples.Components.TwoBlocks
import Papers.OnRelativeCompleteReducibility.GL.Weights.DiagonalLevi

/-! # Testing arbitrary cocharacters of the two-block group in GL -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

open Matrix

theorem cocharPush_injective_of_surjective {k A B : Type u} [Field k]
    [CommRing A] [CommRing B] [HopfAlgebra k A] [HopfAlgebra k B] (f : B →ₐc[k] A)
    (hf : Function.Surjective f) : Function.Injective (cocharPush f) := by
  intro c d h
  apply FlagParabolics.eq_of_cocharAlg_eq
  apply AlgHom.ext
  intro a
  obtain ⟨b, rfl⟩ := hf a
  rw [← cocharAlg_cocharPush, ← cocharAlg_cocharPush, h]

theorem cocharPush_mkBialgHom_eq {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
    (J : Ideal A) [J.IsHopfIdeal k] (c : Cocharacter k (Spec[k] (A ⧸ J))) :
    cocharPush (Bialgebra.Quotient.mkBialgHom J) c = cocharOfQuotient J c := by
  apply FlagParabolics.eq_of_cocharAlg_eq
  apply AlgHom.ext
  intro a
  rw [cocharAlg_cocharPush, cocharAlg_cocharOfQuotient]
  rfl

namespace TwoBlocks

variable {k : Type u} [Field k] [IsAlgClosed k]
  {d : Cocharacter k (Spec[k] (A k))}

noncomputable abbrev ambientChar (d : Cocharacter k (Spec[k] (A k))) :=
  cocharPush (Bialgebra.Quotient.mkBialgHom (J k)) d

omit [IsAlgClosed k] in
theorem ambient_parabolic (d : Cocharacter k (Spec[k] (A k))) (x : Pt k) :
    GL.ofMatrix k (mat x) ∈ dynamicParabolic k (GLHopf k (Fin 4)) (ambientChar d) ↔
      Spec.mapMulEquiv x ∈ dynamicParabolic k (A k) d := by
  simp only [GL.ofMatrix, mat, MulEquiv.trans_apply, MulEquiv.symm_apply_apply,
    mem_dynamicParabolic_mapMulEquiv_iff, ambientChar]
  exact kPointsPullHom_mem_parSubgroup_cocharPush_iff _ Ideal.Quotient.mk_surjective _ _

omit [IsAlgClosed k] in
theorem ambient_levi (d : Cocharacter k (Spec[k] (A k))) (x : Pt k) :
    GL.ofMatrix k (mat x) ∈ dynamicLevi k (GLHopf k (Fin 4)) (ambientChar d) ↔
      Spec.mapMulEquiv x ∈ dynamicLevi k (A k) d := by
  simp only [GL.ofMatrix, mat, MulEquiv.trans_apply, MulEquiv.symm_apply_apply,
    mem_dynamicLevi_mapMulEquiv_iff, ambientChar]
  exact kPointsPullHom_mem_leviSubgroup_cocharPush_iff _ Ideal.Quotient.mk_surjective _ _

noncomputable def diagChar (k : Type u) [Field k] [IsAlgClosed k] (w : Fin 4 → ℤ) :
    Cocharacter k (Spec[k] (A k)) :=
  cocharOfWeightsWt w w (w := glWeights 4)
    (fun i => by simp [glWeights, ClassicalRoots.eps, Pi.single_apply, mul_ite]) _
    (BlockShift.ideal_le_wtTorusIdeal label (isLinearSplit_gl k 4).closure_eq)

theorem ambient_diagChar (w : Fin 4 → ℤ) :
    ambientChar (diagChar k w) = GL.cocharOfWeights k w := by
  rw [ambientChar, cocharPush_mkBialgHom_eq, diagChar, cocharOfWeightsWt]
  apply FlagParabolics.eq_of_cocharAlg_eq
  apply AlgHom.ext
  intro a
  rw [cocharAlg_cocharOfQuotient, cocharAlg_cocharRestrict]

theorem diagChar_parabolic (w : Fin 4 → ℤ) (x : Pt k) :
    Spec.mapMulEquiv x ∈ dynamicParabolic k (A k) (diagChar k w) ↔
      ∀ i j, w i < w j → (mat x).val i j = 0 := by
  rw [← ambient_parabolic, ambient_diagChar, GL.mem_dynamicParabolic_cocharOfWeights_iff]

theorem diagChar_of_Q_le_levi (h : Q k ≤ dynamicLevi k (A k) d) :
    ∃ w, d = diagChar k w := by
  have ht (a : Fin 4 → kˣ) : GL.ofMatrix k (GeneralLinearGroup.diagonal a) ∈
      dynamicLevi k (GLHopf k (Fin 4)) (ambientChar d) := by
    have hs : BlockShift.HasShift label (GeneralLinearGroup.diagonal a) 0 := by
      intro i j he
      rw [add_zero] at he
      exact diagonal_apply_ne (fun l => (a l : k)) (ne_of_apply_ne label he)
    obtain ⟨x, hx⟩ := exists_mat ⟨0, hs⟩
    rw [← hx, ambient_levi]
    exact h ((mem_Q x).mpr (hx.symm ▸ hs))
  obtain ⟨w, hw⟩ := GL.exists_cocharOfWeights_of_le_levi (ambientChar d) ht
  refine ⟨w, cocharPush_injective_of_surjective (Bialgebra.Quotient.mkBialgHom (J k))
    Ideal.Quotient.mk_surjective ?_⟩
  exact hw.trans (ambient_diagChar w).symm

end TwoBlocks

end AlgebraicGeometry.GroupScheme
