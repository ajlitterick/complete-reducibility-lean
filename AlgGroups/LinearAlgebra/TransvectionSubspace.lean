/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Subspaces and transvections

Gaussian elimination, read on subspaces: every subspace of `kⁿ` is carried to a coordinate
subspace by a product of transvections.  A subspace `F` is the range of some matrix `P` (possibly
singular); writing `L * P * L' = D` with `D` diagonal and `L`, `L'` products of transvections,
`L F` is the range of `D`, the coordinate subspace on the support of `D`.
-/

namespace Matrix

variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]

/-- **Gaussian elimination on subspaces.**  For a subspace `F` of `kⁿ` there is a product `W` of
transvections with `W F` a coordinate subspace. -/
theorem exists_list_transvec_image_eq_coord (F : Submodule k (ι → k)) :
    ∃ (L : List (TransvectionStruct ι k)) (I : Finset ι),
      (L.map TransvectionStruct.toMatrix).prod.mulVec '' (F : Set (ι → k)) =
        {x | ∀ a, a ∉ I → x a = 0} := by
  classical
  obtain ⟨p, hp⟩ := F.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype F)
  set P : Matrix ι ι k := LinearMap.toMatrix' (F.subtype ∘ₗ p) with hP
  have hPm : ∀ x, P.mulVec x = (p x : ι → k) := fun x => by
    rw [hP, LinearMap.toMatrix'_mulVec]; rfl
  obtain ⟨L, L', D, hD⟩ := Pivot.exists_list_transvec_mul_mul_list_transvec_eq_diagonal P
  refine ⟨L, Finset.univ.filter fun a => D a ≠ 0, ?_⟩
  have hinv := TransvectionStruct.prod_mul_reverse_inv_prod L'
  set W := (L.map TransvectionStruct.toMatrix).prod
  set W' := (L'.map TransvectionStruct.toMatrix).prod
  set V' := (L'.reverse.map (TransvectionStruct.toMatrix ∘ TransvectionStruct.inv)).prod
  have hWP : W * P = diagonal D * V' := by
    rw [← hD, Matrix.mul_assoc (W * P), hinv, Matrix.mul_one]
  ext x
  simp only [Set.mem_image, SetLike.mem_coe, Set.mem_ofPred_eq, Finset.mem_filter,
    Finset.mem_univ, true_and, not_not]
  constructor
  · rintro ⟨y, hy, rfl⟩ a ha
    have h1 : P.mulVec y = y := by
      rw [hPm]; exact congrArg Subtype.val (LinearMap.congr_fun hp ⟨y, hy⟩)
    rw [← h1, mulVec_mulVec, hWP, ← mulVec_mulVec, mulVec_diagonal, ha, zero_mul]
  · intro hx
    refine ⟨P.mulVec (W'.mulVec fun a => (D a)⁻¹ * x a), ?_, ?_⟩
    · rw [hPm]; exact (p _).2
    · rw [mulVec_mulVec, mulVec_mulVec, hD]
      ext a
      rw [mulVec_diagonal]
      by_cases ha : D a = 0
      · rw [hx a ha, ha, zero_mul]
      · rw [mul_inv_cancel_left₀ ha]

/-- As `exists_list_transvec_image_eq_coord`, for a proper nonzero subspace: the set of
coordinates is then nonempty and proper. -/
theorem exists_list_transvec_image_eq_coord_of_ne (F : Submodule k (ι → k)) (h0 : F ≠ ⊥)
    (h1 : F ≠ ⊤) :
    ∃ (L : List (TransvectionStruct ι k)) (I : Finset ι), I.Nonempty ∧ I ≠ Finset.univ ∧
      (L.map TransvectionStruct.toMatrix).prod.mulVec '' (F : Set (ι → k)) =
        {x | ∀ a, a ∉ I → x a = 0} := by
  obtain ⟨L, I, h⟩ := exists_list_transvec_image_eq_coord F
  have hinv := TransvectionStruct.reverse_inv_prod_mul_prod L
  set W := (L.map TransvectionStruct.toMatrix).prod
  set V := (L.reverse.map (TransvectionStruct.toMatrix ∘ TransvectionStruct.inv)).prod
  have hinj : Function.Injective W.mulVec := fun x y hxy => by
    simpa [mulVec_mulVec, hinv] using congrArg V.mulVec hxy
  refine ⟨L, I, ?_, ?_, h⟩
  · rw [← Finset.ne_empty_iff_nonempty]
    rintro rfl
    refine h0 ((Submodule.eq_bot_iff F).2 fun x hx => hinj ?_)
    have h2 : W.mulVec x ∈ {x : ι → k | ∀ a, a ∉ (∅ : Finset ι) → x a = 0} :=
      h ▸ Set.mem_image_of_mem _ hx
    rw [mulVec_zero]
    exact funext fun a => h2 a (Finset.notMem_empty a)
  · rintro rfl
    refine h1 ((Submodule.eq_top_iff').2 fun x => ?_)
    have h2 : W.mulVec x ∈ W.mulVec '' (F : Set (ι → k)) := by
      rw [h]; exact fun a ha => absurd (Finset.mem_univ a) ha
    obtain ⟨y, hy, hxy⟩ := h2
    exact hinj hxy ▸ hy

end Matrix
