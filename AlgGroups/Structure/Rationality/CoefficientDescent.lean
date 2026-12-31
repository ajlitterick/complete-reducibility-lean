import Mathlib.LinearAlgebra.TensorProduct.Basis
import AlgGroups.Structure.Rationality.ExtendedKernels

/-! # Testing descent by extracting coefficients of equations -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct
universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A D : Type u} [CommRing A] [Algebra F A] [CommRing D] [Algebra F D]

noncomputable def row (ℓ : k →ₗ[F] F) : k ⊗[F] A →ₗ[F] A :=
  (TensorProduct.lid F A).toLinearMap.comp (ℓ.rTensor A)

theorem row_tmul (ℓ : k →ₗ[F] F) (c : k) (x : A) :
    row ℓ (c ⊗ₜ[F] x) = ℓ c • x := by simp [row]

theorem row_natural (f : A →ₐ[F] D) (ℓ : k →ₗ[F] F) (x : k ⊗[F] A) :
    f (row ℓ x) = row ℓ (extendAlgHom k f x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul c x => rw [row_tmul,extendAlgHom_tmul,row_tmul,map_smul]

theorem row_mem (J : Ideal A) {x : k ⊗[F] A}
    (hx : x ∈ J.map (Algebra.TensorProduct.includeRight : A →ₐ[F] k ⊗[F] A))
    (ℓ : k →ₗ[F] F) : row ℓ x ∈ J := by
  have h : RingHom.ker (Ideal.Quotient.mkₐ F J).toRingHom = J :=
    Ideal.mk_ker
  have he : extendAlgHom k (Ideal.Quotient.mkₐ F J) x = 0 := by
    change x ∈ RingHom.ker (extendAlgHom k (Ideal.Quotient.mkₐ F J)).toRingHom
    rw [extendAlgHom_ker,h]
    exact hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change Ideal.Quotient.mkₐ F J (row ℓ x) = 0
  rw [row_natural,he,map_zero]

theorem descend_by_rows (I : Ideal (k ⊗[F] A))
    (h : ∀ x ∈ I, ∀ ℓ : k →ₗ[F] F, 1 ⊗ₜ[F] row ℓ x ∈ I) :
    ∃ J : Ideal A, I = J.map (Algebra.TensorProduct.includeRight : A →ₐ[F] k ⊗[F] A) := by
  classical
  let i := (Algebra.TensorProduct.includeRight : A →ₐ[F] k ⊗[F] A).toRingHom
  let J := I.comap i
  refine ⟨J,le_antisymm ?_ (Ideal.map_le_iff_le_comap.mpr le_rfl)⟩
  intro x hx
  let b := Module.Free.chooseBasis F k
  let c := TensorProduct.equivFinsuppOfBasisLeft (N := A) b
  have hm (j : _) : c x j ∈ J := by
    rw [show c x j = row (b.coord j) x from
      TensorProduct.equivFinsuppOfBasisLeft_apply b x j]
    exact h _ hx _
  have he := c.symm_apply_apply x
  change (TensorProduct.equivFinsuppOfBasisLeft b).symm (c x) = x at he
  rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply] at he
  rw [← he,Finsupp.sum]
  apply Ideal.sum_mem
  intro j _
  have h' : (1 : k) ⊗ₜ[F] c x j ∈ J.map i := Ideal.mem_map_of_mem i (hm j)
  rw [← mul_one (b j), ← smul_eq_mul, ← TensorProduct.smul_tmul']
  exact ((J.map i).restrictScalars k).smul_mem _ h'

end AlgebraicGeometry.GroupScheme
