/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Levi.LeviTorus

/-!
# Homomorphisms determined on points, and points of a product

* `exists_bialgHom_of_points`: a homomorphism of algebras which is multiplicative on points is a homomorphism of bialgebras.
* `incL`, `incR`: the comorphisms of the two projections of a product `Spec A × Spec B`.
* `ptPair x y`: the point of the product with the components `x` and `y`. Points are equal if their components are (`pair_ext`).
-/

universe u

open TensorProduct CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] {A B R : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B] [CommRing R] [HopfAlgebra k R]

/-- An algebra homomorphism which is multiplicative on points is a homomorphism of bialgebras. -/
theorem exists_bialgHom_of_points [IsAlgClosed k] [Algebra.FiniteType k R] [IsDomain R] (f : B →ₐ[k] R)
    (h : ∀ x y : WithConv (R →ₐ[k] k), WithConv.toConv ((x * y).ofConv.comp f) = WithConv.toConv (x.ofConv.comp f) * WithConv.toConv (y.ofConv.comp f)) :
    ∃ F : B →ₐc[k] R, ∀ b, F b = f b := by
  have : IsDomain (R ⊗[k] R) := isDomain_tensorProduct_of_isAlgClosed
  have : Algebra.FiniteType k (R ⊗[k] R) := algebraFiniteType_tensorProduct (k := k)
  refine ⟨BialgHom.ofAlgHom f ?_ ?_, fun b => rfl⟩
  · have h1 := h 1 1
    rw [mul_one, left_eq_mul] at h1
    exact congrArg WithConv.ofConv h1
  · refine AlgHom.ext fun b => sub_eq_zero.1 (eq_zero_of_forall_ofConv (k := k) fun z => ?_)
    let x : WithConv (R →ₐ[k] k) := WithConv.toConv (z.ofConv.comp Algebra.TensorProduct.includeLeft)
    let y : WithConv (R →ₐ[k] k) := WithConv.toConv (z.ofConv.comp Algebra.TensorProduct.includeRight)
    have hz : z.ofConv = (Algebra.TensorProduct.lmul' k).comp (Algebra.TensorProduct.map x.ofConv y.ofConv) := by
      refine Algebra.TensorProduct.ext' fun a b => ?_
      have : (a ⊗ₜ[k] b : R ⊗[k] R) = (a ⊗ₜ 1) * (1 ⊗ₜ b) := by rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      conv_lhs => rw [this, map_mul]
      rfl
    have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv (h x y)) b
    rw [map_sub, sub_eq_zero, hz]
    refine Eq.trans ?_ h1.symm
    change (Algebra.TensorProduct.lmul' k) (Algebra.TensorProduct.map x.ofConv y.ofConv (Algebra.TensorProduct.map f f (Coalgebra.comul (R := k) b))) =
      (Algebra.TensorProduct.lmul' k) (Algebra.TensorProduct.map (x.ofConv.comp f) (y.ofConv.comp f) (Coalgebra.comul (R := k) b))
    generalize Coalgebra.comul (R := k) b = w
    induction w using TensorProduct.inductionOn with
    | tmul x y => rfl
    | add v w hv hw => simp only [map_add, hv, hw]

variable (k A B) in
/-- The second projection of a product of groups. -/
noncomputable def incR : B →ₐc[k] A ⊗[k] B := BialgHom.ofAlgHom Algebra.TensorProduct.includeRight
  (by ext a; change Coalgebra.counit (R := k) ((1 : A) ⊗ₜ[k] a) = Coalgebra.counit (R := k) a; simp [Bialgebra.counit_one])
  (by
    ext a
    change TensorProduct.map (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := B)).toLinearMap
      (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := B)).toLinearMap (Coalgebra.comul (R := k) a) = Coalgebra.comul (R := k) ((1 : A) ⊗ₜ[k] a)
    rw [TensorProduct.comul_def, LinearMap.comp_apply, TensorProduct.AlgebraTensorModule.map_tmul, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
    generalize Coalgebra.comul (R := k) a = z
    induction z using TensorProduct.inductionOn with
    | tmul x y => rfl
    | add x y hx hy => rw [map_add, TensorProduct.tmul_add, map_add, hx, hy])

variable (k A B) in
/-- The first projection of a product of groups. -/
noncomputable def incL : A →ₐc[k] A ⊗[k] B := BialgHom.ofAlgHom Algebra.TensorProduct.includeLeft
  (by ext a; change Coalgebra.counit (R := k) (a ⊗ₜ[k] (1 : B)) = Coalgebra.counit (R := k) a; simp [Bialgebra.counit_one])
  (by
    ext a
    change TensorProduct.map (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := A) (B := B)).toLinearMap
      (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := A) (B := B)).toLinearMap (Coalgebra.comul (R := k) a) = Coalgebra.comul (R := k) (a ⊗ₜ[k] (1 : B))
    rw [TensorProduct.comul_def, LinearMap.comp_apply, TensorProduct.AlgebraTensorModule.map_tmul, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
    generalize Coalgebra.comul (R := k) a = z
    induction z using TensorProduct.inductionOn with
    | tmul x y => rfl
    | add x y hx hy => rw [map_add, TensorProduct.add_tmul, map_add, hx, hy])

/-- A point of the product. -/
noncomputable def ptPair (x : WithConv (A →ₐ[k] k)) (y : WithConv (B →ₐ[k] k)) : WithConv (A ⊗[k] B →ₐ[k] k) :=
  WithConv.toConv (Algebra.TensorProduct.productMap x.ofConv y.ofConv)

theorem ptPair_fst (x : WithConv (A →ₐ[k] k)) (y : WithConv (B →ₐ[k] k)) : kPointsPullHom (incL k A B) (ptPair x y) = x :=
  WithConv.ofConv_injective (AlgHom.ext fun a => Algebra.TensorProduct.productMap_left_apply (f := x.ofConv) (g := y.ofConv) a)

theorem ptPair_snd (x : WithConv (A →ₐ[k] k)) (y : WithConv (B →ₐ[k] k)) : kPointsPullHom (incR k A B) (ptPair x y) = y :=
  WithConv.ofConv_injective (AlgHom.ext fun a => Algebra.TensorProduct.productMap_right_apply (f := x.ofConv) (g := y.ofConv) a)

theorem pair_ext {x y : WithConv (A ⊗[k] B →ₐ[k] k)} (h1 : kPointsPullHom (incL k A B) x = kPointsPullHom (incL k A B) y)
    (h2 : kPointsPullHom (incR k A B) x = kPointsPullHom (incR k A B) y) : x = y := by
  refine WithConv.ofConv_injective (Algebra.TensorProduct.ext' fun a b => ?_)
  have : (a ⊗ₜ[k] b : A ⊗[k] B) = (a ⊗ₜ 1) * (1 ⊗ₜ b) := by rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [this, map_mul, map_mul]
  exact congrArg₂ (· * ·) (AlgHom.congr_fun (congrArg WithConv.ofConv h1) a) (AlgHom.congr_fun (congrArg WithConv.ofConv h2) b)

end GroupScheme
end AlgebraicGeometry
