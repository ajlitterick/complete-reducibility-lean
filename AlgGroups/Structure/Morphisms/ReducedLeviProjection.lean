/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Dynamic.LimitPoints
import AlgGroups.Structure.Levi.LeviTorus
import AlgGroups.Structure.RootSubgroups.Graded

/-! # Projection to a Levi for a possibly disconnected source

Reduced versions of `AlgGroups.Structure.Isogeny.PointHom.exists_bialgHom_of_points`
and `LeviProjection.exists_limHom`. Only reducedness of the tensor square is
needed in checking the comultiplication.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped TensorProduct MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme

variable {k A B R S : Type u} [Field k]
  [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  [CommRing R] [HopfAlgebra k R] [CommRing S] [HopfAlgebra k S]

/-- An algebra homomorphism which is multiplicative on points is a homomorphism of bialgebras. -/
theorem bialgHom_of_reduced_points [IsAlgClosed k] [Algebra.FiniteType k R] [_root_.IsReduced R] (f : B →ₐ[k] R)
    (h : ∀ x y : WithConv (R →ₐ[k] k), WithConv.toConv ((x * y).ofConv.comp f) = WithConv.toConv (x.ofConv.comp f) * WithConv.toConv (y.ofConv.comp f)) :
    ∃ F : B →ₐc[k] R, ∀ b, F b = f b := by
  have : _root_.IsReduced (R ⊗[k] R) := isReduced_tensorProduct_of_isAlgClosed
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

variable [IsAlgClosed k] [Algebra.FiniteType k S] [_root_.IsReduced S]

/-- **The projection to the Levi subgroup** of a homomorphism with values in `P_c`. -/
theorem exists_reduced_limit_hom (c : Cocharacter k (Spec[k] A)) (φ : A →ₐc[k] S) (hφ : ∀ x, kPointsPullHom (k := k) φ x ∈ parSubgroup k k c) :
    ∃ ψ : A →ₐc[k] S, ∀ x, kPointsPullHom (k := k) ψ x = limitMapPoints c ⟨kPointsPullHom (k := k) φ x, hφ x⟩ := by
  have key : ∀ (x : WithConv (S →ₐ[k] k)) a, x.ofConv (φ (dynCoeff k c 0 a)) = (limitMapPoints c ⟨kPointsPullHom (k := k) φ x, hφ x⟩).ofConv a := fun x a =>
    (limitMapPoints_ofConv_apply c ⟨kPointsPullHom (k := k) φ x, hφ x⟩ a).symm
  let f : A →ₐ[k] S := AlgHom.ofLinearMap ((φ : A →ₐ[k] S).toLinearMap ∘ₗ dynCoeffLin c 0)
    (eq_of_forall_point (k := k) fun x => by rw [map_one x.ofConv]; exact (key x 1).trans (map_one _))
    fun a b => eq_of_forall_point (k := k) fun x => by
      rw [map_mul x.ofConv]
      exact (key x _).trans ((map_mul _ _ _).trans (congrArg₂ _ (key x a).symm (key x b).symm))
  have hf : ∀ x : WithConv (S →ₐ[k] k), WithConv.toConv (x.ofConv.comp f) = limitMapPoints c ⟨kPointsPullHom (k := k) φ x, hφ x⟩ := fun x =>
    WithConv.ofConv_injective (AlgHom.ext fun a => key x a)
  obtain ⟨ψ, hψ⟩ := bialgHom_of_reduced_points f fun x y => by
    rw [hf, hf, hf, ← map_mul]
    congr 1
    exact Subtype.ext (map_mul _ _ _)
  refine ⟨ψ, fun x => ?_⟩
  rw [← hf]
  exact WithConv.ofConv_injective (AlgHom.ext fun a => congrArg x.ofConv (hψ a))

end AlgebraicGeometry.GroupScheme
