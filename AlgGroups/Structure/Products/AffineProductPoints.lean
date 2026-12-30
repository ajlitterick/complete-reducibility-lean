import AlgGroups.Structure.Products.AffineProduct
import AlgGroups.Structure.Radical.RadicalImage

/-! # Geometric points and reductivity of a product of affine groups -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

namespace AffineProduct

variable {k A B C : Type u} [Field k]
  [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  [CommRing C] [HopfAlgebra k C]

variable (T : Type u) [CommRing T] [Algebra k T]

/-- Projection to the two components, functorial on algebra points. -/
noncomputable def points : WithConv ((A ⊗[k] B) →ₐ[k] T) ≃*
    WithConv (A →ₐ[k] T) × WithConv (B →ₐ[k] T) where
  toFun x := (pointsPullHom (fst k A B) T x, pointsPullHom (snd k A B) T x)
  invFun x := toConv (Algebra.TensorProduct.productMap x.1.ofConv x.2.ofConv)
  map_mul' x y := Prod.ext (map_mul _ x y) (map_mul _ x y)
  left_inv x := by
    apply WithConv.ofConv_injective
    exact algHom_ext (prod_fst _ _) (prod_snd _ _)
  right_inv x := Prod.ext (WithConv.ofConv_injective (prod_fst _ _))
    (WithConv.ofConv_injective (prod_snd _ _))

theorem fst_surjective : Function.Surjective (pointsPullHom (fst k A B) T) := fun x =>
  ⟨(points (k := k) T).symm (x, 1), congrArg Prod.fst ((points (k := k) T (A := A) (B := B)).apply_symm_apply _)⟩

theorem snd_surjective : Function.Surjective (pointsPullHom (snd k A B) T) := fun x =>
  ⟨(points (k := k) T).symm (1, x), congrArg Prod.snd ((points (k := k) T (A := A) (B := B)).apply_symm_apply _)⟩

variable [IsAlgClosed k]

/-- A reduced finite type subdirect product of reductive groups is
reductive. Joint injectivity is needed only on geometric points. -/
theorem reductive_of_projections [Algebra.FiniteType k C] [_root_.IsReduced C]
    (hA : IsReductive k (Spec[k] A)) (hB : IsReductive k (Spec[k] B))
    (f : A →ₐc[k] C) (g : B →ₐc[k] C)
    (hf : Function.Surjective (kPointsPullHom (k := k) f))
    (hg : Function.Surjective (kPointsPullHom (k := k) g))
    (h : ∀ x, kPointsPullHom (k := k) f x = 1 → kPointsPullHom (k := k) g x = 1 → x = 1) :
    IsReductive k (Spec[k] C) := by
  have := finiteType_of_isReductive hA
  have := finiteType_of_isReductive hB
  have := isReduced_of_isReductive hA
  have := isReduced_of_isReductive hB
  rw [isReductive_iff_unipotentRadical_trivial, ← unipotentRadicalPoints_eq_bot_iff] at hA hB ⊢
  refine bot_unique ?_
  intro x hx
  exact Subgroup.mem_bot.mpr (h x
    (Subgroup.mem_bot.mp (hA.le (map_unipotentRadicalPoints_le f hf ⟨x, hx, rfl⟩)))
    (Subgroup.mem_bot.mp (hB.le (map_unipotentRadicalPoints_le g hg ⟨x, hx, rfl⟩))))

theorem reductive (hA : IsReductive k (Spec[k] A)) (hB : IsReductive k (Spec[k] B)) :
    IsReductive k (Spec[k] (A ⊗[k] B)) := by
  have := finiteType_of_isReductive hA
  have := finiteType_of_isReductive hB
  have := isReduced_of_isReductive hA
  have := isReduced_of_isReductive hB
  have : Algebra.FiniteType k (A ⊗[k] B) := algebraFiniteType_tensorProduct
  have : _root_.IsReduced (A ⊗[k] B) := isReduced_tensorProduct_of_isAlgClosed
  apply reductive_of_projections hA hB (fst k A B) (snd k A B) (fst_surjective k) (snd_surjective k)
  intro x hx hy
  apply (points (k := k) k (A := A) (B := B)).injective
  rw [map_one]
  exact Prod.ext hx hy

end AffineProduct

end AlgebraicGeometry.GroupScheme
