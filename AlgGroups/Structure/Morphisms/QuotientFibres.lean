import AlgGroups.Structure.Dynamic.DynamicScheme
import AlgGroups.Structure.Isogeny.Root
import AlgGroups.Structure.Radical.UnipotentRadicalParabolic

/-!
# Fibrewise equality of regular functions on a quotient

Over a reduced kernel the equality on closed points extends to arbitrary
points. Evaluating on the universal pair yields equality in the tensor
product over the coordinate ring of the quotient.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A B : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  [CommRing B] [HopfAlgebra k B]

local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "pull" f:max => kPointsPullHom (k := k) f

private theorem mem_kernel_of_kills [IsAlgClosed k] (f : B →ₐc[k] A) (g : Pt A)
    (h : KillsIdeal k A (kerIdeal f) g) : g ∈ (pull f).ker := by
  refine MonoidHom.mem_ker.mpr (eq_one_of_killsIdeal_ker_counit ?_)
  exact fun b hb => h _ (Ideal.mem_map_of_mem _ hb)

/-- Every point of the kernel, over any test algebra, annihilates the kernel ideal. -/
theorem kills_of_kernel (f : B →ₐc[k] A) {R : Type u} [CommRing R] [Algebra k R]
    (g : WithConv (A →ₐ[k] R)) (h : pointsPullHom f R g = 1) :
    KillsIdeal k A (kerIdeal f) g := by
  have hk : kerIdeal f ≤ RingHom.ker g.ofConv.toRingHom := by
    refine Ideal.map_le_iff_le_comap.2 fun b hb => ?_
    have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv h) b
    change g.ofConv (f b) = algebraMap k R (Coalgebra.counit (R := k) b) at h1
    exact h1.trans ((congrArg (algebraMap k R) hb).trans (map_zero _))
  exact fun _ hx => hk hx

variable [IsAlgClosed k] [Algebra.FiniteType k A] [_root_.IsReduced A]

private theorem invariant_over_kernel (f : B →ₐc[k] A)
    [_root_.IsReduced (A ⧸ kerIdeal f)] (a : A)
    (ha : ∀ g : Pt A, ∀ r ∈ (pull f).ker, (g * r).ofConv a = g.ofConv a)
    {R : Type u} [CommRing R] [Algebra k R]
    (g r : WithConv (A →ₐ[k] R)) (hr : pointsPullHom f R r = 1) :
    (g * r).ofConv a = g.ofConv a := by
  let J := kerIdeal f
  let T := A ⊗[k] (A ⧸ J)
  have : _root_.IsReduced T := isReduced_tensorProduct_of_isAlgClosed
  have : Algebra.FiniteType k T := algebraFiniteType_tensorProduct
  let x : WithConv (A →ₐ[k] T) := toConv Algebra.TensorProduct.includeLeft
  let y : WithConv (A →ₐ[k] T) := toConv (Algebra.TensorProduct.includeRight.comp
    (Ideal.Quotient.mkₐ k J))
  have h : (x * y).ofConv a = x.ofConv a := by
    apply sub_eq_zero.mp
    apply IsNilpotent.eq_zero
    apply isNilpotent_of_forall_algHom_eq_zero (k := k)
    intro φ
    have hy : convPost k A φ y ∈ (pull f).ker := by
      apply mem_kernel_of_kills
      intro b hb
      rw [convPost_ofConv_apply]
      change φ (Algebra.TensorProduct.includeRight (Ideal.Quotient.mkₐ k J b)) = 0
      rw [show Ideal.Quotient.mkₐ k J b = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hb,
        map_zero,map_zero]
    rw [map_sub,← convPost_ofConv_apply,← convPost_ofConv_apply,map_mul,
      ha _ _ hy,sub_self]
  let p := Algebra.TensorProduct.productMap g.ofConv
    (Ideal.Quotient.liftₐ J r.ofConv (kills_of_kernel f r hr))
  have hx : convPost k A p x = g := by
    apply WithConv.ofConv_injective
    ext b
    rw [convPost_ofConv_apply]
    exact Algebra.TensorProduct.productMap_left_apply _ _ b
  have hy : convPost k A p y = r := by
    apply WithConv.ofConv_injective
    ext b
    rw [convPost_ofConv_apply]
    exact Algebra.TensorProduct.productMap_right_apply _ _ (Ideal.Quotient.mkₐ k J b)
  have he := congrArg p h
  rw [← convPost_ofConv_apply,← convPost_ofConv_apply,map_mul,hx,hy] at he
  exact he

theorem invariant_tensor [Algebra B A] [IsScalarTower k B A] (f : B →ₐc[k] A)
    (he : ∀ b, algebraMap B A b = f b)
    [_root_.IsReduced (A ⧸ kerIdeal f)] (a : A)
    (ha : ∀ g : Pt A, ∀ r ∈ (pull f).ker, (g * r).ofConv a = g.ofConv a) :
    a ⊗ₜ[B] (1 : A) = (1 : A) ⊗ₜ[B] a := by
  let T := A ⊗[B] A
  let x : A →ₐ[B] T := Algebra.TensorProduct.includeLeft
  let y : A →ₐ[B] T := Algebra.TensorProduct.includeRight
  let g := toConv (x.restrictScalars k)
  let h := toConv (y.restrictScalars k)
  have hp : pointsPullHom f T g = pointsPullHom f T h := by
    apply WithConv.ofConv_injective
    ext b
    change x (f b) = y (f b)
    rw [← he,x.commutes,y.commutes]
  have hr : pointsPullHom f T (g⁻¹ * h) = 1 := by rw [map_mul,map_inv,hp,inv_mul_cancel]
  have e := invariant_over_kernel f a ha g _ hr
  rw [mul_inv_cancel_left] at e
  exact e.symm

end AlgebraicGeometry.GroupScheme
