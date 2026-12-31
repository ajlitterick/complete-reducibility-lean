import AlgGroups.Structure.Morphisms.Quotient.InvariantFunctions
import AlgGroups.Structure.Rationality.ClosedImmersion
import AlgGroups.Structure.Rationality.ExtendedKernels

/-! # Descending geometric invariant functions to the ground field

The product of the two ground groups is geometrically reduced. One
can therefore check the equations for left and right translation on
geometric pairs. For a normal subgroup these invariances coincide.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme.GroundQuotient

variable {F k D E : Type u} [Field F] [Field k] [Algebra F k]
  [CommRing D] [HopfAlgebra F D] [CommRing E] [HopfAlgebra F E]
local notation:max "Geo" R:max => (k ⊗[F] R)
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "pull" f:max => kPointsPullHom (k := k) f

private noncomputable def pairPoint (x : Pt (Geo D)) (y : Pt (Geo E)) : Pt (Geo (D ⊗[F] E)) :=
  (extPts F k (D ⊗[F] E) k).symm (toConv (Algebra.TensorProduct.productMap
    ((extPts F k D k) x).ofConv ((extPts F k E k) y).ofConv))

private theorem zero_of_pairs [IsAlgClosed k]
    [Algebra.FiniteType F D] [Algebra.FiniteType F E]
    [_root_.IsReduced (k ⊗[F] D)] [_root_.IsReduced (k ⊗[F] E)]
    {a : Geo (D ⊗[F] E)}
    (h : ∀ (x : Pt (Geo D)) (y : Pt (Geo E)), (pairPoint x y).ofConv a = 0) : a = 0 := by
  have : _root_.IsReduced (Geo (D ⊗[F] E)) := isReduced_tensor_extended
  have : Algebra.FiniteType F (D ⊗[F] E) := algebraFiniteType_tensorProduct
  apply eq_zero_of_forall_ofConv (k := k)
  intro z
  let p := extPts F k (D ⊗[F] E) k z
  let x := (extPts F k D k).symm (toConv (p.ofConv.comp Algebra.TensorProduct.includeLeft))
  let y := (extPts F k E k).symm (toConv (p.ofConv.comp Algebra.TensorProduct.includeRight))
  have he : pairPoint x y = z := by
    apply (extPts F k (D ⊗[F] E) k).injective
    unfold pairPoint x y
    rw [MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply]
    apply WithConv.ofConv_injective
    apply Algebra.TensorProduct.ext
    · ext d
      exact Algebra.TensorProduct.productMap_left_apply _ _ d
    · ext e
      exact Algebra.TensorProduct.productMap_right_apply _ _ e
  rw [← he]
  exact h _ _

/-- Restricting geometric points to ground coordinates respects pullback. -/
theorem ground_pull (q : D →ₐc[F] E) (x : Pt (Geo E)) :
    extPts F k D k (pull (extendMap k q) x) =
    toConv (((extPts F k E k) x).ofConv.comp q.toAlgHom) := by
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro d
  rw [extPts_apply,ofConv_toConv,AlgHom.comp_apply,extPts_apply]
  change x.ofConv (extendMap k q (1 ⊗ₜ[F] d)) = x.ofConv (1 ⊗ₜ[F] q d)
  rw [extendMap_tmul]

private theorem tmul_eval (x : Pt (Geo D)) (t : k) (d : D) :
    x.ofConv (t ⊗ₜ[F] d) = algebraMap k k t * (extPts F k D k x).ofConv d := by
  rw [← extPts_symm_apply_tmul,MulEquiv.symm_apply_apply]

private theorem eval_left (q : D →ₐc[F] E) (h : Pt (Geo E)) (g : Pt (Geo D)) (a : Geo D) :
    (pairPoint h g).ofConv ((leftDifference q.toAlgHom).lTensor k a) =
      (pull (extendMap k q) h * g).ofConv a - g.ofConv a := by
  induction a using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]; abel
  | tmul t d =>
    rw [LinearMap.lTensor_tmul,pairPoint,extPts_symm_apply_tmul,ofConv_toConv,leftDifference_eval,
      ← ground_pull,← map_mul]
    rw [tmul_eval,tmul_eval,mul_sub]

private theorem eval_right (q : D →ₐc[F] E) (g : Pt (Geo D)) (h : Pt (Geo E)) (a : Geo D) :
    (pairPoint g h).ofConv ((rightDifference q.toAlgHom).lTensor k a) =
      (g * pull (extendMap k q) h).ofConv a - g.ofConv a := by
  induction a using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]; abel
  | tmul t d =>
    rw [LinearMap.lTensor_tmul,pairPoint,extPts_symm_apply_tmul,ofConv_toConv,rightDifference_eval,
      ← ground_pull,← map_mul]
    rw [tmul_eval,tmul_eval,mul_sub]

variable [IsAlgClosed k] [Algebra.FiniteType F D] [Algebra.FiniteType F E]
  [_root_.IsReduced (k ⊗[F] D)] [_root_.IsReduced (k ⊗[F] E)]

/-- Geometric left-invariant functions descend as linear combinations of
left-invariant functions over the ground field. -/
theorem invariant_lift (q : D →ₐc[F] E) (a : Geo D)
    (ha : ∀ (h : Pt (Geo E)) (g : Pt (Geo D)), (pull (extendMap k q) h * g).ofConv a = g.ofConv a) :
    ∃ z : k ⊗[F] (leftInvariants q.toAlgHom).toSubmodule,
      (leftInvariants q.toAlgHom).toSubmodule.subtype.lTensor k z = a := by
  apply (Module.Flat.lTensor_exact k (LinearMap.exact_subtype_ker_map (leftDifference q.toAlgHom)) a).mp
  apply zero_of_pairs
  intro h g
  rw [eval_left,ha,sub_self]

/-- Geometric normality suffices to turn left into right invariance. -/
theorem right_of_left (q : D →ₐc[F] E) (hn : (pull (extendMap k q)).range.Normal)
    (a : D) (ha : leftDifference q.toAlgHom a = 0) :
    rightDifference q.toAlgHom a = 0 := by
  apply Algebra.TensorProduct.includeRight_injective (algebraMap F k).injective
  rw [map_zero,Algebra.TensorProduct.includeRight_apply,← LinearMap.lTensor_tmul]
  apply zero_of_pairs
  intro g h
  rw [eval_right]
  obtain ⟨y,hy⟩ := hn.conj_mem (pull (extendMap k q) h) ⟨h,rfl⟩ g
  have he := eval_left q y g (1 ⊗ₜ[F] a)
  rw [LinearMap.lTensor_tmul,ha,TensorProduct.tmul_zero,map_zero,hy,
    inv_mul_cancel_right] at he
  exact he.symm
end AlgebraicGeometry.GroupScheme.GroundQuotient
