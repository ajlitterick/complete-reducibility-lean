import AlgGroups.Foundations.IdentityComponent

/-! # The subcomodule of functions invariant under left translation

We use the kernel of a linear map so the construction commutes with
extension of the ground field, including inseparable extensions.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme.GroundQuotient

variable {F D E : Type u} [Field F] [CommRing D] [HopfAlgebra F D]
  [CommRing E] [Algebra F E]

local notation "Δ" => Coalgebra.comul (R := F) (A := D)

/-- Evaluation on (h,g) gives f(hg) − f(g). -/
noncomputable def leftDifference (q : D →ₐ[F] E) : D →ₗ[F] E ⊗[F] D :=
  q.toLinearMap.rTensor D ∘ₗ Δ - TensorProduct.mk F E D 1

private theorem coact_leftDifference (q : D →ₐ[F] E) (a : D) :
    TensorProduct.assoc F E D D ((leftDifference q).rTensor D (Δ a)) =
      (Δ).lTensor E (leftDifference q a) := by
  let p := q.toLinearMap
  let l := TensorProduct.mk F E D 1
  have he (z : (D ⊗[F] D) ⊗[F] D) :
      TensorProduct.assoc F E D D ((p.rTensor D).rTensor D z) =
      p.rTensor (D ⊗[F] D) (TensorProduct.assoc F D D D z) := by
    induction z using TensorProduct.inductionOn with
    | add _ _ hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
    | tmul w z =>
      induction w using TensorProduct.inductionOn with
      | add _ _ hx hy => rw [TensorProduct.add_tmul,map_add,map_add,map_add,map_add,hx,hy]
      | tmul x y => rw [LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,
          TensorProduct.assoc_tmul,TensorProduct.assoc_tmul,LinearMap.rTensor_tmul]
  have hf (z : D ⊗[F] D) :
      p.rTensor (D ⊗[F] D) ((Δ).lTensor D z) = (Δ).lTensor E (p.rTensor D z) := by
    induction z using TensorProduct.inductionOn with
    | add _ _ hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
    | tmul x y => rw [LinearMap.lTensor_tmul,LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,
        LinearMap.lTensor_tmul]
  have hg (z : D ⊗[F] D) :
      TensorProduct.assoc F E D D (l.rTensor D z) = (1 : E) ⊗ₜ[F] z := by
    induction z using TensorProduct.inductionOn with
    | add _ _ hx hy => rw [map_add,map_add,hx,hy,TensorProduct.tmul_add]
    | tmul x y => unfold l; rw [LinearMap.rTensor_tmul,TensorProduct.mk_apply,TensorProduct.assoc_tmul]
  have hc := LinearMap.congr_fun (Coalgebra.coassoc (R := F) (A := D)) a
  simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap] at hc
  unfold leftDifference
  rw [LinearMap.rTensor_sub,LinearMap.sub_apply,LinearMap.rTensor_comp,
    LinearMap.comp_apply,map_sub,he,hc,hf,hg,LinearMap.sub_apply,map_sub,
    LinearMap.comp_apply,TensorProduct.mk_apply,LinearMap.lTensor_tmul]

/-- Left invariant functions form a right subcomodule. -/
noncomputable def leftInvariants (q : D →ₐ[F] E) : (regularComodule F D).Subcomodule where
  toSubmodule := (leftDifference q).ker
  coact_mem a ha := by
    apply (Module.Flat.rTensor_exact D (LinearMap.exact_subtype_ker_map (leftDifference q)) (Δ a)).mp
    apply (TensorProduct.assoc F E D D).injective
    rw [coact_leftDifference,LinearMap.mem_ker.mp ha,map_zero,map_zero]

/-- Evaluation on (g,h) gives f(gh) − f(g). -/
noncomputable def rightDifference (q : D →ₐ[F] E) : D →ₗ[F] D ⊗[F] E :=
  q.toLinearMap.lTensor D ∘ₗ Δ - (TensorProduct.mk F D E).flip 1

variable {T : Type u} [CommRing T] [Algebra F T]

/-- The left translation equation on points over a test algebra. -/
theorem leftDifference_eval (q : D →ₐ[F] E) (h : E →ₐ[F] T) (g : WithConv (D →ₐ[F] T)) (a : D) :
    Algebra.TensorProduct.productMap h g.ofConv (leftDifference q a) =
      (toConv (h.comp q) * g).ofConv a - g.ofConv a := by
  rw [leftDifference,LinearMap.sub_apply,map_sub,LinearMap.comp_apply,TensorProduct.mk_apply,
      Algebra.TensorProduct.productMap_apply_tmul,map_one,one_mul,AlgHom.convMul_apply]
  apply congrArg (· - g.ofConv a)
  induction Δ a using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add,map_add,map_add,hx,hy]
  | tmul x y => rw [LinearMap.rTensor_tmul,Algebra.TensorProduct.productMap_apply_tmul,
      Algebra.TensorProduct.lift_tmul]; rfl

/-- The right translation equation on points over a test algebra. -/
theorem rightDifference_eval (q : D →ₐ[F] E) (g : WithConv (D →ₐ[F] T)) (h : E →ₐ[F] T) (a : D) :
    Algebra.TensorProduct.productMap g.ofConv h (rightDifference q a) =
      (g * toConv (h.comp q)).ofConv a - g.ofConv a := by
  rw [rightDifference,LinearMap.sub_apply,map_sub,LinearMap.comp_apply,LinearMap.flip_apply,
      TensorProduct.mk_apply,Algebra.TensorProduct.productMap_apply_tmul,map_one,mul_one,
      AlgHom.convMul_apply]
  apply congrArg (· - g.ofConv a)
  induction Δ a using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add,map_add,map_add,hx,hy]
  | tmul x y => rw [LinearMap.lTensor_tmul,Algebra.TensorProduct.productMap_apply_tmul,
      Algebra.TensorProduct.lift_tmul]; rfl
end AlgebraicGeometry.GroupScheme.GroundQuotient
