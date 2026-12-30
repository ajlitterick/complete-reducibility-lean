import AlgGroups.Foundations.AffineActions.ComoduleFaithfulPiece

/-! # Action on geometric linear functionals of a comodule -/

open AlgebraicGeometry AlgebraicGeometry.GroupScheme WithConv Matrix
open scoped TensorProduct

universe u v

namespace AffineDynamics

variable {F k A : Type u} [Field F] [Field k] [Algebra F k]
    [CommRing A] [HopfAlgebra F A]
    {M N : Type u} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    {ρ : Comodule F A M} {σ : Comodule F A N}

noncomputable def pairing (x : M →ₗ[F] k) (y : N →ₗ[F] k) : M ⊗[F] N →ₗ[F] k :=
  (LinearMap.mul' F k).comp (TensorProduct.map x y)

lemma pairing_tmul (x : M →ₗ[F] k) (y : N →ₗ[F] k) (m : M) (n : N) :
    pairing x y (m ⊗ₜ[F] n) = x m * y n := by
  rw [pairing,LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.mul'_apply]

lemma pairing_conv (g h : WithConv (A →ₐ[F] k)) (a : A) :
    pairing g.ofConv.toLinearMap h.ofConv.toLinearMap (Coalgebra.comul (R := F) a) =
      (g*h).ofConv a := by
  rw [AlgHom.convMul_def]
  rfl

/-- The right action on linear functionals, evaluated on geometric
points of the group scheme. -/
noncomputable def evaluate (ρ : Comodule F A M) (x : M →ₗ[F] k) (g : WithConv (A →ₐ[F] k)) :
    M →ₗ[F] k := (pairing x g.ofConv.toLinearMap).comp ρ.coact

lemma evaluate_one (ρ : Comodule F A M) (x : M →ₗ[F] k) : evaluate ρ x 1 = x := by
  have he (z : M ⊗[F] A) :
      pairing x (1 : WithConv (A →ₐ[F] k)).ofConv.toLinearMap z =
        x (TensorProduct.rid F M ((Coalgebra.counit (R := F) (A := A)).lTensor M z)) := by
    induction z using TensorProduct.inductionOn with
    | tmul m a =>
      rw [pairing_tmul,LinearMap.lTensor_tmul,TensorProduct.rid_tmul,map_smul,
        Algebra.smul_def,mul_comm]
      rfl
    | add a b ha hb => rw [map_add,ha,hb,map_add,map_add,map_add]
  ext m
  rw [evaluate,LinearMap.comp_apply,he]
  exact congrArg x (LinearMap.congr_fun ρ.counit m)

lemma evaluate_mul (ρ : Comodule F A M) (x : M →ₗ[F] k) (g h : WithConv (A →ₐ[F] k)) :
    evaluate ρ x (g*h) = evaluate ρ (evaluate ρ x g) h := by
  let p := pairing x (pairing g.ofConv.toLinearMap h.ofConv.toLinearMap)
  have he (z : M ⊗[F] A) :
      p ((Coalgebra.comul (R := F) (A := A)).lTensor M z) =
        pairing x (g*h).ofConv.toLinearMap z := by
    induction z using TensorProduct.inductionOn with
    | tmul v a =>
      unfold p
      rw [LinearMap.lTensor_tmul,pairing_tmul,pairing_tmul,pairing_conv]
      rfl
    | add a b ha hb => rw [map_add,map_add,ha,hb,map_add]
  have hf (z : M ⊗[F] A) :
      p (TensorProduct.assoc F M A A (ρ.coact.rTensor A z)) =
        pairing (evaluate ρ x g) h.ofConv.toLinearMap z := by
    induction z using TensorProduct.inductionOn with
    | tmul v a =>
      rw [LinearMap.rTensor_tmul,pairing_tmul,evaluate,LinearMap.comp_apply]
      generalize ρ.coact v = y
      induction y using TensorProduct.inductionOn with
      | tmul w b =>
        simp only [TensorProduct.assoc_tmul,p,pairing_tmul,mul_assoc]
      | add u w hu hw => rw [TensorProduct.add_tmul,map_add,map_add,hu,hw,map_add,add_mul]
    | add a b ha hb => rw [map_add,map_add,map_add,ha,hb,map_add]
  ext m
  exact (he (ρ.coact m)).symm.trans
    ((congrArg p (LinearMap.congr_fun ρ.coassoc m)).symm.trans (hf (ρ.coact m)))

lemma Intertwines.evaluate_eq {p : M →ₗ[F] N} (hp : Intertwines ρ σ p)
    (x : N →ₗ[F] k) (g : WithConv (A →ₐ[F] k)) :
    evaluate ρ (x.comp p) g = (evaluate σ x g).comp p := by
  ext m
  simp only [evaluate,LinearMap.comp_apply,hp m]
  generalize ρ.coact m = z
  induction z using TensorProduct.inductionOn with
  | tmul v a => rw [LinearMap.rTensor_tmul,pairing_tmul,pairing_tmul,LinearMap.comp_apply]
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]

end AffineDynamics
