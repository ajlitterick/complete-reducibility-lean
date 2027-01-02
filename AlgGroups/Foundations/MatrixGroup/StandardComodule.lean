import AlgGroups.Foundations.Linear
import AlgGroups.Foundations.Representations

/-! # The natural comodule attached to a morphism to the general linear group -/

open scoped TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k]
variable {n : Type} [Fintype n] [DecidableEq n]
  {B : Type u} [CommRing B] [HopfAlgebra k B]

/-- The natural comodule `k^n` of a Hopf algebra `B` equipped with a bialgebra map
`f : GLHopf k n → B`: `e_j ↦ ∑ i, e_i ⊗ f(x_ij)`. -/
noncomputable def stdComodule (f : GLHopf k n →ₐc[k] B) : Comodule k B (n → k) :=
  let eStd : Module.Basis n k (n → k) := Pi.basisFun k n
  { coact := eStd.constr k fun j => ∑ i, eStd i ⊗ₜ[k] f (glX k n i j)
    coassoc := by
      apply eStd.ext; intro j
      simp only [LinearMap.comp_apply, Module.Basis.constr_basis, map_sum,
        LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.sum_tmul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcomul : Coalgebra.comul (R := k) (f (glX k n i j)) =
          ∑ l, f (glX k n i l) ⊗ₜ[k] f (glX k n l j) := by
        have := congrArg (fun F => F (glX k n i j)) f.toCoalgHom.map_comp_comul
        simp only [LinearMap.comp_apply] at this
        have h2 : Coalgebra.comul (R := k) (glX k n i j) =
            ∑ l, glX k n i l ⊗ₜ[k] glX k n l j := glComul_glX k n i j
        refine (this.symm.trans ?_)
        rw [h2, map_sum]
        simp
      rw [hcomul, TensorProduct.tmul_sum]
      simp [eStd]
    counit := by
      apply eStd.ext; intro j
      simp only [LinearMap.comp_apply, Module.Basis.constr_basis, map_sum,
        LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul,
        LinearMap.id_apply]
      have hc : ∀ i, Coalgebra.counit (R := k) (f (glX k n i j)) =
          glCounit k n (glX k n i j) := fun i =>
        LinearMap.congr_fun f.counit_comp (glX k n i j)
      simp only [hc, glCounit_glX]
      simp [eStd] }

lemma stdComodule_toMatrix (f : GLHopf k n →ₐc[k] B) (g : WithConv (B →ₐ[k] k)) (i j : n) :
    LinearMap.toMatrix (Pi.basisFun k n) (Pi.basisFun k n) ((stdComodule f).toAutHom g).toLinearMap
      i j = g.ofConv (f (glX k n i j)) := by
  rw [LinearMap.toMatrix_apply]
  have hval : ((stdComodule f).toAutHom g) (Pi.basisFun k n j) =
      (TensorProduct.rid k (n → k))
        (g.ofConv.toLinearMap.lTensor (n → k) (∑ l, Pi.basisFun k n l ⊗ₜ[k] f (glX k n l j))) := by
    change (TensorProduct.rid k (n → k))
        (g.ofConv.toLinearMap.lTensor (n → k) ((stdComodule f).coact (Pi.basisFun k n j))) = _
    simp [stdComodule]
  change (Pi.basisFun k n).repr (((stdComodule f).toAutHom g) (Pi.basisFun k n j)) i = _
  rw [hval]
  simp [map_sum, TensorProduct.rid_tmul, Pi.single_apply]

end AlgebraicGeometry.GroupScheme
