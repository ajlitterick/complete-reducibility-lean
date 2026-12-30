import AlgGroups.Foundations.IdentityComponent

/-! # Testing tensors with a pair of arbitrary linear forms -/

open AlgebraicGeometry.GroupScheme
open scoped TensorProduct

namespace TensorProduct

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]

/-- Product functionals suffice to distinguish tensors even without
finite-dimensional hypotheses on either factor. -/
noncomputable def testPair (f : Module.Dual k V) (g : Module.Dual k W) :
    Module.Dual k (V ⊗[k] W) :=
  f ∘ₗ (TensorProduct.rid k V).toLinearMap ∘ₗ g.lTensor V

lemma testPair_tmul (f : Module.Dual k V) (g : Module.Dual k W) (v : V) (w : W) :
    testPair f g (v ⊗ₜ[k] w) = f v * g w := by
  simp [testPair,TensorProduct.rid_tmul,mul_comm]

theorem testPair_ext {x y : V ⊗[k] W} (h : ∀ f g, testPair f g x = testPair f g y) :
    x = y := by
  apply sub_eq_zero.mp
  let b := Module.Basis.ofVectorSpace k W
  obtain ⟨s,hs⟩ := eq_sum_tensorBasisCoord b (x-y)
  rw [hs]
  refine Finset.sum_eq_zero fun i _ => ?_
  have he : tensorBasisCoord b i (x-y) = 0 := by
    apply (Module.forall_dual_apply_eq_zero_iff k _).mp
    intro f
    change testPair f (b.coord i) (x-y) = 0
    rw [map_sub,h,sub_self]
  rw [he,zero_tmul]

end TensorProduct
