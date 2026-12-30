import AlgGroups.LinearAlgebra.Projections.PairExtension
import Mathlib.LinearAlgebra.Projection

/-! # Products of projections for nested summands -/

namespace Submodule

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    {F D E B : Set (Submodule R V)} {f g : V →ₗ[R] V}
    {U W Y Z : Submodule R V}

lemma projection_eq_of_parts (h : IsCompl U W) {f : Module.End R V}
    (hu : ∀ x, f x ∈ U) (hw : ∀ x, x - f x ∈ W) : U.projection W h = f := by
  ext x
  have he := (projection_apply_eq_zero_iff h).mpr (hw x)
  rwa [map_sub,projection_apply_of_mem_left h (hu x),sub_eq_zero] at he

/-- Retract first onto the larger summand, then onto the smaller. -/
theorem projection_fit (h : IsCompl U W) (h' : IsCompl Y Z) (hl : U ≤ Y) :
    U.projection (W ⊓ Y ⊔ Z) (h.fit h' hl) = U.projection W h * Y.projection Z h' := by
  apply projection_eq_of_parts
  · intro x
    rw [mul_apply_eq_comp]
    exact projection_apply_mem h _
  intro x
  rw [mul_apply_eq_comp]
  refine mem_sup.mpr ⟨_,⟨sub_projection_mem h (Y.projection Z h' x),?_⟩,
    _,sub_projection_mem h' x,?_⟩
  · exact Y.sub_mem (projection_apply_mem h' _) (hl (projection_apply_mem h _))
  rw [add_comm,sub_add_sub_cancel]

/-- The other adjustment is the product of complementary projections
in reverse order. It preserves the prescribed lower splitting. -/
theorem projection_fit_dual (h : IsCompl U W) (h' : IsCompl Y Z) (hl : Y ≤ U) :
    ((W ⊔ Y) ⊓ Z).projection U (h.dual.fit h'.dual hl).ofDual.symm =
      Z.projection Y h'.symm * W.projection U h.symm := by
  apply projection_eq_of_parts
  · intro x
    rw [mul_apply_eq_comp]
    refine ⟨?_,projection_apply_mem h'.symm _⟩
    rw [projection_eq_self_sub_projection h']
    exact (W ⊔ Y).sub_mem (mem_sup_left (projection_apply_mem h.symm _))
      (mem_sup_right (projection_apply_mem h' _))
  intro x
  rw [mul_apply_eq_comp]
  have hs := U.add_mem (sub_projection_mem h.symm x)
    (hl (sub_projection_mem h'.symm (W.projection U h.symm x)))
  rwa [sub_add_sub_cancel] at hs

end Submodule
